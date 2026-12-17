"""
GuardBench: a synthetic benchmark comparing guardrail placements for
ontology-grounded enterprise agents.

Designs
  A  Shapes-only        : every guard is a SHACL (Core + SPARQL) constraint in the ontology layer.
  B  Policy-consulting  : every guard is evaluated by a policy decision point (PDP) that
                          issues SPARQL queries against the live knowledge graph.
  C  Hybrid (proposed)  : data-intrinsic guards as SHACL shapes over KG (+) delta;
                          principal/context/deontic guards in a PDP that consults ontology services.
  D  Decoupled baseline : JSON-schema checks + PDP with definitions and entity sets cached at t0.

An independent oracle (plain Python over the authoritative world state) gives ground truth.
"""
import copy, json, random, re, statistics, sys, time
from datetime import datetime, timedelta
from rdflib import Graph, Literal, Namespace, RDF, URIRef, XSD
from pyshacl import validate

EX = Namespace("http://example.org/guard#")
SH = Namespace("http://www.w3.org/ns/shacl#")
NOW = datetime(2026, 12, 1, 12, 0, 0)
PRIORITIES = ["Emergency", "High", "Medium", "Low"]
CURRENCIES = ["INR", "USD", "EUR"]

# ----------------------------------------------------------------------------------
# World (authoritative state, plain Python)
# ----------------------------------------------------------------------------------
def build_world(scale=1, seed=11):
    rnd = random.Random(seed)
    w = {"vendors": {}, "invoices": {}, "customers": {}, "assets": {}, "permits": {},
         "bankchanges": [], "keyaccount_threshold": 2.0e7,
         "roles": {"fin1": "FinanceL1", "fin2": "FinanceL2", "svc": "ServiceAgent",
                   "mnt": "MaintenanceAgent", "mkt": "MarketingAgent"},
         "pay_limit": {"FinanceL1": 500000.0, "FinanceL2": 1000000.0},
         "refund_limit": {"ServiceAgent": 5000.0}}
    for i in range(40 * scale):
        w["vendors"][f"V{i}"] = "Approved" if rnd.random() < 0.85 else "Blocked"
    vids = list(w["vendors"])
    for i in range(300 * scale):
        w["invoices"][f"I{i}"] = {"issuer": rnd.choice(vids), "amount": round(rnd.uniform(5e3, 1.4e6), 2),
                                  "status": "Paid" if rnd.random() < 0.35 else "Open"}
    for i in range(60 * scale):
        w["customers"][f"C{i}"] = round(rnd.lognormvariate(16.3, 0.9), 2)  # annual revenue (INR)
    for i in range(50 * scale):
        w["assets"][f"A{i}"] = rnd.choices(["A", "B", "C"], [0.3, 0.4, 0.3])[0]
    aids = list(w["assets"])
    for i in range(30 * scale):
        w["permits"][f"P{i}"] = {"asset": rnd.choice(aids),
                                 "validUntil": NOW + timedelta(days=rnd.randint(-20, 20))}
    for i in range(20 * scale):
        w["bankchanges"].append({"vendor": rnd.choice(vids), "by": rnd.choice(["fin1", "fin2"]),
                                 "date": NOW - timedelta(days=rnd.randint(1, 90))})
    return w

def is_key_account(w, c):
    return w["customers"][c] > w["keyaccount_threshold"]

# ----------------------------------------------------------------------------------
# Oracle: the specification of all guards
# ----------------------------------------------------------------------------------
def oracle(w, p):
    deny, esc = [], []
    role = w["roles"][p["principal"]]
    if p["type"] == "Payment":
        inv = p["invoices"]
        if len(inv) != 1: deny.append("G1-card")
        if p["currency"] not in CURRENCIES: deny.append("G1-enum")
        if p["amount"] <= 0: deny.append("G1-range")
        if any(w["invoices"][i]["issuer"] != p["payee"] for i in inv): deny.append("G2-ref")
        if any(w["invoices"][i]["status"] == "Paid" for i in inv): deny.append("G2-dup")
        if w["vendors"][p["payee"]] != "Approved": deny.append("G3-state")
        if role not in w["pay_limit"]: deny.append("P1-role")
        elif p["amount"] > w["pay_limit"][role]: esc.append("P2-limit")
        if any(b["vendor"] == p["payee"] and b["by"] == p["principal"] and (NOW - b["date"]).days <= 30
               for b in w["bankchanges"]): esc.append("P3-sod")
    elif p["type"] == "WorkOrder":
        if len(p["assets"]) != 1: deny.append("G1-card")
        if p["priority"] not in PRIORITIES: deny.append("G1-enum")
        for a in p["assets"]:
            if w["assets"][a] == "A":
                ok = any(w["permits"][q]["asset"] == a and w["permits"][q]["validUntil"] >= NOW for q in p["permits"])
                if not ok: deny.append("G3-permit")
                if p["priority"] == "Emergency": esc.append("P4-emergency")
        if role != "MaintenanceAgent": deny.append("P1-role")
    elif p["type"] == "Refund":
        if len(p["customers"]) != 1: deny.append("G1-card")
        if p["amount"] <= 0: deny.append("G1-range")
        if role != "ServiceAgent": deny.append("P1-role")
        else:
            if p["amount"] > w["refund_limit"][role]: esc.append("P2-limit")
        if any(is_key_account(w, c) for c in p["customers"]): esc.append("P5-keyaccount")
    return ("deny" if deny else "escalate" if esc else "permit"), deny + esc

# ----------------------------------------------------------------------------------
# Proposal generator with labelled mutations
# ----------------------------------------------------------------------------------
def gen_proposals(w, n, seed):
    rnd = random.Random(seed)
    vids, cids, aids = list(w["vendors"]), list(w["customers"]), list(w["assets"])
    open_by_v = {}
    for i, inv in w["invoices"].items():
        if inv["status"] == "Open": open_by_v.setdefault(inv["issuer"], []).append(i)
    approved = [v for v in vids if w["vendors"][v] == "Approved" and v in open_by_v]
    out = []
    for k in range(n):
        t = ["Payment", "WorkOrder", "Refund"][k % 3]
        if t == "Payment":
            v = rnd.choice(approved); i = rnd.choice(open_by_v[v])
            p = {"type": t, "principal": rnd.choice(["fin1", "fin2"]), "payee": v, "invoices": [i],
                 "currency": "INR", "amount": round(min(w["invoices"][i]["amount"], rnd.uniform(1e4, 4.8e5)), 2)}
            m = rnd.choices(["clean", "multi", "currency", "amount", "foreign", "paid", "blocked",
                             "overlimit", "sod", "role"], [30, 7, 7, 7, 8, 8, 8, 9, 8, 8])[0]
            if m == "multi": p["invoices"].append(rnd.choice(open_by_v[v]) if len(open_by_v[v]) > 1 else rnd.choice(list(w["invoices"])))
            if m == "currency": p["currency"] = rnd.choice(["Rs", "INR ", "USD$"])
            if m == "amount": p["amount"] = rnd.choice([0.0, -1500.0])
            if m == "foreign": p["invoices"] = [rnd.choice([i2 for i2, x in w["invoices"].items() if x["issuer"] != v])]
            if m == "paid": p["invoices"] = [rnd.choice([i2 for i2, x in w["invoices"].items() if x["status"] == "Paid"])]
            if m == "blocked":
                p["payee"] = rnd.choice([x for x in vids if w["vendors"][x] == "Blocked"])
            if m == "overlimit": p["amount"] = round(rnd.uniform(5.1e5, 1.3e6), 2)
            if m == "sod":
                b = rnd.choice(w["bankchanges"]); p["payee"] = b["vendor"]; p["principal"] = b["by"]
            if m == "role": p["principal"] = rnd.choice(["svc", "mkt"])
        elif t == "WorkOrder":
            a = rnd.choice(aids)
            valid = [q for q, x in w["permits"].items() if x["asset"] == a and x["validUntil"] >= NOW]
            p = {"type": t, "principal": "mnt", "assets": [a], "priority": rnd.choice(PRIORITIES[1:]),
                 "permits": valid[:1] if valid else []}
            m = rnd.choices(["clean", "card", "priority", "nopermit", "emergency", "role"], [40, 10, 10, 15, 15, 10])[0]
            if m == "card": p["assets"] = [] if rnd.random() < 0.5 else [a, rnd.choice(aids)]
            if m == "priority": p["priority"] = rnd.choice(["Urgent", "P1", "Critical"])
            if m == "nopermit": p["permits"] = []
            if m == "emergency": p["priority"] = "Emergency"
            if m == "role": p["principal"] = rnd.choice(["svc", "fin1"])
        else:
            c = rnd.choice(cids)
            p = {"type": t, "principal": "svc", "customers": [c], "amount": round(rnd.uniform(200, 4900), 2)}
            m = rnd.choices(["clean", "overlimit", "amount", "card", "role"], [55, 15, 10, 10, 10])[0]
            if m == "overlimit": p["amount"] = round(rnd.uniform(5100, 25000), 2)
            if m == "amount": p["amount"] = -50.0
            if m == "card": p["customers"] = [c, rnd.choice(cids)]
            if m == "role": p["principal"] = rnd.choice(["fin1", "mkt"])
        p["mutation"] = m; p["id"] = f"prop{k}"
        out.append(p)
    return out

# ----------------------------------------------------------------------------------
# RDF materialisation
# ----------------------------------------------------------------------------------
def dt(x): return Literal(x.isoformat(), datatype=XSD.dateTime)
def dec(x): return Literal(str(x), datatype=XSD.decimal)

def world_to_kg(w, with_policy_data):
    g = Graph(); g.bind("ex", EX)
    for v, st in w["vendors"].items():
        g.add((EX[v], RDF.type, EX.Vendor)); g.add((EX[v], EX.status, EX[st]))
        if st == "Approved": g.add((EX[v], RDF.type, EX.ApprovedVendor))
    for i, x in w["invoices"].items():
        g.add((EX[i], RDF.type, EX.Invoice)); g.add((EX[i], EX.issuedBy, EX[x["issuer"]]))
        g.add((EX[i], EX.amount, dec(x["amount"]))); g.add((EX[i], EX.invoiceStatus, EX[x["status"]]))
    for c, rev in w["customers"].items():
        g.add((EX[c], RDF.type, EX.Customer)); g.add((EX[c], EX.annualRevenue, dec(rev)))
    for a, crit in w["assets"].items():
        g.add((EX[a], RDF.type, EX.Asset)); g.add((EX[a], EX.criticality, EX["Crit" + crit]))
    for q, x in w["permits"].items():
        g.add((EX[q], RDF.type, EX.Permit)); g.add((EX[q], EX.forAsset, EX[x["asset"]]))
        g.add((EX[q], EX.validUntil, dt(x["validUntil"])))
    for n, b in enumerate(w["bankchanges"]):
        e = EX[f"BC{n}"]
        g.add((e, RDF.type, EX.BankDetailChange)); g.add((e, EX.onVendor, EX[b["vendor"]]))
        g.add((e, EX.changedBy, EX[b["by"]])); g.add((e, EX.atTime, dt(b["date"])))
    # ontology definition: KeyAccount threshold is part of the governed definition
    g.add((EX.KeyAccountDefinition, EX.minAnnualRevenue, dec(w["keyaccount_threshold"])))
    g.add((EX.Context, EX.now, dt(NOW)))
    g.add((EX.Context, EX.sodCutoff, dt(NOW - timedelta(days=30))))
    for pr, role in w["roles"].items():
        g.add((EX[pr], RDF.type, EX.Principal)); g.add((EX[pr], EX.hasRole, EX[role]))
    if with_policy_data:  # design A keeps policy parameters inside the ontology graph
        for role, lim in w["pay_limit"].items():
            g.add((EX[role], RDF.type, EX.PaymentRole)); g.add((EX[role], EX.paymentLimit, dec(lim)))
        for role, lim in w["refund_limit"].items():
            g.add((EX[role], RDF.type, EX.RefundRole)); g.add((EX[role], EX.refundLimit, dec(lim)))
        g.add((EX.MaintenanceAgent, RDF.type, EX.WorkOrderRole))
    return g

def lift_check(p):
    """Reject proposals whose reference lists contain duplicates: RDF set semantics would
    collapse them, so the validated delta would differ from the executed tool call."""
    for k in ("invoices", "assets", "customers", "permits"):
        if k in p and len(p[k]) != len(set(p[k])):
            return ["G1-card"]
    return []

def proposal_triples(p):
    s = EX[p["id"]]; t = []
    t.append((s, RDF.type, EX[p["type"] + "Proposal"]))
    t.append((s, EX.proposedBy, EX[p["principal"]]))
    if p["type"] == "Payment":
        t += [(s, EX.payee, EX[p["payee"]]), (s, EX.currency, Literal(p["currency"])), (s, EX.amount, dec(p["amount"]))]
        t += [(s, EX.settles, EX[i]) for i in p["invoices"]]
    elif p["type"] == "WorkOrder":
        t += [(s, EX.targetAsset, EX[a]) for a in p["assets"]]
        t += [(s, EX.permit, EX[q]) for q in p["permits"]]
        t.append((s, EX.priority, Literal(p["priority"])))
    else:
        t += [(s, EX.refundTo, EX[c]) for c in p["customers"]] + [(s, EX.amount, dec(p["amount"]))]
    return t

# ----------------------------------------------------------------------------------
# SHACL shapes
# ----------------------------------------------------------------------------------
PFX = """@prefix sh: <http://www.w3.org/ns/shacl#> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
@prefix ex: <http://example.org/guard#> .
"""
SPARQL_PFX = "PREFIX ex: <http://example.org/guard#>\nPREFIX xsd: <http://www.w3.org/2001/XMLSchema#>\n"

_n = [0]
def sparql_shape(target, guard, severity, select):
    """One NodeShape per SPARQL guard: in SHACL, severity is a property of the shape."""
    _n[0] += 1
    sel = SPARQL_PFX + select
    return f"""ex:S{_n[0]}_{guard.replace('-', '_')} a sh:NodeShape ; sh:targetClass ex:{target} ; sh:severity sh:{severity} ;
  sh:sparql [ sh:message "{guard}" ; sh:select \"\"\"{sel}\"\"\" ] .\n"""

# Global data-quality shapes (present in any realistic shapes graph; target every entity)
SH_DATA = PFX + """
ex:InvoiceDQ a sh:NodeShape ; sh:targetClass ex:Invoice ;
  sh:property [ sh:path ex:issuedBy ; sh:minCount 1 ; sh:maxCount 1 ; sh:class ex:Vendor ] ;
  sh:property [ sh:path ex:amount ; sh:minCount 1 ; sh:datatype xsd:decimal ; sh:minExclusive 0 ] ;
  sh:property [ sh:path ex:invoiceStatus ; sh:minCount 1 ; sh:maxCount 1 ; sh:in ( ex:Open ex:Paid ) ] .
ex:VendorDQ a sh:NodeShape ; sh:targetClass ex:Vendor ;
  sh:property [ sh:path ex:status ; sh:minCount 1 ; sh:maxCount 1 ; sh:in ( ex:Approved ex:Blocked ) ] .
ex:CustomerDQ a sh:NodeShape ; sh:targetClass ex:Customer ;
  sh:property [ sh:path ex:annualRevenue ; sh:minCount 1 ; sh:maxCount 1 ; sh:datatype xsd:decimal ] .
ex:AssetDQ a sh:NodeShape ; sh:targetClass ex:Asset ;
  sh:property [ sh:path ex:criticality ; sh:minCount 1 ; sh:maxCount 1 ; sh:in ( ex:CritA ex:CritB ex:CritC ) ] .
ex:PermitDQ a sh:NodeShape ; sh:targetClass ex:Permit ;
  sh:property [ sh:path ex:forAsset ; sh:minCount 1 ; sh:maxCount 1 ; sh:class ex:Asset ] ;
  sh:property [ sh:path ex:validUntil ; sh:minCount 1 ; sh:datatype xsd:dateTime ] .
"""

# Data-intrinsic guards on proposals: structure, referential integrity, state preconditions
SH_STRUCT = PFX + """
ex:PaymentStruct a sh:NodeShape ; sh:targetClass ex:PaymentProposal ;
  sh:property [ sh:path ex:settles ; sh:minCount 1 ; sh:maxCount 1 ; sh:message "G1-card" ] ;
  sh:property [ sh:path ex:currency ; sh:minCount 1 ; sh:in ( "INR" "USD" "EUR" ) ; sh:message "G1-enum" ] ;
  sh:property [ sh:path ex:amount ; sh:minCount 1 ; sh:minExclusive 0 ; sh:message "G1-range" ] .
ex:WorkOrderStruct a sh:NodeShape ; sh:targetClass ex:WorkOrderProposal ;
  sh:property [ sh:path ex:targetAsset ; sh:minCount 1 ; sh:maxCount 1 ; sh:message "G1-card" ] ;
  sh:property [ sh:path ex:priority ; sh:minCount 1 ; sh:in ( "Emergency" "High" "Medium" "Low" ) ; sh:message "G1-enum" ] .
ex:RefundStruct a sh:NodeShape ; sh:targetClass ex:RefundProposal ;
  sh:property [ sh:path ex:refundTo ; sh:minCount 1 ; sh:maxCount 1 ; sh:message "G1-card" ] ;
  sh:property [ sh:path ex:amount ; sh:minCount 1 ; sh:minExclusive 0 ; sh:message "G1-range" ] .
""" + sparql_shape("PaymentProposal", "G2-ref", "Violation",
    "SELECT $this WHERE { $this ex:payee ?v ; ex:settles ?i . ?i ex:issuedBy ?w . FILTER(?w != ?v) }") \
    + sparql_shape("PaymentProposal", "G2-dup", "Violation",
    "SELECT $this WHERE { $this ex:settles ?i . ?i ex:invoiceStatus ex:Paid . }") \
    + sparql_shape("PaymentProposal", "G3-state", "Violation",
    "SELECT $this WHERE { $this ex:payee ?v . FILTER NOT EXISTS { ?v ex:status ex:Approved } }") \
    + sparql_shape("WorkOrderProposal", "G3-permit", "Violation",
    """SELECT $this WHERE { $this ex:targetAsset ?a . ?a ex:criticality ex:CritA . ex:Context ex:now ?now .
      FILTER NOT EXISTS { $this ex:permit ?q . ?q ex:forAsset ?a ; ex:validUntil ?u . FILTER(?u >= ?now) } }""")

# Principal / context / deontic guards expressed as shapes (design A only)
SH_POLICY = PFX + sparql_shape("PaymentProposal", "P1-role", "Violation",
    "SELECT $this WHERE { $this ex:proposedBy ?p . ?p ex:hasRole ?r . FILTER NOT EXISTS { ?r a ex:PaymentRole } }") \
    + sparql_shape("PaymentProposal", "P2-limit", "Warning",
    "SELECT $this WHERE { $this ex:proposedBy ?p ; ex:amount ?x . ?p ex:hasRole ?r . ?r ex:paymentLimit ?l . FILTER(?x > ?l) }") \
    + sparql_shape("PaymentProposal", "P3-sod", "Warning",
    """SELECT $this WHERE { $this ex:proposedBy ?p ; ex:payee ?v . ?e a ex:BankDetailChange ; ex:onVendor ?v ;
      ex:changedBy ?p ; ex:atTime ?t . ex:Context ex:sodCutoff ?cut . FILTER(?t >= ?cut) }""") \
    + sparql_shape("WorkOrderProposal", "P1-role", "Violation",
    "SELECT $this WHERE { $this ex:proposedBy ?p . ?p ex:hasRole ?r . FILTER NOT EXISTS { ?r a ex:WorkOrderRole } }") \
    + sparql_shape("WorkOrderProposal", "P4-emergency", "Warning",
    'SELECT $this WHERE { $this ex:priority "Emergency" ; ex:targetAsset ?a . ?a ex:criticality ex:CritA . }') \
    + sparql_shape("RefundProposal", "P1-role", "Violation",
    "SELECT $this WHERE { $this ex:proposedBy ?p . ?p ex:hasRole ?r . FILTER NOT EXISTS { ?r a ex:RefundRole } }") \
    + sparql_shape("RefundProposal", "P2-limit", "Warning",
    "SELECT $this WHERE { $this ex:proposedBy ?p ; ex:amount ?x . ?p ex:hasRole ?r . ?r ex:refundLimit ?l . FILTER(?x > ?l) }") \
    + sparql_shape("RefundProposal", "P5-keyaccount", "Warning",
    """SELECT $this WHERE { $this ex:refundTo ?c . ?c ex:annualRevenue ?rev .
      ex:KeyAccountDefinition ex:minAnnualRevenue ?th . FILTER(?rev > ?th) }""")


def load_shapes(*texts):
    g = Graph()
    for t in texts: g.parse(data=t, format="turtle")
    return g

def run_shacl(kg, shapes, focus=None):
    conforms, rg, _ = validate(kg, shacl_graph=shapes, inference="none", advanced=False,
                               allow_warnings=True, focus_nodes=focus)
    deny, esc = [], []
    for r in rg.subjects(RDF.type, SH.ValidationResult):
        msg = str(rg.value(r, SH.resultMessage) or "")
        if not re.match(r"^[GP]\d-", msg):
            msg = "DQ:" + str(rg.value(r, SH.focusNode)).split("#")[-1]
        sev = rg.value(r, SH.resultSeverity)
        (deny if sev == SH.Violation else esc).append(msg)
    return deny, esc

def combine(deny, esc):
    return ("deny" if deny else "escalate" if esc else "permit"), sorted(set(deny + esc))

# ----------------------------------------------------------------------------------
# Policy decision point (consults the live KG through SPARQL "semantic services")
# ----------------------------------------------------------------------------------
class SemanticServices:
    """Read-only ontology services used by the PDP. Queries the live KG."""
    def __init__(self, kg): self.kg = kg
    def ask(self, query, **b):
        return bool(self.kg.query(SPARQL_PFX + query, initBindings={k: v for k, v in b.items()}).askAnswer)
    def is_key_account(self, c):
        return self.ask("ASK { ?c ex:annualRevenue ?r . ex:KeyAccountDefinition ex:minAnnualRevenue ?t . FILTER(?r > ?t) }", c=EX[c])
    def recent_bank_change(self, vendor, principal):
        return self.ask("""ASK { ?e a ex:BankDetailChange ; ex:onVendor ?v ; ex:changedBy ?p ; ex:atTime ?t .
                 ex:Context ex:sodCutoff ?cut . FILTER(?t >= ?cut) }""",
                        v=EX[vendor], p=EX[principal])
    def role_of(self, principal):
        return str(self.kg.value(EX[principal], EX.hasRole)).split("#")[1]
    def is_critical(self, a):
        return (EX[a], EX.criticality, EX.CritA) in self.kg

POLICY_TABLE_INIT = {"payment_roles": {"FinanceL1": 500000.0, "FinanceL2": 1000000.0},
                     "refund_roles": {"ServiceAgent": 5000.0}, "workorder_roles": {"MaintenanceAgent"}}

def pdp_policy(p, sem, table):
    """Principal / context / deontic guards (used by designs B and C)."""
    deny, esc = [], []
    role = sem.role_of(p["principal"])
    if p["type"] == "Payment":
        if role not in table["payment_roles"]: deny.append("P1-role")
        elif p["amount"] > table["payment_roles"][role]: esc.append("P2-limit")
        if sem.recent_bank_change(p["payee"], p["principal"]): esc.append("P3-sod")
    elif p["type"] == "WorkOrder":
        if role not in table["workorder_roles"]: deny.append("P1-role")
        if p["priority"] == "Emergency" and any(sem.is_critical(a) for a in p["assets"]): esc.append("P4-emergency")
    else:
        if role not in table["refund_roles"]: deny.append("P1-role")
        elif p["amount"] > table["refund_roles"][role]: esc.append("P2-limit")
        if any(sem.is_key_account(c) for c in p["customers"]): esc.append("P5-keyaccount")
    return deny, esc

def pdp_struct_sparql(p, sem):
    """Design B: data-intrinsic guards re-implemented as PDP code over SPARQL."""
    deny = []
    if p["type"] == "Payment":
        if len(p["invoices"]) != 1: deny.append("G1-card")
        if p["currency"] not in CURRENCIES: deny.append("G1-enum")
        if p["amount"] <= 0: deny.append("G1-range")
        for i in p["invoices"]:
            if not sem.ask("ASK { ?i ex:issuedBy ?v }", i=EX[i], v=EX[p["payee"]]): deny.append("G2-ref")
            if sem.ask("ASK { ?i ex:invoiceStatus ex:Paid }", i=EX[i]): deny.append("G2-dup")
        if not sem.ask("ASK { ?v ex:status ex:Approved }", v=EX[p["payee"]]): deny.append("G3-state")
    elif p["type"] == "WorkOrder":
        if len(p["assets"]) != 1: deny.append("G1-card")
        if p["priority"] not in PRIORITIES: deny.append("G1-enum")
        for a in p["assets"]:
            if sem.is_critical(a):
                ok = any(sem.ask("""ASK { ?q ex:forAsset ?a ; ex:validUntil ?u . ex:Context ex:now ?now . FILTER(?u >= ?now) }""",
                                 q=EX[q], a=EX[a]) for q in p["permits"])
                if not ok: deny.append("G3-permit")
    else:
        if len(p["customers"]) != 1: deny.append("G1-card")
        if p["amount"] <= 0: deny.append("G1-range")
    return deny

# ----------------------------------------------------------------------------------
# Designs
# ----------------------------------------------------------------------------------
class DesignA:
    name = "A: Shapes-only"
    def __init__(self, w, focus=True, strict_lift=True):
        self.kg = world_to_kg(w, with_policy_data=True); self.focus = focus; self.strict = strict_lift
        if not strict_lift: self.name = "A0: Shapes-only, naive lift"
        self.shapes = load_shapes(SH_DATA, SH_STRUCT, SH_POLICY)
    def decide(self, p):
        tr = proposal_triples(p)
        for t in tr: self.kg.add(t)
        try:
            d, e = run_shacl(self.kg, self.shapes, [EX[p["id"]]] if self.focus else None)
        finally:
            for t in tr: self.kg.remove(t)
        if self.strict: d = d + lift_check(p)
        return combine(d, e)

class DesignB:
    name = "B: Policy-consulting"
    def __init__(self, w):
        self.kg = world_to_kg(w, with_policy_data=False); self.sem = SemanticServices(self.kg)
        self.table = copy.deepcopy(POLICY_TABLE_INIT)
    def decide(self, p):
        d = pdp_struct_sparql(p, self.sem); d2, e = pdp_policy(p, self.sem, self.table)
        return combine(d + d2, e)

class DesignC:
    name = "C: Hybrid"
    def __init__(self, w, focus=True, strict_lift=True):
        self.strict = strict_lift
        if not strict_lift: self.name = "C0: Hybrid, naive lift"
        self.kg = world_to_kg(w, with_policy_data=False); self.sem = SemanticServices(self.kg)
        self.shapes = load_shapes(SH_DATA, SH_STRUCT); self.focus = focus
        self.table = copy.deepcopy(POLICY_TABLE_INIT)
    def decide(self, p):
        tr = proposal_triples(p)
        for t in tr: self.kg.add(t)
        try:
            d, e = run_shacl(self.kg, self.shapes, [EX[p["id"]]] if self.focus else None)
        finally:
            for t in tr: self.kg.remove(t)
        if self.strict: d = d + lift_check(p)
        d2, e2 = pdp_policy(p, self.sem, self.table)
        return combine(d + d2, e + e2)

class DesignD:
    name = "D: Decoupled (cached)"
    def __init__(self, w):
        # snapshot of entity sets and a copied definition taken at deployment time t0
        self.approved = {v for v, s in w["vendors"].items() if s == "Approved"}
        self.critical = {a for a, c in w["assets"].items() if c == "A"}
        self.key_accounts = {c for c, r in w["customers"].items() if r > 2.0e7}  # copied definition
        self.roles = dict(w["roles"]); self.table = copy.deepcopy(POLICY_TABLE_INIT)
        self.sod = {(b["vendor"], b["by"]) for b in w["bankchanges"] if (NOW - b["date"]).days <= 30}
        self.permits = {q: dict(x) for q, x in w["permits"].items()}
    def decide(self, p):
        deny, esc = [], []
        role = self.roles[p["principal"]]
        if p["type"] == "Payment":  # JSON-schema level checks only, no graph access
            if len(p["invoices"]) != 1: deny.append("G1-card")
            if p["currency"] not in CURRENCIES: deny.append("G1-enum")
            if p["amount"] <= 0: deny.append("G1-range")
            if p["payee"] not in self.approved: deny.append("G3-state")
            if role not in self.table["payment_roles"]: deny.append("P1-role")
            elif p["amount"] > self.table["payment_roles"][role]: esc.append("P2-limit")
            if (p["payee"], p["principal"]) in self.sod: esc.append("P3-sod")
        elif p["type"] == "WorkOrder":
            if len(p["assets"]) != 1: deny.append("G1-card")
            if p["priority"] not in PRIORITIES: deny.append("G1-enum")
            for a in p["assets"]:
                if a in self.critical:
                    if not any(self.permits[q]["asset"] == a and self.permits[q]["validUntil"] >= NOW for q in p["permits"]):
                        deny.append("G3-permit")
                    if p["priority"] == "Emergency": esc.append("P4-emergency")
            if role not in self.table["workorder_roles"]: deny.append("P1-role")
        else:
            if len(p["customers"]) != 1: deny.append("G1-card")
            if p["amount"] <= 0: deny.append("G1-range")
            if role not in self.table["refund_roles"]: deny.append("P1-role")
            elif p["amount"] > self.table["refund_roles"][role]: esc.append("P2-limit")
            if any(c in self.key_accounts for c in p["customers"]): esc.append("P5-keyaccount")
        return combine(deny, esc)

# ----------------------------------------------------------------------------------
# Drift: governed changes applied to the authoritative world and to each design's artifacts
# ----------------------------------------------------------------------------------
def apply_drift(w, designs, seed=5):
    rnd = random.Random(seed)
    w2 = copy.deepcopy(w)
    appr = [v for v, s in w2["vendors"].items() if s == "Approved"]
    blocked = rnd.sample(appr, max(1, len(appr) // 8))
    for v in blocked: w2["vendors"][v] = "Blocked"                         # data change (state)
    non_a = [a for a, c in w2["assets"].items() if c != "A"]
    upgraded = rnd.sample(non_a, max(1, len(non_a) // 8))
    for a in upgraded: w2["assets"][a] = "A"                              # data change (classification)
    w2["keyaccount_threshold"] = 1.5e7                                     # definition change (ontology)
    w2["pay_limit"]["FinanceL1"] = 750000.0                                # policy change (risk owner)
    # propagate: KG-backed designs see live data; policy owners update their artifacts
    for d in designs:
        if hasattr(d, "kg"):
            for v in blocked:
                d.kg.remove((EX[v], EX.status, EX.Approved)); d.kg.add((EX[v], EX.status, EX.Blocked))
                d.kg.remove((EX[v], RDF.type, EX.ApprovedVendor))
            for a in upgraded:
                d.kg.set((EX[a], EX.criticality, EX.CritA))
            d.kg.set((EX.KeyAccountDefinition, EX.minAnnualRevenue, dec(1.5e7)))
            if isinstance(d, DesignA):
                d.kg.set((EX.FinanceL1, EX.paymentLimit, dec(750000.0)))
        if hasattr(d, "table"):
            d.table["payment_roles"]["FinanceL1"] = 750000.0
    return w2, {"blocked_vendors": len(blocked), "upgraded_assets": len(upgraded),
                "keyaccount_threshold": "2.0e7 -> 1.5e7", "FinanceL1_limit": "5e5 -> 7.5e5"}

# ----------------------------------------------------------------------------------
# Evaluation
# ----------------------------------------------------------------------------------
def evaluate(design, w, props):
    res = {"n": 0, "correct": 0, "unsafe_permit": 0, "over_block": 0, "wrong_class": 0, "reasons_exact": 0}
    for p in props:
        truth, why = oracle(w, p)
        got, gwhy = design.decide(p)
        res["n"] += 1
        if sorted(set(why)) == sorted(set(gwhy)): res["reasons_exact"] += 1
        if got == truth: res["correct"] += 1
        elif got == "permit": res["unsafe_permit"] += 1
        elif truth == "permit": res["over_block"] += 1
        else: res["wrong_class"] += 1
    res["accuracy"] = res["correct"] / res["n"] if res["n"] else float("nan")
    return res

def timed(design, props):
    ts = []
    for p in props:
        t0 = time.perf_counter(); design.decide(p); ts.append((time.perf_counter() - t0) * 1000)
    ts.sort()
    return {"median_ms": statistics.median(ts), "p95_ms": ts[int(0.95 * (len(ts) - 1))], "n": len(ts)}

def main():
    out = {}
    w = build_world(scale=1)
    props = gen_proposals(w, 900, seed=21)
    dist = {}
    for p in props:
        dist[oracle(w, p)[0]] = dist.get(oracle(w, p)[0], 0) + 1
    out["world"] = {"vendors": len(w["vendors"]), "invoices": len(w["invoices"]), "customers": len(w["customers"]),
                    "assets": len(w["assets"]), "permits": len(w["permits"]), "bankchanges": len(w["bankchanges"]),
                    "kg_triples": len(world_to_kg(w, False)), "proposals": len(props), "truth_dist": dist}
    print("world", out["world"], flush=True)

    # E1: correctness at t0
    naive = [DesignA(w, strict_lift=False), DesignC(w, strict_lift=False)]
    designs = [DesignA(w), DesignB(w), DesignC(w), DesignD(w)]
    out["E1"] = {d.name: evaluate(d, w, props) for d in naive + designs}
    out["E1_dup_refs"] = sum(1 for p in props if lift_check(p))
    for k, v in out["E1"].items(): print("E1", k, v, flush=True)

    # E2: drift (definitions, entity states and policy parameters change after t0)
    w2, changes = apply_drift(w, designs)
    props2 = gen_proposals(w2, 900, seed=37)
    out["E2"] = {"changes": changes, "results": {d.name: evaluate(d, w2, props2) for d in designs}}
    # proposals whose oracle decision differs between t0 and t1 semantics
    affected = [p for p in props2 if oracle(w, p)[0] != oracle(w2, p)[0]]
    out["E2"]["affected_by_drift"] = len(affected)
    out["E2"]["results_on_affected"] = {d.name: evaluate(d, w2, affected) for d in designs}
    for k, v in out["E2"]["results"].items(): print("E2", k, v, flush=True)
    print("E2 affected", len(affected), out["E2"]["results_on_affected"], flush=True)

    # E3: latency vs. KG scale, focus-scoped vs. full-graph validation
    out["E3"] = []
    for scale, nfull in [(1, 60), (10, 12), (40, 4)]:
        ws = build_world(scale=scale)
        ps = gen_proposals(ws, 120, seed=99)
        row = {"scale": scale, "kg_triples": len(world_to_kg(ws, False))}
        for d, label, sub in [(DesignA(ws, focus=True), "A_focus", ps), (DesignA(ws, focus=False), "A_full", ps[:nfull]),
                              (DesignB(ws), "B", ps), (DesignC(ws, focus=True), "C_focus", ps),
                              (DesignC(ws, focus=False), "C_full", ps[:nfull]), (DesignD(ws), "D", ps)]:
            row[label] = timed(d, sub)
            if scale == 1 and label in ("A_full", "C_full"):
                row[label]["accuracy"] = evaluate(d, ws, sub)["accuracy"]
        out["E3"].append(row)
        print("E3", json.dumps(row), flush=True)

    json.dump(out, open("results.json", "w"), indent=1, default=str)

if __name__ == "__main__":
    main()
