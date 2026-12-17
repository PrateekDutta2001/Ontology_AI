import json, inspect
from collections import Counter
import guardbench as gb
w = gb.build_world(1); props = gb.gen_proposals(w, 900, seed=21)
trig = Counter(g for p in props for g in gb.oracle(w, p)[1])
types = Counter(p["type"] for p in props)
dups = sum(1 for p in props if gb.lift_check(p))
# D unsafe permits by cause, t0 and t1
def causes(design, world, ps):
    c = Counter()
    for p in ps:
        t, why = gb.oracle(world, p); g, gw = design.decide(p)
        if g == "permit" and t != "permit":
            for r in sorted(set(why) - set(gw)): c[r] += 1
    return c
d = gb.DesignD(w)
c0 = causes(d, w, props)
designs = [gb.DesignB(w), d]
w2, ch = gb.apply_drift(w, designs)
props2 = gb.gen_proposals(w2, 900, seed=37)
c1 = causes(d, w2, props2)
# spec size (non-blank lines) per guard artefact
def loc(src): return sum(1 for l in src.splitlines() if l.strip())
sizes = {"SHACL data-intrinsic (SH_STRUCT)": loc(gb.SH_STRUCT), "SHACL deontic (SH_POLICY)": loc(gb.SH_POLICY),
         "PDP deontic (pdp_policy)": loc(inspect.getsource(gb.pdp_policy)),
         "PDP data-intrinsic (pdp_struct_sparql)": loc(inspect.getsource(gb.pdp_struct_sparql))}
out = {"guard_triggers": dict(trig), "types": dict(types), "dup_refs": dups,
       "D_unsafe_causes_t0": dict(c0), "D_unsafe_causes_t1": dict(c1), "spec_loc": sizes}
print(json.dumps(out, indent=1)); json.dump(out, open("analysis.json", "w"), indent=1)
