from guardbench import *
w = build_world(1); props = gen_proposals(w, 90, seed=3)
for D in (DesignA, DesignB, DesignC, DesignD):
    d = D(w); bad = []
    for p in props:
        t = oracle(w, p); g = d.decide(p)
        if t[0] != g[0]: bad.append((p["id"], p["mutation"], t, g))
    print(D.name, "mismatches", len(bad)); [print("   ", b) for b in bad[:6]]
