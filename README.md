# GuardBench

Code for the paper "Constraint or Policy? A Layered Guardrail Architecture for Ontology-Grounded Enterprise AI Agents".

It compares four guardrail placements on a synthetic enterprise knowledge graph:

- A: shapes-only (SHACL)
- B: policy layer consulting the knowledge graph
- C: hybrid (OCPE)
- D: decoupled policy layer with cached definitions

Every design is checked against an independent reference oracle.

## Requirements

- Python 3.11 or later
- `pip install rdflib==7.6.0 pyshacl==0.40.2`

## Run

```
python3 guardbench.py   # experiments E1-E3; writes results.json
python3 analysis.py     # guard trigger counts and failure causes; writes analysis.json
python3 sanity.py       # quick check of each design against the oracle
```

The world and proposal generators are seeded, so decisions are deterministic. Latency figures depend on the hardware: the paper's figures were measured on a 2-vCPU cloud virtual machine with Python 3.13.

Refer to Published Book: https://www.amazon.com/dp/B0HW2T5JQP

© 2026 PRATEEK DUTTA. This work is licensed under a Creative Commons Attribution 4.0 International License (CC BY 4.0).
