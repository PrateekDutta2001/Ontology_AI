# Ontology_AI
The prototype also surfaced two genuine pitfalls, which the paper reports openly. SHACL sets severity per shape, not per rule, so a "warn" rule placed in a "deny" shape becomes a hard denial. And converting a tool call to RDF silently merges duplicate references, so a duplicated invoice can pass an "exactly one invoice" check. 
