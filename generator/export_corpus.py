#!/usr/bin/env python3
"""Export per-tier corpus files from the screening and sweep outputs.

Reads:  corpus/final_status.jsonl   (all screened candidates, one record per law)
        corpus/classes_full.json    (equivalence classes among the Austin laws)
        baseline/baseline_full_final.jsonl  (the automated-portfolio sweep)
Writes: corpus/trivial_tier.jsonl   laws proven trivial during screening
        corpus/austin_laws.jsonl    laws proven Austin, with equivalence class ids
        corpus/evaluation_pool.jsonl  the admissible residual: every law certified
                                    to have no nontrivial finite model, annotated
                                    with its baseline resolution when one exists
Run from the repository root:  python3 generator/export_corpus.py
"""
import json, collections, sys, os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def load_jsonl(path):
    with open(path, encoding="utf-8") as f:
        return [json.loads(l) for l in f if l.strip()]

status = load_jsonl(os.path.join(ROOT, "corpus", "final_status.jsonl"))
classes = json.load(open(os.path.join(ROOT, "corpus", "classes_full.json"), encoding="utf-8"))

# ---- baseline sweep: first resolution per law --------------------------------
first = {}
for r in load_jsonl(os.path.join(ROOT, "baseline", "baseline_full_final.jsonl")):
    if r.get("verdict"):
        b = int(r["budget"])
        if r["law"] not in first or b < first[r["law"]][0]:
            first[r["law"]] = (b, r["verdict"], r["config"])

# ---- equivalence classes via union-find over the proved-equivalent pairs -----
parent = {}
def find(x):
    parent.setdefault(x, x)
    while parent[x] != x:
        parent[x] = parent[parent[x]]
        x = parent[x]
    return x
def union(a, b):
    ra, rb = find(a), find(b)
    if ra != rb:
        parent[max(ra, rb)] = min(ra, rb)   # deterministic representative

austin = [r for r in status if r["status"] == "AUSTIN_PROVEN"]
for law_a, law_b in classes["merged"]:
    union(law_a, law_b)
for r in austin:
    find(r["law"])  # ensure singletons are registered

roots = sorted({find(r["law"]) for r in austin})
class_id = {root: i for i, root in enumerate(roots)}

# ---- write tier files --------------------------------------------------------
def dump(name, rows):
    path = os.path.join(ROOT, "corpus", name)
    with open(path, "w", encoding="utf-8") as f:
        for row in rows:
            f.write(json.dumps(row, ensure_ascii=False) + "\n")
    print(f"wrote {name}: {len(rows)} records")

dump("trivial_tier.jsonl", [
    {"law": r["law"], "tier": "trivial", "proved_by": "screening", "secs": r.get("secs")}
    for r in status if r["status"] == "TRIVIAL"
])

dump("austin_laws.jsonl", [
    {"law": r["law"], "tier": "austin", "class_id": class_id[find(r["law"])],
     "class_representative": find(r["law"]) == r["law"],
     "model_witness": r.get("witness"), "cert_id": r.get("cert")}
    for r in austin
])

pool = []
for r in status:
    if r["status"] != "NO_FINITE_MODEL":
        continue
    res = first.get(r["law"])
    pool.append({
        "law": r["law"], "tier": "hard" if res is None else "resolved_by_baseline",
        "admissible": True, "cert_id": r.get("cert"),
        "baseline_resolution": None if res is None else
            {"budget_s": res[0], "verdict": res[1], "config": res[2]},
    })
dump("evaluation_pool.jsonl", pool)

# ---- verify against the paper's numbers --------------------------------------
n_classes = len(roots)
n_hard = sum(1 for p in pool if p["tier"] == "hard")
n_resolved = len(pool) - n_hard
verdicts = collections.Counter(p["baseline_resolution"]["verdict"] for p in pool if p["baseline_resolution"])
print(f"check: trivial 3080 == {sum(1 for r in status if r['status']=='TRIVIAL')}")
print(f"check: austin 262 == {len(austin)}; classes 195 == {n_classes}")
print(f"check: pool 4141 == {len(pool)}; resolved 114 == {n_resolved} {dict(verdicts)}; hard 4027 == {n_hard}")
