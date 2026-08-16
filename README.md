# ALPS: The Austin-Law Proof-Synthesis Benchmark

Corpus, generator, judge, and evaluation harness for
**"ALPS: Measuring Valid Creativity in Large Language Models with Mathematical
Construction"** (paper link: arXiv, forthcoming).

Each ALPS instance is an equational law certified to have no nontrivial finite
model, which leaves exactly two possibilities: the law is *trivial* (it entails
`x = y`, collapsing every model), or it is *Austin* (some infinite magma
satisfies it). Solving an instance means deciding which holds and proving it —
a Lean-checked collapse proof on the trivial side, or a finite presentation of
an infinite model, certified by an automated prover, on the construction side.
Every answer is graded by a machine-validated proof certificate with no human
in the loop, and the generator mints fresh admissible laws without limit.

## Repository layout

```
appendix.pdf         technical appendix of the paper (worked example, protocol +
                     prompts, per-configuration baseline, failure analysis,
                     corpus yield, judge validation, diversity, cost)
corpus/              the released corpus (see Corpus files below)
certs/               prover certificates for the worked example (laws 12857/33436)
generator/           corpus extension + screening pipeline, and export_corpus.py
judge/               the two-channel judge and its validation harness
baseline/            automated-portfolio sweep code + complete results
llm_runs/            LLM evaluation harnesses + raw result files for every run
```

## Installation

Python 3.10+ with no packages beyond the standard library. The provers are
installed separately:

- **Vampire 5.0.1** (required — construction-channel judge and admissibility
  screening): download a release binary from
  <https://github.com/vprover/vampire/releases> or build from source
  (BSD 3-clause). Every script takes the binary path as an argument
  (`--vampire /path/to/vampire`).
- **Lean 4** (required for the trivial-channel judge): install via
  [elan](https://github.com/leanprover/elan); scripts take the Lean project
  root as `--lean-dir`.
- **Twee 2.6.1** (optional — second-prover cross-check and baseline portfolio):
  <https://github.com/nick8325/twee>.
- **E 3.3.5** (optional — baseline portfolio only): <https://eprover.org>.

## Quickstart

Validate the judge before anything else. The trivial channel self-tests
without any LLM access — seven negative controls and a positive control:

```
python3 judge/answer_spec.py --selftest --lean-dir <lean project root>
```

The construction-channel controls (positive, too-weak, too-strong; Appendix A6)
run through `judge/llm_construct.py` with your Vampire binary.

## Corpus files

| File | Records | Contents |
|---|---|---|
| `corpus/final_status.jsonl` | 10,474 | every screened candidate with its status (`TRIVIAL`, `HAS_FINITE_MODEL`, `AUSTIN_PROVEN`, `NO_FINITE_MODEL`, `SATISFIABLE_ONLY`, `OPEN`) |
| `corpus/evaluation_pool.jsonl` | 4,141 | the admissible residual: laws certified to have no nontrivial finite model; 114 carry their baseline resolution, 4,027 form the hard tier |
| `corpus/trivial_tier.jsonl` | 3,080 | laws proven trivial during screening |
| `corpus/austin_laws.jsonl` | 262 | laws proven Austin, with equivalence-class ids (195 classes) and model witnesses |
| `corpus/cert63_laws.jsonl` | 63 | the certified-easy evaluation set |
| `corpus/hard25_sample.jsonl` | 25 | the hard-tier construction evaluation set |

The tier files are derived; `generator/export_corpus.py` regenerates them from
`final_status.jsonl`, `classes_full.json`, and the sweep results, and asserts
the paper's headline counts on every run.

## Claims → artifacts

Every number in the paper traces to a file in this repository. Result files
are JSONL, one record per law per pass, appended in run order.

| Paper claim | Artifact | Check |
|---|---|---|
| Screening funnel (Table 3), 10,474 laws and statuses | `corpus/final_status.jsonl` | count rows per status |
| 195 logical classes among 262 Austin laws | `corpus/classes_full.json` | count classes |
| Diversity / transfer numbers (Appendix A7) | `corpus/transfer.json` | read fields |
| Sweep resolves 114 = 110 trivial + 4 models; hard tier 4,027 (97.2%) | `baseline/baseline_full_final.jsonl` | count resolved records by verdict |
| Budget ladder 91/8/5/4/6 (Table 4); per-configuration table (A3) | same file | group resolved laws by budget / (config, budget) |
| o3 trivial-side solves, with and without waypoints | `llm_runs/llm_autoform_o3_cert63.jsonl`, `llm_runs/llm_autoform_o3_nohints63.jsonl` (first 63 records = first pass) | count `solved` per pass |
| o4-mini 0/63; GPT-4.1 0 in every run | `llm_runs/llm_autoform_o4mini_cert63.jsonl`, `llm_runs/llm_autoform_gpt41_*.jsonl` | count `solved` |
| o3 low effort solves zero | `llm_runs/llm_autoform_o3_low.jsonl` | count `solved` |
| Reproduction run: 1/9 reproduce, 1/5 newly solve | `llm_runs/llm_autoform_o3_repro.jsonl` | compare against first-pass solved set |
| Hard-25 trivial channel: 0/25 | `llm_runs/llm_autoform_o3_hard25.jsonl` | count `solved` |
| Hard-25 construction: 0/25 for all three LLMs; failure taxonomy (A4) | `llm_runs/llm_construct_{o3,o4mini,gpt41}_hard25.jsonl` | classify final-round attempt by checks (a)/(b) |
| Worked example 12857/33436 (A1) | `certs/` + `judge/ordered_model.py`, `judge/confluence_cert.py` | rerun the checker on the certificates |
| Judge validation controls (A6) | `corpus/gold.jsonl`, `judge/answer_spec.py --selftest` | run the selftest |
| Token/cost table (A8) | all `llm_runs/*.jsonl` | sum `usage` fields per file |

## Withheld material

Two deliberate omissions, both stated in the paper:

1. **Solutions to the 63 certified-easy laws are withheld** to keep the
   trivial channel usable for future evaluation. The laws are listed in
   `corpus/cert63_laws.jsonl`; reference chains do not ship, and the submitted
   chain is stripped from every solved row of the result files, since a
   verified chain is itself a solution. Failed submissions are retained in
   full, and every count in the paper is reproducible from the retained fields.
2. **No Equational Theories Project data files are redistributed** (their
   repository's single-file redistribution rule). Laws are referenced by ETP
   number only; every corpus file here is output of our own extension and
   screening pipeline.

## Citation

```bibtex
@misc{xie2026alps,
  title={ALPS: Measuring Valid Creativity in Large Language Models with
         Mathematical Construction},
  author={Xie, Eric and Ye, Wenqian and Zhang, Aidong},
  year={2026},
  eprint={arXiv:XXXX.XXXXX},
}
```

## License

Code and data are released under the MIT License (see `LICENSE`). Vampire,
Twee, E, and Lean are third-party tools under their own licenses.
