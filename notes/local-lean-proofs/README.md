# Locally checked P vs NP project lemmas

These proofs were developed by Jaime Nistal with OpenAI Codex assistance against upstream commit [7f4d3f0](https://github.com/open-goat/pequalnp-proofs/commit/7f4d3f02215926e7d931d23c01d1fab581a93457). They passed local Lean 4.36.0 checks with the pinned Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The audited declarations use only Lean's standard axioms: `propext`, `Classical.choice`, and `Quot.sound`.

| Project task | Local proof |
| --- | --- |
| L-meta-2352 | [Boolean gate truth propagation](L_meta_2352.lean) |
| L-meta-2412 | [One-leaf Boolean circuit structure](L_meta_2412.lean) |
| L-meta-452 | [Dimension bound for independent vectors augmented by one vector](L_meta_452.lean) |

As of 2026-11-27 UTC, the upstream project desk returned `not_open` for all three IDs. These files are archived outside the upstream submission path. They were not submitted, accepted, or credited upstream and do not resolve P vs NP.

After setting up the pinned Lean project in this fork, run from `lean/`:

```sh
lake build PEqualNP.Defs
for proof in ../notes/local-lean-proofs/*.lean; do
  lake env lean "$proof"
done
```
