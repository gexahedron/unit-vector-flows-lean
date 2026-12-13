# Compact rectangular endpoint-gauge strict check

The original frozen V416a implementation and V417a all-origin auditor both passed their first fresh strict check, unchanged, on Linux x86_64 with Lean 4.36.0. The unchanged project entry point was used: `tools/lean/local_ci.py build --fresh --memory-mib 10000 --jobs 1`. All sources are an exact three-file additive overlay on public main `1a4cea7ffec45a47789fb68792a77c1ce0fac158`; no candidate commit or synthetic merge was created.

The bootstrap restored only the official pinned Mathlib cache closure of the three imports of `FiniteWeightedBoundary`: 1,384 cached files. No cold whole-repository build was run. The stock dependency itself was compiled before the two candidate roots.

## What was checked

- Two fresh strict roots with `-DwarningAsError=true -j1 -M10000`, both exit 0 and stable source/import artifact hashes.
- The complete implementation inventory: two public theorems, two literal Std3 guards, one origin, no private/generated declarations or authored instances.
- Each theorem uses exactly `propext, Classical.choice, Quot.sound`. The chain proof was verified to call the entrywise gauge proof.
- All 13 inherited project artifact companions remained byte-stable across the fresh pass. The strict auditor was compiled and executed, not merely imported from cache.
- Original implementation SHA256: `5ee38d16176ff59ee5f7ee08da8ef1c00c72b1f9d162e5d7db17ab53de62ec06`.
- Original auditor SHA256: `f0ea924f5e799653171ef7d7a99aaa1710ae8d6bf90d05a7ad0e6edbbfdbde43`.

## Exact proof scope

For the same finite dependent fibres, original unit weights, source gauge and target gauge, the entry lemma identifies the endpoint-scaled raw count with the gauged count. Given the raw count-chain equation and both entrywise operator gauge readbacks, the chain lemma concludes `I * d = Q * I`, where `I : Matrix Y X K` has target rows and source columns. It does not manufacture any native count, representative, gauge readback, raw chain equation, based homotopy or analytic premise.

This is isolated supporting proof evidence, not action acceptance. In particular it does not close `vertex-zero--incidence-order`, the six compact chain identities, #492 or #505. No hosted job, Mac, public branch or blueprint status was changed.

## Evidence

`checked.json` gives source Git/SHA256 pins, exact configured runtime, checker/configuration pins and per-root results. `audit.txt` preserves the complete fresh auditor signatures and recursive axiom/origin output. `strict-results.json` and `strict-inherited.json` retain the strict artifact hashes and stability results; `validation.log` and `mathlib-cache.log` record the original entry-point and bootstrap output. Only execution-specific absolute paths are replaced by portable labels. This directory is prepared for independent readback and is not itself a publication.
