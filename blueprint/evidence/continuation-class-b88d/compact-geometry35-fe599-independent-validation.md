# Independent complete-run validation — compact geometry35, fe599

**PASS.** The unchanged independent checker `84508d010312cb45817d4ff9e0f87df5666edd67` accepted the complete terminal log of run **48797488994**, job **150026416261**, attempt **1**, for source `fe59918d3a4805eccba235f39e45abbe04c4febf` and tree `1ac97747d1df6dcd9432363e5206cf88afa4a0ab`.

Machine result and exact input bindings: `b5ab6231ef4e40d6313ba8647766f92ab7ffeb19`.

## Actual evidence read

I retrieved the terminal job log once, without using a partial log, and independently read the actual completed job-step summaries. Step12, “Incremental build and scoped fresh checks,” and the subsequent save/package/upload steps completed successfully.

The complete raw contains **1,813,731 UTF-8 bytes**, **1,773,503 UTF-16 code units**, **4,179 split lines**, and its original BOM. SHA256 is `78561043d3c336117b8c4a5ad9e1fbd7dafa09d2a4c5abb5357e66d3b2ad21cd`, matching the builder's independently obtained complete terminal raw. The builder publishes its canonical raw parts separately; I did not upload a duplicate log.

The implementation inventory remains I5, SHA256 `525281317dc8b6a406505152ab2c8d4bc60c5268463e86bf869de4aadfd3b871`, obtained through the existing bounded inventory layers. The independent map reconstruction from those35 owners plus the reviewed audit matches the actual fe599 map digest `7a38eb87faaccfed53be644eb85afa3b8959cdacf41b462c93cfc3518aa83e6f`; its sorted bare digest is `8b1f1cd0ca1f3569d77d9947d9ff3905f35143f4e48c2ede7f5af2a69e4ae8bf`.

The audit is exactly `4c9083b5401672a09772ca4980fc8cd058285344`, SHA256 `73f564fe0847aca2217a07a44cb1049bd94297f985b8614707238939e9b474f7`, 36,055 UTF-8 bytes. No expanded inventory was published.

## Fresh execution and record coverage

The checker was executed once, unchanged, on the actual complete raw. It found the exact complete source plan at lines **2001–2109** and the sole actual strict phase at lines **3018–3676**. Every one of the **36** expected source hashes matches that plan. Each actual compiler invocation uses the required warning-as-error flag, exact fresh object/interface paths, and one pinned Lean binary; the audit executes last.

| Record or declaration class | Actual count |
|---|---:|
| PUBLIC | 46 |
| CONTRACT | 2 |
| AXIOMS | 529 |
| ORIGIN | 35 |
| TOTAL | 1 |
| Required theorems / definitions | 44 / 2 |
| All actual theorems / definitions | 86 / 443 |
| Private / exported declarations | 474 / 61 |
| Both private and exported | 6 |

All529 declaration names, actual owners, full types, required-public flags, recursive axiom lists, and origin/global summaries passed the existing completeness checks. Fingerprints retain their exact decimal spelling and are checked within UInt64 range. No strict-phase diagnostic or unfinished proof was accepted. The only recursive axioms are `propext`, `Classical.choice`, and `Quot.sound`.

Both required material records contain their full bodies: `CompactActualForestPacking.refineOriginal` and `CompactActualForestPacking.ParentExteriorJunctions`. The required authored private theorem `compact_mixed_cast_domain_mark` is uniquely resolved in its actual owner with numeric private index0, full type, and allowed recursive axioms.

## Acceptance boundary

This is independent structural execution/source/origin/material validation. The separate compiled semantic review must still assess the complete mathematical contracts and definition bodies against the original action. This receipt does not close the full conservation action or grant a publication/ref change. No source, workflow, proof scope, validator, blueprint status, or fixture suite was changed.
