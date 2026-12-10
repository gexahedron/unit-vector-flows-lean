# Independent review of the d661 binder expansion

Status: source review complete; fresh compiler and Audit acceptance pending.

Reviewed candidate `d661416eed9c2c48d49edbda836a30b9ff47b208` against parent `6528718c7c05ec233eaf4adc3bf8a1358cf7bc99`. The original provider job `148890120122` (run `48469550991`, attempt 1) contains exactly 27 compiler errors, all unknown captured local-notation names in `Actual`: `edge`, `hQ`, `W`, `p`, `s`, and `b`. The complete provider log was read independently and equals the candidate's saved log byte for byte. `GeometricFredholm` and Audit were not invoked in that failed run.

The only active Lean edits expand `Fibre`, `Iedge`, `Medge`, `Datum`, and `WB`, including the nested `RD`, within the grouped variable commands of `Actual` and `GeometricFredholm`. Independently expanding those exact old notation definitions and removing whitespace produces the candidate binder text exactly. Both files' prefixes are byte-identical apart from the explanatory comment, and each suffix from `include u hMap hBg hGnative hFnative in` through the theorem proofs and namespace end is byte-identical. The closed `Point`, `R²`, and `Parameter` aliases remain unchanged.

This preserves the intended original source telescope: the same full endpoint chords and native strip, retained datum and buffered window, state tube and weight, both Hilbert parameter directions, native central-map equality, complete finite coefficient domains and native principal/zeroth readbacks. The actual state-Fredholm implication and the exact same-section geometric-Fredholm implication retain their original source statements and proofs. Kernel elaboration of these intended types remains a fresh-check obligation.

Independently rehashed candidate UTF-8 bytes:

- `Actual.lean`: `5d9586f4f716b6a35abe3d2a9be1bb42903fe3c8e53f228ce2467d63dcb0763b`.
- `GeometricFredholm.lean`: `a59ec132e1bd261ae9af2eae95953074c244d323b0b1a2534887e9ca4b5ce4d1`.
- Inactive `AuditRetainedCoefficientsCandidate.lean`: `b4f9ebd875c4a6b78156c5f9e51b80c61e2da36d2752ae41445da3682814538a`.
- Preserved independent Audit-candidate note: `945111bc8488eacc5e0f7c4aa6ef8b8d4b79c097db6de5e4d90662b9e52b8da9`.

The activation plan now requires both supplemental payloads: the complete packet-constructor kernel type and the complete section-map elaborated definition body, with exact one-plus-one guards. The active Audit, manifest, other four implementation modules, workflow and blueprint are unchanged by this candidate. I support publication of these exact source repairs for fresh checking. Proof acceptance and any Conditional promotion still require the complete six-module-plus-Audit run, authenticated stable source/input/output receipts, exhaustive origins and public kernel types, and recursive standard-three-axiom review.
