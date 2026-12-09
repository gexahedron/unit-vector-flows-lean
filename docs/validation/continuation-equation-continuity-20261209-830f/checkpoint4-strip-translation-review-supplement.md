# Strip translation extraction: independent review supplement

**Result: source-equivalence review passed; fresh Lean elaboration is pending.**

The full current inventory contains **56 implementation roots**, plus the existing audit. Its SHA256 is `5c009fa4042f3a1a6fa967092497b8c4fa014c12bb82ea5d8a621e416ced8acc`. Exact per-source hashes and the prior review/snapshot bindings are in the accompanying JSON.

The two complete declarations `exists_translation_dist_le_of_tails` and `stripMap_tails` in `StripJetTranslation.lean` are copied byte-for-byte from the original generic block. The shared block SHA256 is `f3661b68721b8e5b3eb9150b4b79a156cef410950869cd4d94c057cf60f8e962`. Original attribution is retained, and the original source is unchanged.

Comparison with the exact checkpoint 4 source snapshot verifies that `FramesJetsFixed` changes only its import and the namespace opened for those two lemmas; `FramesJetsReadout` removes exactly one redundant import. Every other prior implementation byte is unchanged. No theorem statement or proof body in the consumers was changed.

An independent recursive import scan confirms that these changes remove exactly **27 original project dependencies**, add only the lightweight translation module, and introduce no missing project import or owned import cycle. The donor qualification report lists five remaining cold dependencies; its artifact qualification is separate from this source review.

The generated audit still has the earlier 55-implementation scope and must be regenerated to include the new origin and both public heads. The extraction and all affected consumers still require fresh strict Lean checking; copying a proof verbatim does not certify its new import context. The original action remains Open.

The separate paper/native direction-convention question remains under investigation at the count bridge. This extraction retains the original `atTop`/`chordFinish` and `atBot`/`chordStart` conventions exactly. It changes no manuscript, action statement, preglue orientation, or selected family.
