# Endpoint notation repair after hosted run 2

This is the author's narrow diagnostic/source analysis; independent source review and the next hosted proof check are separate gates.

The immutable hosted artifact has SHA256 `740ea42b3e28dfdaf8934537fa6835c4463107fd897f1504c5de55201eae9673` and proof commit `a1113b5bde6e6669eb5b136d78dc00b29b17b7c5`. Its log `runs/1796834142367108834/logs/incremental.log` reports the missing quotation precheck for `(upperBrane edge hR s).support`, an ambiguous `movingLowerTrack`, and the resulting missing local-notation elaborator messages.

Only `EndpointPaperGeometry.lean` changed. Its bound pre-source hash is `17d901cc08aaa22e9eab10fbac170f13aa746359eb24daec6ebbdfac58f3612d`; repaired hash is `35f6ca2a1b9a217fb068dd14695e9471ac4a96673bb4d0b01e1c14d82400ecde`. An exact transformation check against the ZIP's bound source confirms precisely these two changes:

- Local `L` names `JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack`, with every original argument retained. This is the literal track used by the selected `Family` and its `lower_slice_support` and collar fields.
- Local `U` uses `JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)`. This is the same support function and same brane as the original dot-notation expression. It avoids projection syntax inside the notation quotation without changing any option.

No theorem binder, proof body, hypothesis, boundary set, selected family, source coordinate, end sign, or convergence quantifier changes. The already incrementally compiled `EndpointEquation` and `EndpointJets` are byte-identical to their source bindings in this artifact. No local compiler was run. Full fresh-stage and application-audit acceptance remains pending.
