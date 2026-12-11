# FrozenGraphClassTransport: bounded constructor elaboration repair

**Candidate:** `c8ebce91003338a34881121c4f9cf76b8cde7f1e`  
**Executed source:** `c961b9a16e12fe5bca612080c09714ab63b0db13`  
**Machine/delta:** `77a4b1a0a6980483865b89941d0f28fae2564f6e`

This is an uncompiled source candidate for the actual a349 failure. It retains every public contract and the same original graph maps, frozen payload, lower-pair shear and class interpretation.

## Actual diagnostic

Complete packet `8027ceaf02e696bdd6075361fa228a7465764601` binds source a349, run 48766651866 / job 149919965743 and canonical raw SHA256 `1f3f741dc1c4cc5fe5092ee39df29897a33f31a6844612233695ca5f3efff3ac`. The raw manifest is `57e0239447b2e86adc43b06b763200495d6f2ce0`; the complete owner block occupies raw lines 3022–3139.

The first timeout is at line186, while elaborating the absolute sphere constructor in `frozenOutgoingGraphClass`. The readback proof repeats that constructor at line223 and also exhausts weak-head normalization; line213 reports exhausted normalization during this proof. Later unknown-definition and missing-parameter messages follow from the outgoing definition failing. The preceding lower-pair homotopy proof already printed exactly the three standard axioms in this execution.

## Exact five-region change

The replacement supplies the named implicit ambient argument `(X := TopCat.of Target)` at the sphere constructor, its two adjacent lower/upper disc constructors, and the repeated sphere expression in the readback proof. The proof-only native sphere constructor additionally specifies the already original `(D := D) (p := p)`.

These annotations bind the objects already required by the unchanged result types. They avoid asking elaboration to recover the ambient category through the expanded polygon/homology type, or the original datum/site through the frozen complex structure. No algebraic operation or selected representative changes.

The actual source `RelativeEvaluationCore.lean`, blob `bd0bb2257d6534ed9ae069edb0be5d0c8f4d26ef`, declares the implicit `X : TopCat` and the `disc`/`absolute` constructors. The existing `nativeFrozenSphereLabelledClass_eq_literal_absolute` at blob `c50d39cbc0b6dffb7fa24c6c051497a74c5565c1` already uses these exact explicit ambient, datum and site arguments. The original payload constructor and the accepted coefficient-label/map APIs were read as supporting definitions.

## Exact preservation and material accounting

Full forward/reverse substitution reproduces both entire files. All nine public headers and all five private headers are byte-identical. Imports, section binders, options and all five axiom-print commands are unchanged. No heartbeat or transparency limit is raised.

There are six public/private definition bodies in this source. Five remain byte-identical. The `frozenOutgoingGraphClass` source body honestly changes by the three explicit ambient arguments; the complete old/new definition and hashes are in the machine report for the next bounded material-inventory rebind. Its sphere remains the original continuous sphere's oriented absolute class, its lower disc remains the pushforward of the original relative class under the existing single-pair shear, and its upper disc remains literal.

No extra premise, upper-brane shear-invariance claim, weakened class equality, replacement node, altered forest index or scalar evaluation is introduced. No mathematical discrepancy was found in the affected construction.

## Status

The replacement was saved and fetched back exactly. Independent source review and actual compiler validation remain pending; this report does not claim that the timeout is cleared at runtime. No ref, workflow, audit control, source inventory or action status was changed.
