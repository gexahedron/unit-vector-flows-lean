# Owner compiler-repair receipt: compact f1b section-variable hygiene

Status: two minimal source candidates for independent review and retry. No compilation or fresh acceptance is claimed.

## Exact sources

| Source under JainFirst/Unconditional/ContinuationLevelClass | Before | After |
| --- | --- | --- |
| CompactOriginalGraphInput.lean | 9ea3aeb982fe170929c5f44ded4d8456a709737f | 89c85976df9a62260d23841615fb520471aaf24f |
| CompactOriginalPlaneVacantWholeMark.lean | be3dc91ceb505399f0a67b83b14c6711fce4b023 | ac4c91224721f152f931d824c8d5eabc0467a9dd |

Complete diagnostic packet: 9c9564f982cb83b55aa00bc9f4f607d690fc1527.
Source head f1b112ff9d56ec244607516f6e6c9db3b263b97c; tree 4882f8ab20d8b9272c28ef81f2e0e04de975e6ba.
Run 48683353014, job 149639680087, attempt 1.
Complete raw SHA256 08ea3868f9308f45d0c8ba4cdc2af7e7fba7821d4efc2754a13a27ef15a2aad5.

## Observed diagnostics

The full GraphInput block reports that the private helper and central/retained theorems' proof tactics are never executed, then reports missing declarations when later theorems and guards reference them. The affected declarations use the outer D/L₀/L₁/input/output variable context. The signed and all-site theorem contexts with an explicitly supplied family do not have the same missing-section setup; they reach the later references.

The full PlaneVacant block similarly reports the entire first proof as never executed and then unknown D', p, N, Q₀, ι and nLevels in the later theorem contexts. These are section-variable/declaration cascades, not evidence that the displayed mathematical proof steps have become unnecessary.

No tactics or genuine assumptions are removed to silence these diagnostics.

## Exact repair

GraphInput changes only its existing outer variable block:

```lean
variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
```

This replaces the corresponding uses of the local Ω and X notations in section variable declarations by their literal intended types, so the same explicit E occurs in the dependent declaration context.

PlaneVacant makes the same literal replacement in its existing outer D/labels/chords block, and changes only the later D' section binder from ι → ContinuationData Ω to ι → ContinuationData (sphereProductForm (Dart E)).

These are the same literal section types already used in the direct primary CompactBubbleExtractionCases.lean, blob e7c04206262eba548bee41313c4685299418b49a, and the corrected compact occupied-plane source OriginalCompactPlaneOccupiedUniform.lean, blob 3b46c2495089f092fe7949bfc0f485cc2bde7d9e. Local Ω/X notation within theorems is retained.

## Mechanical preservation

Complete-file reverse substitutions reproduce both exact old blobs. There is one changed section block in GraphInput and two in PlaneVacant. Every theorem declaration header, conclusion, proof body, import, axiom guard and declaration name/kind is otherwise byte-identical. Thus the five GraphInput public heads and its private helper, and all three PlaneVacant public heads, retain their intended mathematical hypotheses and outputs.

This repairs hygiene of the intended dependent types; it does not equate previously failed elaboration with a verified old theorem. The unchanged mathematical bodies must now be elaborated and checked by the normal strict compiler and exhaustive audit. No linter suppression, sorry, extra assumption, callback, selector or target-image premise was introduced.
