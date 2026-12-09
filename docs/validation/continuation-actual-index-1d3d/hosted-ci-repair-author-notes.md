# Hosted CI repair author notes

## Scope and status

These are source-only repairs prepared by `integration_recovery` for the existing action `cylindrical-comparison--actual-index-attachment`. The action and acceptance gate remain **Open**. No Lean compiler was invoked for these candidates, and this note does not assert build, audit, or blueprint acceptance.

The source baseline is commit `30bdd3f53aaa1060fdf900954c3669a4bd5cb5f6`. The two repair bases and all four neck-premise dependencies below were read at that exact commit and were unchanged from the earlier immutable `dd25f369ef16bfe6896d05ca6a339fdfaa7fab19` inspection. Only unreferenced Git blobs were created by this author; the parent coordinator controls publication.

The observed errors came from hosted run `48385109274`. Their immutable diagnostic blobs are `3e262d88327eb87a983e7400fb1dafbc4c87a6e3` for FiniteHStateIndex and `ff3aadcab7933e33f687750d98f6e2de289d4b53` for NonnegativeEndPackage. The failed run is evidence of the initial failures, not validation of these candidate repairs.

## Owned repair files

| File | Base Git blob | Candidate Git blob | Candidate SHA-256 | Bytes |
| --- | --- | --- | --- | ---: |
| `JainFirst/Unconditional/ContinuationActualIndexAttachment/FiniteHStateIndex.lean` | `f082136de55df4875577b778d70a95935c6c0974` | `9ab4c38208c9e6568483b5d7e1018d02ee711543` | `189eaa3ac17f62f0331f9836d3724a93176b785e964b2ffd81d9982d038762b2` | 16658 |
| `JainFirst/Unconditional/ContinuationActualIndexAttachment/NonnegativeEndPackage.lean` | `59539f3029b98f59b62c3aa2dba01100de17c684` | `d5c544671649864f55749fdb53c08aa07e7362d3` | `0dceb62bb089b2abf5108b1c8ac2734bae6852d84bf25e7a630205ddcbcf53a7` | 12778 |

### FiniteHStateIndex

The theorem statement of `finiteH_stateIndex_of_originalGeometry`, its downstream calls, and its axiom guard are unchanged. The source differences are:

1. Open `JainFirst.NativeInterface`, alongside its existing V2 namespace, to resolve the existing `Chord` and `AdmissibleWeight` names.
2. Open `_root_.JainFirst.Unconditional.ContinuationData` to resolve the existing `AdmissibleContinuationFamily` name.
3. Derive the canonical local finite-dimensional instances for `Fibre →L[ℝ] Ambient` and `Point →L[ℝ] Feature`, followed by `ProperSpace FeatureJet`. These are the same three declarations already used by the reviewed interop consumer. No hypothesis, chart, radius, weight, or geometric datum is introduced.
4. Preserve the original rotation certificate with the proof copy below before destructing the copy. The original `hRot` is still passed to all five later calls; no witness is selected or replaced.

```lean
  have hRotFields : MovingFrameRotationData v F := hRot
  obtain ⟨T₀,T₁,Td,hT₀,hT₁,hTd,hMat⟩ := hRotFields
```

The defining namespaces were checked in `ContinuationData/PerturbationCore.lean` (Git blob `183703acf65bc3d2c147076162b8f1c03fb6aa57`), `NativeInterface/Data.lean` (`3f7a07a61218eaf8e46482d51d412ddd194dfa45`), and `NativeInterface/Sobolev.lean` (`e5d7bd1329d92e2ebe94d4eca772c7cd3a361832`). `SpatialStripNonlinearSection.lean` (`2469889f99536273699b24547959c5ad0d5fbb5b`) declares the actual `ProperSpace E` and `ProperSpace Z` premises of `SpatialStripTube.spatialSection`. The concrete fibre already has product and finite-function proper-space instances; the added canonical instances supply properness for its feature jet.

### NonnegativeEndPackage

The only source substitution is:

```diff
-open JainFirst.Unconditional.ContinuationActualIndex
+open _root_.JainFirst.Pairwise
```

The imported maintained template `FiniteTranslatedSelectedHEndPackage.lean` (Git blob `533e92f8dbe10bd5eb46f629e21d801a8453a328`) declares its theorem inside `JainFirst.Pairwise.NativeCylindricalSelectedComparison`. Its relative namespace opens were copied into this relocated module. Restoring that Pairwise parent makes the existing `GraphTrace` and sibling namespace opens resolve. The removed ActualIndex namespace was not declared by the imported template. The entire theorem and its axiom guard are byte-for-byte unchanged.

## Exact nonnegative-neck premise checks

Every direct use of `hT` in the StateIndex proof was checked against the maintained callee's declaration. All four callees require `0 ≤ T`, matching the consumer. No strict `0 < T` premise remains at these direct calls, and the zero-neck member is not replaced.

| Callee | Immutable Git blob | Checked premise |
| --- | --- | --- |
| `JainFirst.Unconditional.ContinuationActualIndex.finiteH_fixedCartesian_sameIndexData` | `62e37a7da657dfe74018ad5f801f7f80eac812cb` | `(hT : 0 ≤ T)` |
| `JainFirst.Unconditional.ContinuationActualIndex.finiteH_frozenNativePair_cancels` | `490cea06f849a2a515ada85bca54b69d45185b0c` | `(hT : 0 ≤ T)` |
| `JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_fixedFeatureTailRate_of_originalSignedJets_nonnegative` | `867650bd301dec9de4e31428adb044329830ee0b` | `(hT : 0 ≤ T)` |
| `JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_fixedTraceAndCoefficientRate_of_originalSignedJets_nonnegative` | `23998922a30c2b232fb8d02251c820ea85aa28ac` | `(hT : 0 ≤ T)` |

### JainFirst.Unconditional.ContinuationActualIndex.finiteH_fixedCartesian_sameIndexData

Source: `JainFirst/Unconditional/ContinuationActualIndex/FiniteHFixedFredholmOperatorInputs.lean`; SHA-256 `ea5fc6721c0d645f64bab6d80ae9630475e095468527ba8ed330268932c3685e`; 7585 bytes.

```lean
theorem finiteH_fixedCartesian_sameIndexData
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) {T : ℝ} (hT : 0 ≤ T)
```

### JainFirst.Unconditional.ContinuationActualIndex.finiteH_frozenNativePair_cancels

Source: `JainFirst/Unconditional/ContinuationActualIndex/FiniteHFrozenEndCancellation.lean`; SHA-256 `d95af3c57fe546ef67a894386bc2c47b937a6f7b9a2957aff7e5eb0dc8099db8`; 14672 bytes.

```lean
theorem finiteH_frozenNativePair_cancels
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
    {A : StripData (ωE)} {O K : Set Target}
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) {T : ℝ} (hT : 0 ≤ T)
```

### JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_fixedFeatureTailRate_of_originalSignedJets_nonnegative

Source: `JainFirst/Unconditional/ContinuationActualIndexAttachment/NonnegativeFeatureTail.lean`; SHA-256 `cdee91b4531d49e56526508852e06c92e64e79f73eaca326b5e3fd18fc466fc8`; 22615 bytes.

```lean
theorem finiteH_fixedFeatureTailRate_of_originalSignedJets_nonnegative
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
    (forward : Bool) {T : ℝ} (hT : 0 ≤ T)
```

### JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_fixedTraceAndCoefficientRate_of_originalSignedJets_nonnegative

Source: `JainFirst/Unconditional/ContinuationActualIndexAttachment/NonnegativeRates.lean`; SHA-256 `688449c1931301cf0e9c4a19efcd7d5cba550ad4bff021ecfab8015479a3438b`; 11489 bytes.

```lean
theorem finiteH_fixedTraceAndCoefficientRate_of_originalSignedJets_nonnegative
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
    (forward : Bool) {T : ℝ} (hT : 0 ≤ T)
```

## Consumer provenance update

The interop consumer comment is repinned from `ef8e08d8f6918e0fa2285c1ad0713dc47acfab21` to peer commit `02600358a0e7149dc36b6a763656b37e99a7486b`. Its prior blob is `bd4a285eb6361f2b35e4994f44ba13e7d7d91e71`; the comment-only candidate is `37c92fd9948f5627647d7fa2a4040f71ce4ca12a`, SHA-256 `5ed9078b01df8a70b41838d9681c7c83952d40536cfd3ebab771d678435679dd`, 21966 bytes.

This is exactly one commit-string substitution. The mathematical body is byte-for-byte identical, including the existing `W forward hform` application. The peer source is adopted and reviewed separately by the coordinator and independent reviewer; this author has not modified any peer file.

## Independent source review and validation limits

`integration_reviewer` independently checked the exact two repair blobs, defining namespaces, three canonical instances, unchanged statements and guards, and all listed source substitutions. The source-review blob is `7e6ed99034b5077babfa25bcc282aa999583dc23`; its binding is `36cd35db383839f6a149a5e225caf529a73064b9`. That review covers the two owned CI repairs. It is not a successful Lean build.

The next acceptance step is a hosted Lean build against the coherently published source tree, followed by the required audit and action gates. New errors may become visible after these initial elaboration failures are removed. No action promotion, theorem weakening, admission, peer rewrite, or paper change is part of this repair.
