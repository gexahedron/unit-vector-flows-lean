# Exact native ordered-extraction handoff

Review scope: source design only. No new Lean compilation or acceptance is claimed. This handoff is bound to main `f2f858fc694796e90d930def19daf7d940044472`; the existing source630 preglue modules remain unchanged.

## Existing exact sources

- `JainFirst/Unconditional/ContinuationCentralEquationPassage/OrderedSelectedCylinder.lean`: Git blob `769e0e72d43a6f833e041b25c08e86d0b63fdce2`.
- `JainFirst/Unconditional/ContinuationCentralEquationPassage/OrderedContinuationCore.lean`: Git blob `2a382cf2f02b22c409448896d8f726e3b7274ccd`.
- `OrderedCentreRefinement.strict_subsequence` and `literal_zero` are in `ContinuationCentralEquationPassage/OrderedCentreFamily.lean`.
- `ContinuousMap.tendsto_iff_tendstoUniformly` is in pinned Mathlib `Topology/UniformSpace/CompactConvergence.lean:335` at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## Exact retained cylindrical parameters

The existing theorem's declaration context is the following. These are source excerpts, not a new declaration. Any new `variable` command should spell its captured dependent types explicitly, avoiding the previously diagnosed Lean local-notation capture problem.

```lean
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward
```

The original family, its parameter, every proper stage (including the empty stage), both directions and the complete chord carriers are already covered by this existing extraction theorem:

```lean
theorem retained_cylindrical_ordered_levels
    (K : CylFamily) (c : HilbertParameters) (he : edge ∉ s) :
    ∃ (δc δe χ : ℝ), 0 < δc ∧ 0 < δe ∧ 0 < χ ∧
      ∀ {i : HamiltonianChord Aret (Lret chordFinish) Uret}
        {o : HamiltonianChord Aret (Lret chordStart) Uret}
        (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
        {B : ℝ}, (∀ n, (u n).energy ≤ B) →
        OrderedNativeSelectedContinuationLevels (fun _ ↦ Aret)
          (fun positive ↦ Lret (if positive then chordFinish else chordStart))
          (fun _ ↦ Uret) (fun _ ↦ Bret) u δc δe B χ := by
```

The call is `retained_cylindrical_ordered_levels hQ W s p b K c he`. It first chooses positive `δc`, `δe`, `χ`, uniformly before the complete input/output chords, sequence and energy budget. The selected wrapper should call this actual theorem, not assume a replacement extraction statement.

## The actual extraction witnesses

The returned proposition is exactly:

```lean
def OrderedNativeSelectedContinuationLevels
    (ends : Bool → StripData form) (left right target : Bool → Set M)
    (u : ℕ → ContinuationStrip D lower upper input output) (δc δe B χ : ℝ) : Prop :=
  ∃ (N : ℕ) (F : ContinuationCentreFamily
      (NativeChargedEscapingProfile ends left right target u δe B χ) N)
    (S : OrderedCentreRefinement F) (Zc : Finset ℂ) (vc : R2 → M),
    (N : ℝ) * χ ≤ B ∧
    OrderedCentralLevelOn u S.subsequence δc B Zc vc ∧
    OrderedNativeLevelEnergyBudget ends left right target u S δe B χ vc ∧
    ∀ W : Set R2, IsCompact W → W ⊆ closedStrip →
      ∀ a : ℕ → ℝ, (∀ i, Tendsto (fun n ↦ |a n - S.centre i n|) atTop atTop) →
        Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (a n)) atTop (𝓝 0)
```

Unpack one returned proof as `⟨N, F, S, Zc, vc, hCount, hCentral, hBudget, hResidual⟩`. Retain that entire tuple through both subsequent producer applications. Here `F` has `N` escaping centres plus its distinguished central zero, and `S` is its already chosen ordered refinement. `S.subsequence` is strictly increasing by `S.strict_subsequence`; its designated central centre is literally zero by `S.literal_zero`.

`hCentral` has the exact `OrderedCentralLevelOn` contract:

```lean

def OrderedCentralLevelOn
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ)
    (δ B : ℝ) (Z : Finset ℂ) (v : R2 → M) : Prop :=
  let V : Set R2 := (physicalPunctures Z : Set R2)ᶜ
  let S := closedStrip ∩ V
  (↑Z : Set ℂ) ⊆ complexStrip ∧ (Z.card : ℝ) * δ ≤ B ∧
  (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
    δ ≤ ∫ q in relativeContinuationDisk z r, continuationDensity D (u (σ n)).map q) ∧
  (∀ z ∈ complexStrip \ (Z : Set ℂ), ∃ r > 0, ∀ᶠ n in atTop,
    (∫ q in relativeContinuationDisk z r, continuationDensity D (u (σ n)).map q) < δ) ∧
  TendstoLocallyUniformlyOn (fun n ↦ stripMap (u (σ n)).map) v atTop S ∧
  ContMDiffOn IR I ∞ v S ∧
  (∀ z ∈ openStrip ∩ V, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
    ((D.complexStructure.freezeSmooth z).almostComplexStructureAt (v z))
    (form.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ D.hamiltonian (w, x)) v z).toLinearMap) ∧
  (∀ z ∈ S, z.2 = 0 → v z ∈ lower (stripParameter z.1)) ∧
  (∀ z ∈ S, z.2 = 1 → v z ∈ upper (stripParameter z.1)) ∧
  ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
    (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ stripMap (u (σ n)).map) closedStrip)
    (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) closedStrip) atTop
    (S ∩ v ⁻¹' (extChartAt I p).source)
```

`hBudget` is `OrderedNativeLevelEnergyBudget ends left right target u S δe B χ vc`; it carries the actual signed escaping profiles and the whole original energy bound on this same `S.subsequence`. `hResidual` is the all-compact-window mass conclusion already present in the displayed proposition. These fields must not be discarded and replaced by an abstract compactness assumption.

## Faithful original producer interfaces

For one fixed original full chord pair and the fixed original geometric index, the literal remaining inputs are:

1. **Fixed-index energy.** `∃ B : ℝ, ∀ v` in the complete original zero-index native fibre, `v.val.energy ≤ B`. This is a specialization of `continuation-maps--fixed-index-energy`. Choose the bound before the sequence. No energy cutoff or smaller carrier is introduced.
2. **Single-level exclusion.** Apply `continuation-maps--index-zero-single-level` to the same original sequence and the actual extracted tuple above. The literal central-only/no-concentration specialization is `N = 0 ∧ Zc = ∅`. All other level concentration sets disappear because there are no escaping indices. The input must reference the actual ordered tuple and its original full fields; it must not be a disguised sequential-compactness statement.
3. **Unbroken convergence.** Apply `continuation-maps--unbroken-limit-convergence` at index zero to that same tuple, after the exclusion result. It supplies a native limit in the same full zero-index subtype and uniform convergence on the entire compactified square along the identical `S.subsequence`. Retain the original K, parameter, full input/output chords and geometric index. Local physical convergence alone is insufficient.
4. **Actual index attachment.** For the later isolation step, `cylindrical-comparison--actual-index-attachment` supplies the exact equality of the same represented fixed-parameter derivative index with this fixed original geometric index. It must not be inferred for an arbitrary unrelated index function.

All four actions already occur in the surviving target ancestor closure. The first, second, third and fourth remain Open. The current three direct `needs` should be preserved; no retired finite-counts node or new analytic action is needed. Accepted native regularity, native zero charts, endpoint compactness, ordered extraction and common-weight construction remain their existing inputs.

To avoid strengthening a producer to an arbitrary unrelated extraction, an application may retain the one tuple returned by the existing theorem and formulate its two remaining hypotheses directly on that tuple. A generic quantification over extraction records is appropriate only when the records include exactly these original fields and the producer statement is interpreted universally over such actual ordered extractions.

## Short assembly of the intermediate hSubseq

The following is a typed proof plan, not an already compiled declaration. `hSingle` and `hUnbroken` stand for the exact two producer interfaces on the retained extraction; their final signatures must expose those inputs.

```lean
-- Fix the original K, c, full i/o and geometric index.
-- First choose B on the entire original zero-index subtype.
obtain ⟨B, hB⟩ := hEnergy
obtain ⟨δc, δe, χ, hδc, hδe, hχ, hExtract⟩ :=
  retained_cylindrical_ordered_levels hQ W s p b K c he
intro w
let u := fun n ↦ (w n).val
obtain ⟨N, F, S, Zc, vc, hCount, hCentral, hBudget, hResidual⟩ :=
  hExtract u (fun n ↦ hB (w n))
-- Apply exclusion to these exact witnesses; obtain hN : N = 0, hZ : Zc = ∅.
-- Apply original full-square convergence to these same witnesses and hN/hZ.
-- Obtain v in the identical full zero-index subtype, with hFull :
-- TendstoUniformly (fun n q ↦ (w (S.subsequence n)).val.map q) v.val.map atTop.
refine ⟨v, S.subsequence, S.strict_subsequence, ?_⟩
exact ContinuousMap.tendsto_iff_tendstoUniformly.mpr hFull
```

The domain `ChordInterval × ChordInterval` is compact. This last theorem only changes the language of convergence; it does not construct endpoint convergence, the full limit map or its index. The resulting `hSubseq` can then be passed to the new `finite_native_indexZero_fibre` core along with the same-witness index premise.

## Both original components

For the left original component, the extraction's input is the full middle chord `z` and its output is the full outer chord `x`, exactly matching `ContinuationStrip Kleft z.val x.val`.

For the right component, instantiate the same extraction at direction `!forward`, with `Kright` and `cRight`. The original `y` path becomes its input chord and the original `z` path becomes its output chord. Only their membership proofs need transport:

```lean
movingTrack_opposite_finish : Track (!forward) chordFinish = Track forward chordStart
movingTrack_opposite_start  : Track (!forward) chordStart  = Track forward chordFinish
```

Construct these transported chord subtypes with the literal same `.val` functions. This changes neither complete path nor native map and introduces no endpoint selection. Apply the one-direction finiteness argument to each original family, then feed the resulting complete `hLeft`/`hRight` into the unchanged `exists_uniformSelectedPreglues`. Its existing full outer/middle chord quantifiers and single threshold then remain exact.

## Separate NativeFiniteness source review

Candidate `NativeFiniteness.lean`, Git blob `a7b6a7971639db3958ab7e64f89c69b805d4b1f5`, was independently inspected. Its mathematical source design passes: `RetainedNativeIndexAt` retains every `NativeRegularAt` field and appends the identical represented derivative-index equality. The original zero homeomorphism transfers the actual fixed-parameter isolation to an ambient open neighborhood in `C(Square,M)`. Exact parameter and map readback then prove equality of native strips, and an injective sequence in the full zero-index subtype contradicts convergence to an isolated point. No compile success is inferred.

That generic core alone does not close the revised consumer. The selected wrapper must perform the actual extraction and the two exact producer applications above. The separately supplied original fixed-index energy bound and same-witness actual-index equality must remain explicit.
