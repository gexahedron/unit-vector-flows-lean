module

public import JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral
public import JainFirst.Unconditional.ContinuationWeight.ZeroHEndRates
public import JainFirst.Unconditional.ContinuationData.Interfaces
public import JainFirst.Unconditional.SelectedWeight.Interfaces
public import JainFirst.Pairwise.CylindricalGraphFredholmWeight
public import JainFirst.Pairwise.OrdinaryStageBaseEndApplication

/-!
# Common continuation end weight: statements and interfaces (no proofs)

Blueprint action `continuation-analysis--common-weight` ("Choose the continuation end weight"):
"One retained positive weight is admissible for every actual end operator in each required endpoint
family of `K_b`."

Inputs (all `proved`):

* `continuation-data` (`JainFirst/Unconditional/ContinuationData/`: `AdmissibleContinuationFamilies`,
  exact negative/positive collars `exact_negative` on `Iic 0` and `exact_positive` on `Ici 1` for
  every parameter `b : HilbertParameters`);
* `ordinary-stage-data--chord-finiteness` (finite chord carriers for all stages `s`, including the
  protected base stage `s = ∅`);
* `cylindrical-test-curves--whole-cylindrical-chords-finite` (finite chord carriers for the
  retained cylindrical physical/final compact ends and noncompact outgoing/incoming ends).

One single positive weight `δ > 0` is simultaneously admissible for EVERY required endpoint family
of `K_b`:

1. **Ordinary-stage family `P : OrdinaryStageFamily G φ a F aL`, ALL stages `s : Finset E`**
   (`OrdinaryStageAllStagesAdmissible`):
   * all proper stages `s ≠ ∅` (`StageWeight G φ P δ`, including `EndSpectralRealization`,
     Fredholm end models, C¹ end decay above `δ`, and empty full-stage carrier under
     `FinalDisjoint G`), together with their final-time frames `chordFinalFrameData (P.data s) hσ`
     at the exact same spectral gaps and with `ZeroHEndRateWitness` above `δ`;
   * the protected base stage `s = ∅`: literal product nondegeneracy `baseStage_nondegeneratePair`,
     `BaseStageNativeAdmissible G φ a F aL δ` (realized product end gaps above `δ`), sharper
     block-diagonal summed-norm coercivity without `√|V|` loss whenever local trine
     `PairRegularityAcceptance ... δ` holds, together with `chordFinalFrameData (P.data ∅) hσ`
     at the exact same gaps and with `ZeroHEndRateWitness` above `δ`.
2. **Retained cylindrical compact ends** (`CylindricalCompactEndsAdmissible`):
   * physical ends `originalHeightData hRef upper hUpper a_cyl i` (`i : Finset E × Bool`):
     `NondegeneratePair` and `JainFirst.NativeInterface.AdmissibleWeight δ (gap i g) ∧ EndSpectralRealization`;
   * final-time ends `originalFinalData hRef upper hUpper a_cyl i`:
     `NondegeneratePair`, `JainFirst.NativeInterface.AdmissibleWeight δ (gap i g) ∧ EndSpectralRealization` at the exact
     same gaps, and `ZeroHEndRateWitness` with `δ < W.rate` for every chord and end direction `out`.
3. **Retained noncompact edge-first cylindrical ends** (`CylindricalEdgeEndsAdmissible`):
   * outgoing ends (`W.outgoingProfile`, all stages `s : Finset E`) and incoming ends
     (`W.incomingProfile`, all proper stages `s` with `edge ∉ s`) over the exact `actualSharedData`,
     `lowerBrane` and `upperBrane`: literal `NondegeneratePair`, literal `EndSpectralRealization`
     above `δ`, `ordinaryCountWindow` containing `δ`, and `ZeroHEndRateWitness` with `δ < W.rate`.
4. **Parameter invariance across all `b : HilbertParameters`**
   (`ContinuationFamilyEndpointsAdmissible`):
   for every admissible continuation family `K` constructed by `ContinuationData` and every
   `b : HilbertParameters`, the negative (`Iic 0`) and positive (`Ici 1`) collar end operators of
   `K.family.data b` coincide identically with those of the fixed endpoints, so the single retained
   weight `δ` serves all `b` simultaneously.

No regularity selection, continuation sections, continuation Fredholm proof, or compactness is
claimed here.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationWeight

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
  JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.CylindricalGraphFredholm JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.OrdinaryStageBase
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "IV" => nativeVertexModel V
local notation "σₛ" => sphereProductForm D
local notation "hσₛ" => sphereProductForm_isSymplectic D
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex

/-! ## 1. Ordinary-stage endpoints (all stages `s`, including the protected base stage `∅`) -/

/-- Final-time frame admissibility and common decay-rate witness above `δ` for one ordinary stage
`s` of a member `P`. -/
def OrdinaryStageFinalFrameAdmissible {a : D → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) (δ : ℝ) : Prop :=
  let A := P.data s
  let A' := chordFinalFrameData A hσₛ
  let L₀' := chordFinalLowerBrane A B₀
  let L₁ := nativeStageBrane s
  NondegeneratePair (I₀ := L₀'.model) (I₁ := L₁.model) A' (hσₛ).isNondegenerate
    L₀'.embedding L₁.embedding (fun _ x ↦ x) ∧
  (∀ g : mixedStageChord G A s,
    ∃ gap : ℝ, JainFirst.NativeInterface.AdmissibleWeight δ gap ∧
      EndSpectralRealization A B₀ L₁ (chordFlow A 0) g gap ∧
      EndSpectralRealization A' L₀' L₁ (fun _ x ↦ x) (chordFinalFrameChord A hσₛ g) gap) ∧
  (∀ (g : mixedStageChord G A s) (out : Bool),
    ∃ (p : L₀'.carrier) (q : L₁.carrier)
      (_ : L₀'.embedding p = g.val chordFinish)
      (_ : L₁.embedding q = g.val chordFinish)
      (W : ZeroHEndRateWitness (Module.finrank ℝ L₀'.modelSpace) A' L₀'.embedding L₁.embedding
        out p q), δ < W.rate)

/-- One positive weight `δ` is simultaneously admissible for **every** stage `s : Finset E` of an
ordinary-stage member `P`:
* all proper stages `s ≠ ∅` (`StageWeight G φ P δ`, plus `OrdinaryStageFinalFrameAdmissible`);
* the protected base stage `s = ∅` (literal product nondegeneracy `baseStage_nondegeneratePair`,
  native end spectral gaps above `δ`, sharper block-diagonal summed-norm coercivity whenever local
  `PairRegularityAcceptance` holds at `δ`, and `OrdinaryStageFinalFrameAdmissible`). -/
def OrdinaryStageAllStagesAdmissible {a : D → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) (δ : ℝ) : Prop :=
  StageWeight G φ P δ ∧
  NondegeneratePair (I₀ := IV) (I₁ := nativeStageModel (∅ : Finset E)) (P.data ∅)
    (hσₛ).isNondegenerate (vertexBraneParam G φ) (nativeStageParam ∅) (chordFlow (P.data ∅) 0) ∧
  (∀ g : mixedStageChord G (P.data ∅) ∅,
    ∃ gap : ℝ, JainFirst.NativeInterface.AdmissibleWeight δ gap ∧
      EndSpectralRealization (P.data ∅) B₀ (nativeStageBrane ∅)
        (chordFlow (P.data ∅) 0) g gap) ∧
  OrdinaryStageFinalFrameAdmissible G φ P ∅ δ ∧
  (∀ s : Finset E, HeightStage G s → OrdinaryStageFinalFrameAdmissible G φ P s δ)

/-! ## 2. Retained cylindrical compact endpoints (`originalHeightData` and `originalFinalData`) -/

/-- One positive weight `δ` is admissible for every retained cylindrical compact physical end
`originalHeightData` and final-time end `originalFinalData` (`i : Finset E × Bool`), without
reselecting the height parameter `a_cyl`, together with a `ZeroHEndRateWitness` above `δ` at every
chord and end direction `out`. -/
def CylindricalCompactEndsAdmissible (edge : E)
    {Jref : SmoothAlmostComplexStructure Iₛ Mₛ} (hRef : (σₛ).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ)
    (hUpper : ∀ i, (σₛ).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (a_cyl : D → Vec3) (δ : ℝ) : Prop :=
  0 < δ ∧
  ∀ i : Finset E × Bool,
    let A := originalHeightData hRef upper hUpper a_cyl i
    let A' := originalFinalData hRef upper hUpper a_cyl i
    let L₀' := chordFinalLowerBrane A B₀
    let L₁ := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i
    NondegeneratePair (I₀ := (B₀).model) (I₁ := L₁.model) A (hσₛ).isNondegenerate
      (B₀).embedding L₁.embedding (chordFlow A 0) ∧
    NondegeneratePair (I₀ := L₀'.model) (I₁ := L₁.model) A' (hσₛ).isNondegenerate
      L₀'.embedding L₁.embedding (fun _ x ↦ x) ∧
    (∀ g : nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge A i,
      ∃ gap : ℝ, JainFirst.NativeInterface.AdmissibleWeight δ gap ∧
        EndSpectralRealization A B₀ L₁ (chordFlow A 0) g gap ∧
        EndSpectralRealization A' L₀' L₁ (fun _ x ↦ x) (chordFinalFrameChord A hσₛ g) gap) ∧
    (∀ (g : nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge A i) (out : Bool),
      ∃ (p : L₀'.carrier) (q : L₁.carrier)
        (_ : L₀'.embedding p = g.val chordFinish)
        (_ : L₁.embedding q = g.val chordFinish)
        (W : ZeroHEndRateWitness (Module.finrank ℝ L₀'.modelSpace) A' L₀'.embedding L₁.embedding
          out p q), δ < W.rate)

/-! ## 3. Retained noncompact edge-first cylindrical endpoints (`actualSharedData`) -/

/-- Admissibility of `δ` for one noncompact edge-first cylindrical pair
`(actualSharedData, lowerBrane profile, upperBrane s)`: literal `NondegeneratePair`, literal
`EndSpectralRealization` above `δ`, `ordinaryCountWindow`, and `ZeroHEndRateWitness` with
`δ < W.rate` for every chord and end direction `out`. -/
def CylindricalEdgePairAdmissible (edge : E)
    {Jref : SmoothAlmostComplexStructure Iₛ Mₛ} (hRef : (σₛ).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ)
    (hUpper : ∀ i, (σₛ).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
    (a_cyl : D → Vec3) {profile : ℝ → ℝ}
    (hprofile : ContDiff ℝ ∞ profile) (s : Finset E) (δ : ℝ) : Prop :=
  let A := actualSharedData edge hRef upper hUpper s a_cyl
    (R * GraphTrace.horizontalTraceRotation.im)
  let hA := SmoothTwoForm.IsSymplectic.prod
    GraphTrace.cylindricalTraceAmbientForm_isSymplectic
    (sphereProductForm_isSymplectic (RemainingDart edge))
  let L₀ := lowerBrane G φ edge (originalHeightData hRef upper hUpper a_cyl (∅, false)) hprofile
  let L₁ := upperBrane edge hR s
  NondegeneratePair (I₀ := L₀.model) (I₁ := L₁.model) A hA.isNondegenerate
    L₀.embedding L₁.embedding (fun _ x ↦ x) ∧
  (∀ g : HamiltonianChord A L₀.support L₁.support,
    ∃ gap : ℝ, JainFirst.NativeInterface.AdmissibleWeight δ gap ∧
      EndSpectralRealization A L₀ L₁ (fun _ x ↦ x) g gap) ∧
  ordinaryCountWindow G φ edge hRef upper hUpper hR a_cyl hprofile s δ ∧
  (∀ (g : HamiltonianChord A L₀.support L₁.support) (out : Bool),
    ∃ (p : L₀.carrier) (q : L₁.carrier)
      (_ : L₀.embedding p = g.val chordStart)
      (_ : L₁.embedding q = g.val chordStart)
      (W : ZeroHEndRateWitness (Module.finrank ℝ L₀.modelSpace) A L₀.embedding L₁.embedding
        out p q), δ < W.rate)

/-- One positive weight `δ` is admissible for every outgoing cylindrical comparison end (all
`s : Finset E`) and every proper incoming cylindrical comparison end (`edge ∉ s`). -/
def CylindricalEdgeEndsAdmissible (edge : E)
    {Jref : SmoothAlmostComplexStructure Iₛ Mₛ} (hRef : (σₛ).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ)
    (hUpper : ∀ i, (σₛ).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
    (W : NativeCylindricalTestWindow hR) (a_cyl : D → Vec3)
    (δ : ℝ) : Prop :=
  0 < δ ∧
  (∀ s : Finset E, CylindricalEdgePairAdmissible G φ edge hRef upper hUpper hR a_cyl
    (contDiff_cylindricalTestProfile W.H (W.C + 1)) s δ) ∧
  (∀ s : Finset E, edge ∉ s → CylindricalEdgePairAdmissible G φ edge hRef upper hUpper hR a_cyl
    (contDiff_cylindricalTestProfile W.H (-W.C - 2)) s δ)

/-! ## 4. Unified common weight across ALL required endpoint families of `K_b` -/

/-- All required endpoint families of `K_b` (ordinary stages `s ≠ ∅`, protected base stage `∅`,
ordinary final-time frames, retained cylindrical physical/final compact ends, and noncompact
outgoing/incoming edge-first cylindrical ends) are simultaneously admissible at the SAME single
positive weight `δ > 0`, and for every `b : HilbertParameters` the exact collars of every
continuation family from `ContinuationData` match those same fixed endpoint data. -/
def ContinuationCommonWeightAt
    (a : D → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters)
    (edge : E) {Jref : SmoothAlmostComplexStructure Iₛ Mₛ} (hRef : (σₛ).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ)
    (hUpper : ∀ i, (σₛ).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)
    (a_cyl : D → Vec3) (δ : ℝ) : Prop :=
  0 < δ ∧
  BaseStageNativeAdmissible G φ a F aL δ ∧
  (∀ P : OrdinaryStageFamily G φ a F aL, OrdinaryStageAllStagesAdmissible G φ P δ) ∧
  CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR a_cyl δ ∧
  CylindricalEdgeEndsAdmissible G φ edge hRef upper hUpper hR W a_cyl δ

/-- Exact parameter invariance on every continuation family `K_b`: at every `b : HilbertParameters`,
the negative (`Iic 0`) and positive (`Ici 1`) end data of `K.family.data b` are literally the
retained endpoint data, so the single common weight `δ` covers all `b` simultaneously. -/
def ContinuationFamilyEndpointsFixed
    {a : D → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters}
    (edge : E) {Jref : SmoothAlmostComplexStructure Iₛ Mₛ} (hRef : (σₛ).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ)
    (hUpper : ∀ i, (σₛ).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)
    (a_cyl : D → Vec3) (δ : ℝ) : Prop :=
  ContinuationCommonWeightAt G φ a F aL edge hRef upper hUpper hR W a_cyl δ ∧
  (∀ (P₁ P₂ : OrdinaryStageFamily G φ a F aL) (s₁ s₂ : Finset E)
      (K : CompactContinuationFamily (P₁.data s₁) (P₂.data s₂)) (b : HilbertParameters),
    (K.family.data b).ExactOnStripData (P₁.data s₁) (Iic 0) ∧
    (K.family.data b).ExactOnStripData (P₂.data s₂) (Ici 1)) ∧
  (∀ (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) (i : Finset E × Bool)
      (K₁ : CompactContinuationFamily (P.data s) (originalHeightData hRef upper hUpper a_cyl i))
      (K₂ : CompactContinuationFamily (originalHeightData hRef upper hUpper a_cyl i) (P.data s))
      (K₃ : CompactContinuationFamily (chordFinalFrameData (P.data s) hσₛ)
        (originalFinalData hRef upper hUpper a_cyl i))
      (K₄ : CompactContinuationFamily (originalFinalData hRef upper hUpper a_cyl i)
        (chordFinalFrameData (P.data s) hσₛ))
      (b : HilbertParameters),
    (K₁.family.data b).ExactOnStripData (P.data s) (Iic 0) ∧
    (K₁.family.data b).ExactOnStripData (originalHeightData hRef upper hUpper a_cyl i) (Ici 1) ∧
    (K₂.family.data b).ExactOnStripData (originalHeightData hRef upper hUpper a_cyl i) (Iic 0) ∧
    (K₂.family.data b).ExactOnStripData (P.data s) (Ici 1) ∧
    (K₃.family.data b).ExactOnStripData (chordFinalFrameData (P.data s) hσₛ) (Iic 0) ∧
    (K₃.family.data b).ExactOnStripData (originalFinalData hRef upper hUpper a_cyl i) (Ici 1) ∧
    (K₄.family.data b).ExactOnStripData (originalFinalData hRef upper hUpper a_cyl i) (Iic 0) ∧
    (K₄.family.data b).ExactOnStripData (chordFinalFrameData (P.data s) hσₛ) (Ici 1)) ∧
  (∀ (s : Finset E) (forward : Bool)
      (K : CylindricalContinuationFamily G φ edge hRef upper hUpper hR W s a_cyl forward)
      (b : HilbertParameters),
    (K.family.data b).ExactOnStripData
      (actualSharedData edge hRef upper hUpper s a_cyl (R * GraphTrace.horizontalTraceRotation.im))
      (Iic 0) ∧
    (K.family.data b).ExactOnStripData
      (actualSharedData edge hRef upper hUpper s a_cyl (R * GraphTrace.horizontalTraceRotation.im))
      (Ici 1))

/-- **Uniform cap before local selection**: for generic ordinary axes `a`, local height
`ε ∈ (0, π)`, and retained cylindrical endpoint data (`hEnd, hFinite`), there exists ONE positive
cap `β > 0` such that EVERY `δ ∈ (0, β)` works simultaneously across all endpoint families for
every local packet `(F, aL)` and every ordinary-stage member `P` (without reselecting any datum). -/
def ContinuationCommonWeightCap : Prop :=
  ∀ (a : D → Vec3), GenericHeightAxes G φ a →
  ∀ {ε : ℝ}, 0 < ε → ε < Real.pi →
  ∀ (edge : E) {Jref : SmoothAlmostComplexStructure Iₛ Mₛ} (hRef : (σₛ).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ)
    (hUpper : ∀ i, (σₛ).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)
    (a_cyl : D → Vec3),
    (∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (originalHeightData hRef upper hUpper a_cyl i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)) →
    (∀ i : Finset E × Bool,
      Finite (HamiltonianChord (originalHeightData hRef upper hUpper a_cyl i)
        G.vertexConstraint
        (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)))) →
    ∃ β > (0 : ℝ), ∀ (δ : ℝ), 0 < δ → δ < β →
      ∀ (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters),
        ContinuationFamilyEndpointsFixed G φ (a := a) (F := F) (aL := aL)
          edge hRef upper hUpper hR W a_cyl δ

/-- **Order of choices**: applying any local trine selector (such as `varying-vertex-data`) at the
cap `β` yields ONE retained positive weight `δ < β` carrying the entire local acceptance `R`
(including per-factor `PairRegularityAcceptance` and the sharper block-diagonal base-stage end gap)
AND `ContinuationFamilyEndpointsFixed` for every ordinary member `P` and every `b`. -/
def ContinuationCommonWeightOrder : Prop :=
  ∀ (a : D → Vec3), GenericHeightAxes G φ a →
  ∀ {ε : ℝ}, 0 < ε → ε < Real.pi →
  ∀ (edge : E) {Jref : SmoothAlmostComplexStructure Iₛ Mₛ} (hRef : (σₛ).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ)
    (hUpper : ∀ i, (σₛ).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)
    (a_cyl : D → Vec3),
    (∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (originalHeightData hRef upper hUpper a_cyl i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)) →
    (∀ i : Finset E × Bool,
      Finite (HamiltonianChord (originalHeightData hRef upper hUpper a_cyl i)
        G.vertexConstraint
        (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)))) →
    ∀ (R_loc : ℝ → ℝ → TrineAmbient.TrineKleinHilbertHeightFamily ε → HilbertParameters → Prop),
      (∀ β : ℝ, 0 < β → ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
        ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters),
          R_loc rate δ F aL) →
      ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters),
          R_loc rate δ F aL ∧
          ContinuationFamilyEndpointsFixed G φ (a := a) (F := F) (aL := aL)
            edge hRef upper hUpper hR W a_cyl δ

/-- **Action `continuation-analysis--common-weight`**: combines the uniform cap before local
selection and the full joint selection order theorem. -/
def ContinuationCommonWeightAction : Prop :=
  ContinuationCommonWeightCap G φ ∧ ContinuationCommonWeightOrder G φ

end JainFirst.Unconditional.ContinuationWeight
