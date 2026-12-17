module

public import JainFirst.Unconditional.ContinuationWeight.Interfaces
public import JainFirst.Unconditional.SelectedWeight.Main
public import JainFirst.Unconditional.OrdinaryStage.RoundBoundary
public import JainFirst.Pairwise.OrdinaryStageBaseReferenceSpectral
public import JainFirst.Pairwise.OrdinaryStageBaseEndApplication
public import JainFirst.Pairwise.TrineHeightFlowStructure
import JainFirst.Floer.V4.PairExistence.HeightHamiltonians
import all JainFirst.Pairwise.HamiltonianImageStripData
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Pairwise.MixedStageCompatibleCoreEnds
import all JainFirst.Pairwise.OrdinaryStageBaseEndDifferential
import all JainFirst.NativeInterface.V2.Application

/-!
# Common continuation weight across all ordinary stages (including the base stage `∅`)

Constructs ONE positive cap `β_ord > 0` before local selection (depending only on the generic
height axes `a` and local height `ε ∈ (0, π)`) such that for EVERY `δ ∈ (0, β_ord)`, EVERY local
packet `(F, aL)` and EVERY member `P : OrdinaryStageFamily G φ a F aL`:

* `BaseStageNativeAdmissible G φ a F aL δ` holds (realized product end spectral gaps above `δ`
  at the protected base stage `s = ∅`, together with literal `baseStage_nondegeneratePair` and
  block-diagonal summed-norm coercivity whenever local `PairRegularityAcceptance` holds);
* `OrdinaryStageAllStagesAdmissible G φ P δ` holds (both proper stages `s ≠ ∅` via
  `SelectedWeight` and the protected base stage `s = ∅`, together with exact final-time frame
  `EndSpectralRealization` and member-independent `ZeroHEndRateWitness` above `δ`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationWeight

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
  JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeTrineWeights
  JainFirst.Pairwise.OrdinaryStageBase JainFirst.Pairwise.TrineAmbient
  JainFirst.Pairwise.TrineReindex JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.PSS JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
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
local notation "J₀" => potentialProductStructure D
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "Width" => Icc (0 : ℝ) 1

/-! ## Round final-time frame structure at chord endpoints -/

omit [Fintype V] [DecidableEq E] in
/-- At every chord endpoint of a height-stage datum with round chord neighborhoods, the
final-time frame complex structure is literally the fixed round structure `J₀` at every `t ∈ [0,1]`. -/
theorem heightStage_finalFrameStructure_eq_round (a : D → Vec3) {A : StripData σₛ}
    (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian) {s : Finset E}
    (hRound : MixedStageCompatibleCoreRoundEnds G A s)
    (g : mixedStageChord G A s) (t : ℝ) (ht : t ∈ Width) :
    (chordFinalFrameData A hσₛ).complexStructure.tangentEndomorphism (t, g.val chordFinish) =
      (J₀).toEndomorphism (g.val chordFinish) := by
  let x₁ := g.val chordFinish
  let e := chordFinalFrameTransport A (hσₛ).isNondegenerate x₁ t
  have hfield := mixedStageCompatibleCore_chordVectorField a hH
  let r := TiltedTorus.productRotation (fun d ↦ sphereHeightRotation (a d) (t - 1))
  have hr : chordFlow A 1 t = r := chordFlow_eq_productRotation_of_height A a hfield 1 t
  have h1t : chordFlow A 1 t x₁ = g.val (chordParameter t) := by
    have htime : (chordParameter t).val = t := congrArg Subtype.val
      (show chordParameter t = ⟨t, ht⟩ from projIcc_of_mem zero_le_one ht)
    dsimp only [x₁]
    rw [← chord_eq_flow A (hσₛ).isNondegenerate g chordFinish,
      chordFlow_trans A (hσₛ).isNondegenerate,
      ← chord_eq_flow A (hσₛ).isNondegenerate g (chordParameter t), htime]
  obtain ⟨U, -, hGraph, hJU⟩ := hRound g
  have hJ : A.complexStructure.tangentEndomorphism (t, chordFlow A 1 t x₁) =
      (J₀).toEndomorphism (chordFlow A 1 t x₁) := by
    rw [h1t]
    exact hJU (t, g.val (chordParameter t)) (hGraph t ht)
  apply ContinuousLinearMap.ext
  intro w
  have hE (v : TangentSpace Iₛ x₁) : e v = mfderiv Iₛ Iₛ r x₁ v :=
    (chordFinalFrameTransport_apply A (hσₛ).isNondegenerate x₁ t v).trans (by rw [hr])
  have hcomm := (SmoothAlmostComplexStructure.eq_pullback_iff r J₀).1
    (TiltedTorus.pullback_productRotation_J₀ (fun d ↦ sphereHeightRotation (a d) (t - 1))).symm x₁ w
  change e.symm (A.complexStructure.tangentEndomorphism (t, chordFlow A 1 t x₁) (e w)) =
    (J₀).toEndomorphism x₁ w
  rw [← e.symm_apply_apply ((J₀).toEndomorphism x₁ w)]
  apply congrArg e.symm
  rw [hJ, hE, hE, hr]
  exact hcomm.symm

/-- Local first-sphere height rotation axes on `Fin 3` matching `firstSphereHeightHamiltonian ε`. -/
def baseStageHeightAxes (ε : ℝ) (i : Fin 3) : Vec3 :=
  WithLp.toLp 2 ![-(if i = 0 then ε else 0), 0, 0]

private theorem piData_height_field' (D' : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t x, D'.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x) :
    chordVectorField (TrineReindex.piData D') =
      fun _ ↦ (sphereProductForm (Fin 3)).hamiltonianVectorField
        (sphereProductHeight (baseStageHeightAxes ε)) := by
  have hpi (x : Fin 3 → UnitSphere) :
      firstSphereHeightHamiltonian ε (TrineReindex.toTuple x) =
        sphereProductHeight (baseStageHeightAxes ε) x := by
    simp [firstSphereHeightHamiltonian, TrineReindex.toTuple, sphereCoordinate,
      sphereProductHeight, baseStageHeightAxes, sphereHeightComponent,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, mul_comm]
  funext t x
  simp only [chordVectorField, TrineReindex.piData_hamiltonian, hH, hpi]

/-- For the vertex product of a local trine height datum (`F.data aL`), the two-time Hamiltonian
flow is literally a product of round sphere rotations on all darts. -/
theorem baseStage_chordFlow_eq_productRotation {ε : ℝ}
    (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters) (s t : ℝ) :
    let A := vertexProductStripData G φ (fun _ ↦ F.data aL)
    let e := PSS.vertexDartEquiv G φ
    chordFlow A s t = TiltedTorus.productRotation
      (fun d ↦ sphereHeightRotation (baseStageHeightAxes ε (e.symm d).2) (t - s)) := by
  intro A e
  funext y d
  obtain ⟨⟨v, i⟩, rfl⟩ := e.surjective d
  have hbl := vertexProduct_chordFlow_block G φ (fun _ ↦ F.data aL) s t y v
  have hrot := chordFlow_eq_productRotation_of_height (piData (F.data aL)) (baseStageHeightAxes ε)
    (piData_height_field' (F.data aL) ε (F.height aL)) s t
  have hdi : (chordFlow A s t y) (e ⟨v, i⟩) =
      (chordFlow (piData (F.data aL)) s t (blockRestrict e v y)) i := congrFun hbl i
  rw [hdi, hrot]
  change TiltedTorus.sphereRotation (sphereHeightRotation (baseStageHeightAxes ε i) (t - s)) (y (e ⟨v, i⟩)) =
    TiltedTorus.sphereRotation (sphereHeightRotation (baseStageHeightAxes ε (e.symm (e ⟨v, i⟩)).2) (t - s))
      (y (e ⟨v, i⟩))
  rw [e.symm_apply_apply]

/-- At every base-stage chord endpoint of any member `P`, the final-time frame complex structure
is literally the fixed round structure `J₀` at every `t ∈ [0, 1]`. -/
theorem baseStage_finalFrameStructure_eq_round {a : D → Vec3} {ε : ℝ}
    {F : TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL)
    (g : mixedStageChord G (P.data ∅) ∅) (t : ℝ) (ht : t ∈ Width) :
    (chordFinalFrameData (P.data ∅) hσₛ).complexStructure.tangentEndomorphism (t, g.val chordFinish) =
      (J₀).toEndomorphism (g.val chordFinish) := by
  have hε := P.local_pos
  have hπ := P.local_lt_pi
  have hbase : P.data ∅ = vertexProductStripData G φ (fun _ ↦ F.data aL) := P.base
  let A := P.data ∅
  let x₁ := g.val chordFinish
  let e := chordFinalFrameTransport A (hσₛ).isNondegenerate x₁ t
  let r := TiltedTorus.productRotation
    (fun d ↦ sphereHeightRotation (baseStageHeightAxes ε ((PSS.vertexDartEquiv G φ).symm d).2) (t - 1))
  have hr : chordFlow A 1 t = r := by
    change chordFlow (P.data ∅) 1 t = r
    rw [hbase]
    exact baseStage_chordFlow_eq_productRotation G φ F aL 1 t
  have h1t : chordFlow A 1 t x₁ = g.val (chordParameter t) := by
    have htime : (chordParameter t).val = t := congrArg Subtype.val
      (show chordParameter t = ⟨t, ht⟩ from projIcc_of_mem zero_le_one ht)
    dsimp only [x₁]
    rw [← chord_eq_flow A (hσₛ).isNondegenerate g chordFinish,
      chordFlow_trans A (hσₛ).isNondegenerate,
      ← chord_eq_flow A (hσₛ).isNondegenerate g (chordParameter t), htime]
  have hJ : A.complexStructure.tangentEndomorphism (t, chordFlow A 1 t x₁) =
      (J₀).toEndomorphism (chordFlow A 1 t x₁) := by
    rw [h1t]
    let g_base : mixedStageChord G (vertexProductStripData G φ (fun _ ↦ F.data aL)) ∅ :=
      ⟨g.val, g.property.1, g.property.2.1, g.property.2.2.1, fun r hr ↦ by
        have h := g.property.2.2.2 r hr
        have hH := congrArg StripData.hamiltonian hbase
        change mfderiv 𝓘(ℝ) Iₛ (g.val ∘ chordParameter) r 1 =
          (σₛ).hamiltonianVectorField (fun y ↦ (vertexProductStripData G φ (fun _ ↦ F.data aL)).hamiltonian (r, y))
            (g.val (chordParameter r))
        rw [← hH]
        exact h⟩
    have h1 := baseStage_selected_chord_structure_eq G φ F aL hε hπ g_base t ht
    have h1' : A.complexStructure.tangentEndomorphism (t, g.val (chordParameter t)) =
        (baseStageReferenceData G φ ε).complexStructure.tangentEndomorphism
          (t, g.val (chordParameter t)) := by
      change (P.data ∅).complexStructure.tangentEndomorphism (t, g.val (chordParameter t)) = _
      simpa only [hbase] using h1
    have h2 : (baseStageReferenceData G φ ε).complexStructure.tangentEndomorphism
        (t, g.val (chordParameter t)) = (J₀).toEndomorphism (g.val (chordParameter t)) :=
      vertexProductStripData_structure_eq_potentialProduct G φ (fun _ ↦ heightData ε) t
        (fun _ p ↦ ContinuousLinearMap.ext fun v ↦ heightData_structure ε t p v) _
    exact h1'.trans h2
  apply ContinuousLinearMap.ext
  intro w
  have hE (v : TangentSpace Iₛ x₁) : e v = mfderiv Iₛ Iₛ r x₁ v :=
    (chordFinalFrameTransport_apply A (hσₛ).isNondegenerate x₁ t v).trans (by rw [hr])
  have hcomm := (SmoothAlmostComplexStructure.eq_pullback_iff r J₀).1
    (TiltedTorus.pullback_productRotation_J₀
      (fun d ↦ sphereHeightRotation (baseStageHeightAxes ε ((PSS.vertexDartEquiv G φ).symm d).2) (t - 1))).symm x₁ w
  change e.symm (A.complexStructure.tangentEndomorphism (t, chordFlow A 1 t x₁) (e w)) =
    (J₀).toEndomorphism x₁ w
  rw [← e.symm_apply_apply ((J₀).toEndomorphism x₁ w)]
  apply congrArg e.symm
  rw [hJ, hE, hE, hr]
  exact hcomm.symm

/-! ## Member-independent final-frame rate caps (proper stages and base stage) -/

/-- Member-independent rate cap `ρ_h > 0` for all height-stage final-time frames, chosen solely
from the generic axes `a` (before `(F, aL)` and `P`). -/
theorem exists_ordinary_height_finalFrame_rateCap {a : D → Vec3}
    (ha : GenericHeightAxes G φ a) :
    ∃ ρ > (0 : ℝ), ∀ {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
      (P : OrdinaryStageFamily G φ a F aL) (s : Finset E), HeightStage G s →
      ∀ (g : mixedStageChord G (P.data s) s) (out : Bool),
        let A := P.data s
        let A' := chordFinalFrameData A hσₛ
        let L₀' := chordFinalLowerBrane A B₀
        let L₁ := nativeStageBrane s
        ∃ (p : L₀'.carrier) (q : L₁.carrier)
          (_ : L₀'.embedding p = g.val chordFinish)
          (_ : L₁.embedding q = g.val chordFinish)
          (W : ZeroHEndRateWitness (Module.finrank ℝ L₀'.modelSpace) A' L₀'.embedding L₁.embedding
            out p q), ρ < W.rate := by
  classical
  let A_ref := mixedStageRoundData a
  let L₀_ref := chordFinalLowerBrane A_ref B₀
  have hnd_ref (s : Finset E) :
      NondegeneratePair (I₀ := L₀_ref.model) (I₁ := (nativeStageBrane s).model)
        (chordFinalFrameData A_ref hσₛ) (hσₛ).isNondegenerate
        L₀_ref.embedding (nativeStageBrane s).embedding (fun _ x ↦ x) :=
    nondegeneratePair_chordFinalFrame A_ref hσₛ B₀ (nativeStageBrane s)
      (genericHeightAxes_nondegenerate G φ ha s)
  have hpoint (s : Finset E) (g₀ : mixedStageChord G A_ref s) :
      ∃ (p : L₀_ref.carrier) (q : (nativeStageBrane s).carrier),
        L₀_ref.embedding p = g₀.val chordFinish ∧
        (nativeStageBrane s).embedding q = g₀.val chordFinish := by
    obtain ⟨p, hp⟩ : g₀.val chordStart ∈ (B₀).support :=
      (graphBranes_support G φ JainFirst.Floer.V2.Label.vertex).symm ▸ g₀.property.1
    obtain ⟨q, hq⟩ : g₀.val chordFinish ∈ (nativeStageBrane s).support :=
      (nativeStageBrane_support s).symm ▸ g₀.property.2.1
    refine ⟨p, q, ?_, hq⟩
    change chordFlow A_ref 0 1 ((B₀).embedding p) = g₀.val chordFinish
    rw [hp]
    exact chord_eq_flow A_ref (hσₛ).isNondegenerate g₀ chordFinish
  choose p q hp hq using hpoint
  have htrans (s : Finset E) (g₀ : mixedStageChord G A_ref s) :
      IsCompl (LinearMap.range (mfderiv L₀_ref.model Iₛ L₀_ref.embedding (p s g₀)).toLinearMap)
        (LinearMap.range (mfderiv (nativeStageBrane s).model Iₛ
          (nativeStageBrane s).embedding (q s g₀)).toLinearMap) := by
    have hmatch : (fun _ : ℝ ↦ fun y : Mₛ ↦ y) 1 (L₀_ref.embedding (p s g₀)) =
        (nativeStageBrane s).embedding (q s g₀) := (hp s g₀).trans (hq s g₀).symm
    have hc := (hnd_ref s).2.2.2 (p s g₀) (q s g₀) hmatch
    change IsCompl ((LinearMap.range (mfderiv L₀_ref.model Iₛ L₀_ref.embedding (p s g₀)).toLinearMap).map
        (mfderiv Iₛ Iₛ id (L₀_ref.embedding (p s g₀))).toLinearMap)
      ((LinearMap.range (mfderiv (nativeStageBrane s).model Iₛ
        (nativeStageBrane s).embedding (q s g₀)).toLinearMap).map LinearMap.id) at hc
    rw [mfderiv_id] at hc
    change IsCompl ((LinearMap.range _).map LinearMap.id) ((LinearMap.range _).map LinearMap.id) at hc
    simpa only [Submodule.map_id] using hc
  have : L₀_ref.model.Boundaryless := inferInstanceAs (IV).Boundaryless
  have : IsManifold L₀_ref.model ∞ L₀_ref.carrier :=
    inferInstanceAs (IsManifold IV ∞ (V → TrineLevel))
  have (s : Finset E) : (nativeStageBrane s).model.Boundaryless :=
    inferInstanceAs (nativeStageModel s).Boundaryless
  have (s : Finset E) : IsManifold (nativeStageBrane s).model ∞ (nativeStageBrane s).carrier :=
    inferInstanceAs (IsManifold (nativeStageModel s) ∞ (NativeStageCarrier s))
  have hw_ref (s : Finset E) (g₀ : mixedStageChord G A_ref s) (out : Bool) :=
    exists_roundChord_memberUniform_rateWitness (I₀ := L₀_ref.model) (I₁ := (nativeStageBrane s).model)
      hσₛ (Native.Slice.Block.productStructure_compatible D)
      (hnd_ref s).1 (hnd_ref s).2.1 out ((hp s g₀).trans (hq s g₀).symm) (htrans s g₀)
  choose rate₀ hrate₀ hWit using hw_ref
  let Idx := Σ s : Finset E, mixedStageChord G A_ref s × Bool
  let : ∀ s : Finset E, Finite (mixedStageChord G A_ref s) :=
    fun s ↦ genericHeightAxes_finite G φ ha s
  let : ∀ s : Finset E, Fintype (mixedStageChord G A_ref s) := fun _ ↦ Fintype.ofFinite _
  let : Fintype Idx := inferInstance
  let ρ : ℝ := if hne : (Finset.univ : Finset Idx).Nonempty then
      (Finset.univ.inf' hne (fun z : Idx ↦ rate₀ z.1 z.2.1 z.2.2)) / 2
    else 1
  have hρ : 0 < ρ := by
    dsimp only [ρ]
    split_ifs with hne
    · exact half_pos ((Finset.lt_inf'_iff hne).2 fun z _ ↦ hrate₀ z.1 z.2.1 z.2.2)
    · norm_num
  refine ⟨ρ, hρ, fun P s hs g out ↦ ?_⟩
  have hH := P.height s hs
  have hflow_eq : chordFlow (P.data s) = chordFlow A_ref :=
    mixedStageCompatibleCore_chordFlow_eq a hH
  have hL₀_eq : chordFinalLowerBrane (P.data s) B₀ = L₀_ref := by
    simp only [chordFinalLowerBrane, L₀_ref, hflow_eq]
  let g₀ : mixedStageChord G A_ref s :=
    ⟨g.val, g.property.1, g.property.2.1, g.property.2.2.1, fun t ht ↦ by
      have h := g.property.2.2.2 t ht
      change mfderiv 𝓘(ℝ) Iₛ _ t 1 = (σₛ).hamiltonianVectorField
        (fun y ↦ A_ref.hamiltonian (t, y)) _
      rw [← hH]
      exact h⟩
  have hJ_round (t : ℝ) (ht : t ∈ Width) :
      (chordFinalFrameData (P.data s) hσₛ).complexStructure.tangentEndomorphism
        (t, L₀_ref.embedding (p s g₀)) = (J₀).toEndomorphism (L₀_ref.embedding (p s g₀)) := by
    rw [hp s g₀]
    exact heightStage_finalFrameStructure_eq_round G a hH (P.ends_round s hs s) g t ht
  obtain ⟨W, hWrate⟩ := hWit s g₀ out (chordFinalFrameData (P.data s) hσₛ) hJ_round
  have hρ_lt : ρ < rate₀ s g₀ out := by
    dsimp only [ρ]
    split_ifs with hne
    · have hm : 0 < Finset.univ.inf' hne (fun z : Idx ↦ rate₀ z.1 z.2.1 z.2.2) :=
        (Finset.lt_inf'_iff hne).2 fun z _ ↦ hrate₀ z.1 z.2.1 z.2.2
      exact (half_lt_self hm).trans_le
        (Finset.inf'_le (fun z : Idx ↦ rate₀ z.1 z.2.1 z.2.2) (Finset.mem_univ ⟨s, g₀, out⟩))
    · exact (hne ⟨⟨s, g₀, out⟩, Finset.mem_univ _⟩).elim
  dsimp only
  rw [hL₀_eq]
  exact ⟨p s g₀, q s g₀, hp s g₀, hq s g₀, W, hWrate.symm ▸ hρ_lt⟩

/-- Member-independent rate cap `ρ_b > 0` for the protected base stage `s = ∅` final-time frame,
chosen solely from `ε ∈ (0, π)` (before `(F, aL)` and `P`). -/
theorem exists_ordinary_base_finalFrame_rateCap {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ ρ > (0 : ℝ), ∀ {a : D → Vec3} {F : TrineKleinHilbertHeightFamily ε}
      {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL)
      (g : mixedStageChord G (P.data ∅) ∅) (out : Bool),
        let A := P.data ∅
        let A' := chordFinalFrameData A hσₛ
        let L₀' := chordFinalLowerBrane A B₀
        let L₁ := nativeStageBrane ∅
        ∃ (p : L₀'.carrier) (q : L₁.carrier)
          (_ : L₀'.embedding p = g.val chordFinish)
          (_ : L₁.embedding q = g.val chordFinish)
          (W : ZeroHEndRateWitness (Module.finrank ℝ L₀'.modelSpace) A' L₀'.embedding L₁.embedding
            out p q), ρ < W.rate := by
  classical
  let A_ref := baseStageReferenceData G φ ε
  let L₀_ref := chordFinalLowerBrane A_ref B₀
  let L₁ := nativeStageBrane (∅ : Finset E)
  have hnd_base_ref : NondegeneratePair (I₀ := (B₀).model) (I₁ := L₁.model)
      A_ref (hσₛ).isNondegenerate (B₀).embedding L₁.embedding (chordFlow A_ref 0) :=
    vertexProduct_baseStage_nondegeneratePair G φ (heightData ε) ε
      (heightData_hamiltonian ε) hε hπ
  have hnd_ref : NondegeneratePair (I₀ := L₀_ref.model) (I₁ := L₁.model)
      (chordFinalFrameData A_ref hσₛ) (hσₛ).isNondegenerate
      L₀_ref.embedding L₁.embedding (fun _ x ↦ x) :=
    nondegeneratePair_chordFinalFrame A_ref hσₛ B₀ L₁ hnd_base_ref
  have hpoint (g₀ : mixedStageChord G A_ref ∅) :
      ∃ (p : L₀_ref.carrier) (q : L₁.carrier),
        L₀_ref.embedding p = g₀.val chordFinish ∧ L₁.embedding q = g₀.val chordFinish := by
    obtain ⟨p, hp⟩ : g₀.val chordStart ∈ (B₀).support :=
      (graphBranes_support G φ JainFirst.Floer.V2.Label.vertex).symm ▸ g₀.property.1
    obtain ⟨q, hq⟩ : g₀.val chordFinish ∈ L₁.support :=
      (nativeStageBrane_support (∅ : Finset E)).symm ▸ g₀.property.2.1
    refine ⟨p, q, ?_, hq⟩
    change chordFlow A_ref 0 1 ((B₀).embedding p) = g₀.val chordFinish
    rw [hp]
    exact chord_eq_flow A_ref (hσₛ).isNondegenerate g₀ chordFinish
  choose p q hp hq using hpoint
  have htrans (g₀ : mixedStageChord G A_ref ∅) :
      IsCompl (LinearMap.range (mfderiv L₀_ref.model Iₛ L₀_ref.embedding (p g₀)).toLinearMap)
        (LinearMap.range (mfderiv L₁.model Iₛ L₁.embedding (q g₀)).toLinearMap) := by
    have hmatch : (fun _ : ℝ ↦ fun y : Mₛ ↦ y) 1 (L₀_ref.embedding (p g₀)) =
        L₁.embedding (q g₀) := (hp g₀).trans (hq g₀).symm
    have hc := hnd_ref.2.2.2 (p g₀) (q g₀) hmatch
    change IsCompl ((LinearMap.range (mfderiv L₀_ref.model Iₛ L₀_ref.embedding (p g₀)).toLinearMap).map
        (mfderiv Iₛ Iₛ id (L₀_ref.embedding (p g₀))).toLinearMap)
      ((LinearMap.range (mfderiv L₁.model Iₛ L₁.embedding (q g₀)).toLinearMap).map LinearMap.id) at hc
    rw [mfderiv_id] at hc
    change IsCompl ((LinearMap.range _).map LinearMap.id) ((LinearMap.range _).map LinearMap.id) at hc
    simpa only [Submodule.map_id] using hc
  have : L₀_ref.model.Boundaryless := inferInstanceAs (IV).Boundaryless
  have : IsManifold L₀_ref.model ∞ L₀_ref.carrier :=
    inferInstanceAs (IsManifold IV ∞ (V → TrineLevel))
  have : L₁.model.Boundaryless := inferInstanceAs (nativeStageModel (∅ : Finset E)).Boundaryless
  have : IsManifold L₁.model ∞ L₁.carrier :=
    inferInstanceAs (IsManifold (nativeStageModel (∅ : Finset E)) ∞ (NativeStageCarrier (∅ : Finset E)))
  have hw_ref (g₀ : mixedStageChord G A_ref ∅) (out : Bool) :=
    exists_roundChord_memberUniform_rateWitness (I₀ := L₀_ref.model) (I₁ := L₁.model)
      hσₛ (Native.Slice.Block.productStructure_compatible D)
      hnd_ref.1 hnd_ref.2.1 out ((hp g₀).trans (hq g₀).symm) (htrans g₀)
  choose rate₀ hrate₀ hWit using hw_ref
  let : Finite (mixedStageChord G A_ref ∅) := finite_baseStageReferenceChords G φ hε hπ
  let : Fintype (mixedStageChord G A_ref ∅) := Fintype.ofFinite _
  let Idx := mixedStageChord G A_ref ∅ × Bool
  let ρ : ℝ := if hne : (Finset.univ : Finset Idx).Nonempty then
      (Finset.univ.inf' hne (fun z : Idx ↦ rate₀ z.1 z.2)) / 2
    else 1
  have hρ : 0 < ρ := by
    dsimp only [ρ]
    split_ifs with hne
    · exact half_pos ((Finset.lt_inf'_iff hne).2 fun z _ ↦ hrate₀ z.1 z.2)
    · norm_num
  refine ⟨ρ, hρ, fun {a F aL} P g out ↦ ?_⟩
  have hHam : (P.data ∅).hamiltonian = A_ref.hamiltonian := by
    rw [P.base]
    exact baseStage_selected_hamiltonian_eq G φ F aL
  have hflow_eq : chordFlow (P.data ∅) = chordFlow A_ref := by
    funext r t x
    unfold chordFlow chordVectorField
    rw [hHam]
  have hL₀_eq : chordFinalLowerBrane (P.data ∅) B₀ = L₀_ref := by
    simp only [chordFinalLowerBrane, L₀_ref, hflow_eq]
  let g₀ : mixedStageChord G A_ref ∅ :=
    ⟨g.val, g.property.1, g.property.2.1, g.property.2.2.1, fun t ht ↦ by
      have h := g.property.2.2.2 t ht
      change mfderiv 𝓘(ℝ) Iₛ _ t 1 = (σₛ).hamiltonianVectorField
        (fun y ↦ A_ref.hamiltonian (t, y)) _
      rw [← hHam]
      exact h⟩
  have hJ_round (t : ℝ) (ht : t ∈ Width) :
      (chordFinalFrameData (P.data ∅) hσₛ).complexStructure.tangentEndomorphism
        (t, L₀_ref.embedding (p g₀)) = (J₀).toEndomorphism (L₀_ref.embedding (p g₀)) := by
    rw [hp g₀]
    exact baseStage_finalFrameStructure_eq_round G φ P g t ht
  obtain ⟨W, hWrate⟩ := hWit g₀ out (chordFinalFrameData (P.data ∅) hσₛ) hJ_round
  have hρ_lt : ρ < rate₀ g₀ out := by
    dsimp only [ρ]
    split_ifs with hne
    · have hm : 0 < Finset.univ.inf' hne (fun z : Idx ↦ rate₀ z.1 z.2) :=
        (Finset.lt_inf'_iff hne).2 fun z _ ↦ hrate₀ z.1 z.2
      exact (half_lt_self hm).trans_le
        (Finset.inf'_le (fun z : Idx ↦ rate₀ z.1 z.2) (Finset.mem_univ (g₀, out)))
    · exact (hne ⟨(g₀, out), Finset.mem_univ _⟩).elim
  dsimp only
  rw [hL₀_eq]
  exact ⟨p g₀, q g₀, hp g₀, hq g₀, W, hWrate.symm ▸ hρ_lt⟩

/-! ## Unified ordinary-stage cap (all stages `s`, including `∅`) -/

/-- One positive cap `β_ord > 0` chosen BEFORE `(F, aL)` and `P` serves ALL stages `s : Finset E`
(proper height stages `s ≠ ∅`, chordless full stage under `FinalDisjoint`, AND the protected base
stage `s = ∅`, together with their final-time frames and common decay-rate witnesses). -/
theorem exists_ordinaryAllStages_cap {a : D → Vec3} (ha : GenericHeightAxes G φ a)
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ β > (0 : ℝ), ∀ (δ : ℝ), 0 < δ → δ < β →
      ∀ (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters),
        BaseStageNativeAdmissible G φ a F aL δ ∧
        ∀ P : OrdinaryStageFamily G φ a F aL, OrdinaryStageAllStagesAdmissible G φ P δ := by
  obtain ⟨η_h, hcap_h⟩ := heightWeightCap_exists G φ ha
  obtain ⟨m_b, hm_b, hbase⟩ := exists_baseStage_spectralCap_before_localSelection G φ hε hπ
  obtain ⟨ρ_h, hρ_h, hrate_h⟩ := exists_ordinary_height_finalFrame_rateCap G φ ha
  obtain ⟨ρ_b, hρ_b, hrate_b⟩ := exists_ordinary_base_finalFrame_rateCap G φ hε hπ
  let β := min η_h (min m_b (min ρ_h ρ_b))
  have hβ : 0 < β := lt_min hcap_h.1 (lt_min hm_b (lt_min hρ_h hρ_b))
  refine ⟨β, hβ, fun δ hδ hδβ F aL ↦ ?_⟩
  have hδη : δ < η_h := hδβ.trans_le (min_le_left _ _)
  have hδmb : δ < m_b := hδβ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδρh : δ < ρ_h :=
    hδβ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδρb : δ < ρ_b :=
    hδβ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hBaseAdm : BaseStageNativeAdmissible G φ a F aL δ := by
    intro P
    rw [P.base]
    intro g
    obtain ⟨gap, hgap, hreal⟩ := hbase F aL g
    exact ⟨gap, ⟨hδ, hδmb.trans hgap⟩, hreal⟩
  have hLowEmb := graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex
  have hLowInj : Injective (B₀).embedding := hLowEmb.isEmbedding.injective
  have hLowMd : MDifferentiable (B₀).model Iₛ (B₀).embedding :=
    hLowEmb.isImmersion.contMDiff.mdifferentiable (by simp)
  refine ⟨hBaseAdm, fun P ↦ ?_⟩
  have hSW : StageWeight G φ P δ := stageWeight_of_cap G φ hcap_h hδ hδη P
  have hBaseNd := baseStage_nondegeneratePair G φ P
  refine ⟨hSW, hBaseNd, hBaseAdm P, ?_, ?_⟩
  · -- Final-time frame at the base stage `s = ∅`
    refine ⟨nondegeneratePair_chordFinalFrame (P.data ∅) hσₛ B₀ (nativeStageBrane ∅) hBaseNd,
      fun g ↦ ?_, fun g out ↦ ?_⟩
    · obtain ⟨gap, hgap, hreal⟩ := hBaseAdm P g
      exact ⟨gap, hgap, hreal, endSpectralRealization_chordFinalFrame (P.data ∅) hσₛ B₀
        (nativeStageBrane ∅) (graphBranes_support G φ JainFirst.Floer.V2.Label.vertex)
        (nativeStageBrane_support ∅) hLowInj hLowMd g hreal⟩
    · obtain ⟨p, q, hp, hq, W, hW⟩ := hrate_b P g out
      exact ⟨p, q, hp, hq, W, hδρb.trans hW⟩
  · -- Final-time frames at every height stage `s`
    intro s hs
    have hnd_s : NondegeneratePair (I₀ := (B₀).model) (I₁ := (nativeStageBrane s).model)
        (P.data s) (hσₛ).isNondegenerate (B₀).embedding (nativeStageBrane s).embedding
        (chordFlow (P.data s) 0) :=
      mixedStageCompatibleCore_nondegenerate G φ a (P.height s hs) s
        (genericHeightAxes_nondegenerate G φ P.axes_generic s)
    refine ⟨nondegeneratePair_chordFinalFrame (P.data s) hσₛ B₀ (nativeStageBrane s) hnd_s,
      fun g ↦ ?_, fun g out ↦ ?_⟩
    · obtain ⟨gap, hgap, hreal⟩ := ((hSW.2.1 s hs g g).1.1).1
      exact ⟨gap, hgap, hreal, endSpectralRealization_chordFinalFrame (P.data s) hσₛ B₀
        (nativeStageBrane s) (graphBranes_support G φ JainFirst.Floer.V2.Label.vertex)
        (nativeStageBrane_support s) hLowInj hLowMd g hreal⟩
    · obtain ⟨p, q, hp, hq, W, hW⟩ := hrate_h P s hs g out
      exact ⟨p, q, hp, hq, W, hδρh.trans hW⟩

local instance baseStageWeightExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Sharper product-block base-stage end coercivity (summed squared norms of accepted local frames,
avoiding the `√|V|` sup-norm loss) at the retained local weight `δ`. -/
theorem baseStage_summedBlockGap_at_weight {a : D → Vec3} {ε : ℝ}
    {F : TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL)
    (a₀ : V → TrineLevel) (b₀ : NativeStageCarrier (∅ : Finset E))
    (hmatch : chordFlow (P.data ∅) 0 1 (vertexBraneParam G φ a₀) = nativeStageParam ∅ b₀)
    {δ : ℝ} {γ : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) γ) :
    let x := vertexBraneParam G φ a₀
    let J := chordFlowPulledStructure (P.data ∅) (hσₛ).isNondegenerate x
    let Z := (EuclideanSpace ℝ (Fin 2)) ×
      ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)))
    let W := Dart E → EuclideanSpace ℝ (Fin 2)
    ∃ (R : V → Z ≃L[ℝ] Z) (gap : ℝ), δ < gap ∧
      (∀ w : W, (∀ v, R v (vertexEndRead G φ v w) = 0) → w = 0) ∧
      ∀ w : ℝ → W, ContDiffOn ℝ 1 w (Icc 0 1) →
        w 0 ∈ baseLowerFlowPlane G φ a₀ →
        w 1 ∈ baseUpperFlowPlane G φ (fun _ ↦ F.data aL) x b₀ →
        gap ^ 2 * (∑ v, ∫ t in Icc (0 : ℝ) 1, ‖R v (vertexEndRead G φ v (w t))‖ ^ 2) ≤
          ∑ v, ∫ t in Icc (0 : ℝ) 1,
            ‖R v (vertexEndRead G φ v (TauCeti.Floer.asymptoticOperator J (fun _ ↦ 0) w t))‖ ^ 2 :=
  exists_baseStage_summed_block_end_gap_of_pairAcceptance G φ P a₀ b₀ hmatch hAcc

end JainFirst.Unconditional.ContinuationWeight
