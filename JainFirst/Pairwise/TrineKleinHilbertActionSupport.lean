module

public import JainFirst.Pairwise.TrineKleinHilbertAmbientContinuity
public import JainFirst.Floer.V4.PairExistence.SpatialRelativeWindow
import all JainFirst.Pairwise.TrineKleinHilbertAmbientAction

/-!
# Exact support of the four physical Hilbert actions

Each companion action vanishes outside the invariant free region because
its own cutoff vanishes there. The common end window therefore applies to
the four actions separately, before they are summed. The smooth framed
representatives inherit the same window.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 Native.Slice.Block.F3

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I₃
local notation "Fibre" => TrineArcFibre
local notation "Point" => ℝ × ℝ
local notation "Time" => ℝ × TrineProduct
local notation "Ambient" => Fin 3 → Vec3
local notation "End" => Fibre →L[ℝ] Fibre
local notation "AmbientEnd" => Ambient →L[ℝ] Ambient
local notation "EndAt" x:max => TangentSpace I₃ x →L[ℝ] TangentSpace I₃ x
local notation "J₀" => triangleProductStructure
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate

/-- A zero ambient cutoff gives the zero native coefficient map. -/
theorem trineKleinHilbertAmbientRead_eq_zero
    (χ : ℝ × Ambient → ℝ) (q : Time)
    (hχ : χ (q.1, trineSpatialInclusion q.2) = 0) :
    trineKleinHilbertAmbientRead χ q = 0 := by
  apply ContinuousLinearMap.ext
  intro A
  change nativeCompatibleDirectionCLM trineProductForm J₀ q.2
    (spatialRestrictEndomorphismCLM (I := I₃) trineSpatialInclusion trineSpatialNormalize q.2
      (χ (q.1, trineSpatialInclusion q.2) • A)) = 0
  have hzero : (0 : ℝ) • A = 0 := _root_.zero_smul ℝ A
  rw [hχ, hzero, map_zero, map_zero]

/-- All four actual companions remain outside an invariant free region. -/
theorem trineKleinHilbertCompanion_not_mem
    {O : Set Time}
    (hρ : ∀ q : Time, (q.1, ambientAntipode q.2) ∈ O ↔ q ∈ O)
    (hP : ∀ q : Time, (q.1, swapLast q.2) ∈ O ↔ q ∈ O)
    (q : Time) (hq : q ∉ O) (i : Fin 4) : trineKleinHilbertCompanion q i ∉ O := by
  fin_cases i
  · exact hq
  · exact fun h ↦ hq ((hρ q).mp h)
  · exact fun h ↦ hq ((hP q).mp h)
  · exact fun h ↦ hq ((hρ q).mp ((hP (q.1, ambientAntipode q.2)).mp h))

/-- Every summand is zero when its actual companion cutoff is zero. -/
theorem trineKleinHilbertAmbientCoefficient_eq_zero
    (χ : ℝ × Ambient → ℝ) (q : Time)
    (hχ : ∀ i : Fin 4, χ (trineKleinHilbertAmbientCompanion q i) = 0) (i : Fin 4) :
    trineKleinHilbertAmbientCoefficient χ q i = 0 := by
  have hRead (j : Fin 4) : trineKleinHilbertAmbientRead χ (trineKleinHilbertCompanion q j) = 0 :=
    trineKleinHilbertAmbientRead_eq_zero χ _ (hχ j)
  fin_cases i
  · exact hRead 0
  · change (trineKleinHilbertConjugate ambientAntipodeDiffeomorph q).comp
      (trineKleinHilbertAmbientRead χ (q.1, ambientAntipode q.2)) = 0
    rw [show trineKleinHilbertAmbientRead χ (q.1, ambientAntipode q.2) = 0 from hRead 1,
      ContinuousLinearMap.comp_zero]
  · change (trineKleinHilbertConjugate swapLast q).comp
      (trineKleinHilbertAmbientRead χ (q.1, swapLast q.2)) = 0
    rw [show trineKleinHilbertAmbientRead χ (q.1, swapLast q.2) = 0 from hRead 2,
      ContinuousLinearMap.comp_zero]
  · change (trineKleinHilbertConjugate ambientAntipodeDiffeomorph q).comp
      ((trineKleinHilbertConjugate swapLast (q.1, ambientAntipode q.2)).comp
        (trineKleinHilbertAmbientRead χ (q.1, swapLast (ambientAntipode q.2)))) = 0
    rw [show trineKleinHilbertAmbientRead χ (q.1, swapLast (ambientAntipode q.2)) = 0 from hRead 3,
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]

/-- The literal four-companion coefficient vanishes outside the common
invariant support of the ambient cutoff. -/
theorem trineKleinHilbertCoefficient_eq_zero_of_not_mem
    (K : Compacts (ℝ × Ambient)) (χ : ℝ × Ambient → ℝ) (b : HilbertParameters)
    {O : Set Time}
    (hρ : ∀ q : Time, (q.1, ambientAntipode q.2) ∈ O ↔ q ∈ O)
    (hP : ∀ q : Time, (q.1, swapLast q.2) ∈ O ↔ q ∈ O)
    (hCut : ∀ q : Time, q ∉ O → χ (q.1, trineSpatialInclusion q.2) = 0)
    (q : Time) (hq : q ∉ O) : trineKleinHilbertCoefficient K χ b q = 0 := by
  rw [trineKleinHilbertCoefficient_eq_ambient_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [trineKleinHilbertAmbientCoefficient_eq_zero χ q
    (fun j ↦ hCut _ (trineKleinHilbertCompanion_not_mem hρ hP q hq j))]
  exact zero_apply _

/-- Each physical action, at every Cayley coefficient, is zero outside
the original invariant free region. No cancellation between companions is
used to prove this support statement. -/
theorem trineKleinHilbertResidualAction_eq_zero_of_not_mem
    (base : StripData trineProductForm) (χ : ℝ × Ambient → ℝ)
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube I₃ (M := TrineProduct) δ planes)
    {O : Set Time}
    (hρ : ∀ q : Time, (q.1, ambientAntipode q.2) ∈ O ↔ q ∈ O)
    (hP : ∀ q : Time, (q.1, swapLast q.2) ∈ O ↔ q ∈ O)
    (hCut : ∀ q : Time, q ∉ O → χ (q.1, trineSpatialInclusion q.2) = 0)
    (w : Point) (hw : (w.2, S.tube (w, 0)) ∉ O) (C : End) (i : Fin 4) :
    trineKleinHilbertResidualAction base χ S w C i = 0 := by
  have hχ (j : Fin 4) : χ (trineKleinHilbertAmbientCompanion (w.2, S.tube (w, 0)) j) = 0 :=
    hCut _ (trineKleinHilbertCompanion_not_mem hρ hP _ hw j)
  rw [trineKleinHilbertResidualAction, trineKleinHilbertAmbientCoefficient_eq_zero χ _ hχ,
    ContinuousLinearMap.comp_zero]

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
  {δ : ℝ}
  (S : SpatialStripTube I₃ (M := TrineProduct) δ
    (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))

/-- One geometric window kills all four actions for every Cayley
coefficient. The window is chosen independently of the parameter. -/
theorem exists_trineKleinHilbertResidualAction_tailWindow
    (hmap : S.map 0 = u.map) (χ : ℝ × Ambient → ℝ)
    {O Ω : Set Time} (hΩ : IsOpen Ω) (hDisjoint : Disjoint Ω O)
    (hEnd : ∀ t : ChordInterval,
      ((t : ℝ), u.map (chordStart, t)) ∈ Ω ∧
      ((t : ℝ), u.map (chordFinish, t)) ∈ Ω)
    (hρ : ∀ q : Time, (q.1, ambientAntipode q.2) ∈ O ↔ q ∈ O)
    (hP : ∀ q : Time, (q.1, swapLast q.2) ∈ O ↔ q ∈ O)
    (hCut : ∀ q : Time, q ∉ O → χ (q.1, trineSpatialInclusion q.2) = 0) :
    ∃ L ≥ (0 : ℝ), ∀ w ∈ openStrip, L ≤ |w.1| → ∀ (C : End) (i : Fin 4),
      trineKleinHilbertResidualAction D χ S w C i = 0 := by
  obtain ⟨L, r, hL, hr, hWindow⟩ :=
    exists_spatialStripTube_uniformEndWindow S hΩ (by simpa only [hmap] using hEnd)
  refine ⟨L, hL, ?_⟩
  intro w hw hTail C i
  have hMem := hWindow 0 S.zero_mem_region (by simpa using hr) w (Ioo_subset_Icc_self hw) hTail
  have hMapAt : stripMap (S.map 0) w = S.tube (w, 0) := by
    simpa only [map_zero, FunLike.coe_zero, Pi.zero_apply]
      using S.stripMap_eq_tube_fullBoundedValue S.zero_mem_region (Ioo_subset_Icc_self hw)
  rw [hMapAt] at hMem
  exact trineKleinHilbertResidualAction_eq_zero_of_not_mem D χ S hρ hP hCut w
    (fun h ↦ Set.disjoint_left.mp hDisjoint hMem h) C i

/-- The already constructed smooth framed actions inherit the physical
support window. These are the literal continuity and tail hypotheses of
the finite-companion weighted cokernel theorem. -/
theorem exists_trineKleinHilbert_currentSmoothAmbientActions_withTail
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (hmap : S.map 0 = u.map)
    (C₀ : ∀ q : Time, EndAt q.2)
    (hSmooth₀ : ContMDiff Iₜ ((I₃).prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ Bundle.TotalSpace.mk' End (E := fun x : TrineProduct ↦ EndAt x) q.2 (C₀ q)))
    (K : Compacts (ℝ × Ambient)) (χ : ℝ × Ambient → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hOff : ∀ q : Time, q.1 ∉ Icc (0 : ℝ) 1 → χ (q.1, trineSpatialInclusion q.2) = 0)
    {O Ω : Set Time} (hΩ : IsOpen Ω) (hDisjoint : Disjoint Ω O)
    (hEnd : ∀ t : ChordInterval,
      ((t : ℝ), u.map (chordStart, t)) ∈ Ω ∧
      ((t : ℝ), u.map (chordFinish, t)) ∈ Ω)
    (hρ : ∀ q : Time, (q.1, ambientAntipode q.2) ∈ O ↔ q ∈ O)
    (hP : ∀ q : Time, (q.1, swapLast q.2) ∈ O ↔ q ∈ O)
    (hCut : ∀ q : Time, q ∉ O → χ (q.1, trineSpatialInclusion q.2) = 0) :
    ∃ L ≥ (0 : ℝ), ∀ (b : HilbertParameters),
      (∀ q, (C₀ q + trineKleinHilbertCoefficient K χ b q).toLinearMap ∈
        ((hσ).symplecticFormAt q.2).compatibleCayleyBall ((J₀).almostComplexStructureAt q.2)) →
      ∃ R : Fin 4 → Point → AmbientEnd →L[ℝ] Fibre,
        (∀ i, ContDiffOn ℝ ∞ (R i) closedStrip) ∧
        (∀ i, EqOn (R i)
          (fun w ↦ trineKleinHilbertResidualAction D χ S w
            (C₀ (w.2, S.tube (w, 0)) +
              trineKleinHilbertCoefficient K χ b (w.2, S.tube (w, 0))) i) openStrip) ∧
        ∀ i w, w ∈ openStrip → L ≤ |w.1| → R i w = 0 := by
  obtain ⟨L, hL, hTail⟩ := exists_trineKleinHilbertResidualAction_tailWindow
    u T S hmap χ hΩ hDisjoint hEnd hρ hP hCut
  refine ⟨L, hL, fun b hValid ↦ ?_⟩
  obtain ⟨R, hR, hEq⟩ := exists_trineKleinHilbert_currentSmoothAmbientActions
    u T S hTube C₀ hSmooth₀ K χ hχ hOff b hValid
  refine ⟨R, hR, hEq, ?_⟩
  intro i w hw hLw
  exact (hEq i hw).trans (hTail w hw hLw _ i)

end JainFirst.Pairwise.TrineAmbient
