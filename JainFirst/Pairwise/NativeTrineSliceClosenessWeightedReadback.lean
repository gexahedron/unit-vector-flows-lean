module

public import JainFirst.Pairwise.NativeTrineSliceClosenessMiddlePhysicalTrace
public import JainFirst.Pairwise.NativeTrineSliceClosenessExteriorReadback
public import JainFirst.Pairwise.NativeTrineSliceClosenessExteriorDecay
public import JainFirst.Floer.CompactStripShift
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReverseReadbackMembership
import all JainFirst.Floer.V4.PairExistence.SpatialChordSpliceCompatibility

/-!
Recover an actual nearby strip in the original weighted source of the
local-S splice. Smallness is of the continuous values only. The full
original Sobolev membership uses the actual decay of each individual
strip and does not assert that the weighted norm tends to zero.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "time" j => (ite (j = true) (1 : ℝ) 0)
local notation "CI" => ChordInterval
local notation "ι" => trineSpatialInclusion
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "Packet" ℓ => TrineGluingNonlinearTubeData L.component R.component ψ B
  I.left_alignment I.right_alignment I.middle_data I.whole_data I.radius I.neighbourhood I.chart_radius ℓ
local notation "planes" => chordSplicedPlanes D hσ ψ L.component.tube R.component.tube
  I.left_alignment I.right_alignment B

/-- On the literal original tube all three reverse pieces glue to a
smooth actual weighted state with its two original traces. -/
theorem exists_trine_weighted_readback
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) (hπ : ε₀ < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε₀ p)
    (hψ : middle.val chordStart ∈ ψ.source) (hZero : ψ (middle.val chordStart) = 0)
    (hLower : ψ.toOpenPartialHomeomorph.IsImage globalTrine (B false))
    (hUpper : ψ.toOpenPartialHomeomorph.IsImage (chordFlow D 0 1 ⁻¹' globalEquators) (B true))
    {r : ℝ} (hr : 0 < r) :
    ∃ η > 0, ∃ N : ℝ, ∀ ℓ ≥ N, ∀ (Z : Packet ℓ) (w : Strip D input output),
      (∀ s ≤ -1, ∀ t : CI, dist (w.slice s t) (L.representative.slice (s+ℓ) t) < η) →
      (∀ s ≥ 1, ∀ t : CI, dist (w.slice s t) (R.representative.slice (s-ℓ) t) < η) →
      (∀ s : ℝ, |s| ≤ 2 → ∀ t : CI, dist (w.slice s t) (middle.val t) < η) →
      ∀ γ : ℝ, δ < γ → 0 < γ → ExponentialChordAsymptotics D w γ →
        ExponentialChordAsymptotics D (L.representative.longitudinalShift ℓ) γ →
        ExponentialChordAsymptotics D (R.representative.longitudinalShift (-ℓ)) γ →
        ∃ x : StripW1p δ (planes ℓ) 4,
          x ∈ Z.tube.region ∧ Z.tube.map x = w.map ∧
          ‖Z.tube.fullBoundedValue x‖ ≤ r ∧
          ContDiffOn ℝ ∞ (Z.tube.fullBoundedValue x : Point → Fibre) Floer.closedStrip := by
  let r' := min r (I.radius/2)
  have hr' : 0 < r' := lt_min hr (half_pos I.radius_pos)
  obtain ⟨ηM,hηM,N,hM⟩ := exists_trine_middle_physical_readback_with_trace I hψ hZero hLower hUpper hr'
  obtain ⟨ηL,hηL,hL⟩ := exists_trine_component_physical_readback L I.left_alignment hr'
  obtain ⟨ηR,hηR,hR⟩ := exists_trine_component_physical_readback R I.right_alignment hr'
  let η := min ηM (min ηL ηR)
  have hη : 0 < η := lt_min hηM (lt_min hηL hηR)
  refine ⟨η,hη,N,?_⟩
  intro ℓ hℓ Z w hLeft hRight hMiddle γ hδγ hγ hDecay hDecayL hDecayR
  let O₀ : Set Point := reverseReadbackPiece (some false)
  let O₁ : Set Point := reverseReadbackPiece (some true)
  have hO₀ : IsOpen O₀ := isOpen_lt continuous_fst continuous_const
  have hO₁ : IsOpen O₁ := isOpen_lt continuous_const continuous_fst
  have heqR (z : Point) : z+(-ℓ,0) = z-(ℓ,0) := by
    ext <;> simp [sub_eq_add_neg]
  obtain ⟨ξL,hSmL,hValL,hTrL,K₀,hK₀,hJetL⟩ := hL w ℓ O₀ hO₀ (by
    intro z hz
    have hs : z.1 < -1 := hz.2
    have hh := hLeft z.1 hs.le (chordParameter z.2)
    simpa only [Strip.slice,ContinuousMap.curry_apply,stripMap,Prod.fst_add,Prod.snd_add,add_zero] using
      hh.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨ξR,hSmR,hValR,hTrR,K₁,hK₁,hJetR⟩ := hR w (-ℓ) O₁ hO₁ (by
    intro z hz
    have hs : 1 < z.1 := hz.2
    have hh := hRight z.1 hs.le (chordParameter z.2)
    simpa only [Strip.slice,ContinuousMap.curry_apply,stripMap,Prod.fst_add,Prod.snd_add,add_zero,sub_eq_add_neg] using
      hh.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨ξM,hSmM,hValM,hTrM⟩ := hM ℓ hℓ Z w (by
    intro z hz
    have hs : |z.1| < 2 := hz.2
    exact (hMiddle z.1 hs.le (chordParameter z.2)).trans_le (min_le_left _ _))
  let ξp : Option Bool → Point → Fibre
    | none => ξM
    | some false => ξL
    | some true => ξR
  have hSmooth (j : Option Bool) : ContDiffOn ℝ ∞ (ξp j) (Floer.closedStrip ∩ reverseReadbackPiece j) := by
    cases j with
    | none => exact hSmM
    | some j => cases j <;> first | exact hSmL | exact hSmR
  have hSmall (j : Option Bool) (z : Point) (hz : z ∈ Floer.closedStrip ∩ reverseReadbackPiece j) :
      ‖ξp j z‖ ≤ r' := by
    cases j with
    | none => exact (hValM z hz).1
    | some j =>
      cases j
      · exact (mem_ball_zero_iff.mp (hValL z hz).1).le
      · exact (mem_ball_zero_iff.mp (hValR z hz).1).le
  have hTube (j : Option Bool) (z : Point) (hz : z ∈ Floer.closedStrip ∩ reverseReadbackPiece j) :
      Z.tube.tube (z,ξp j z) = stripMap w.map z := by
    cases j with
    | none => exact (hValM z hz).2
    | some j =>
      cases j
      · have hs : z.1 < -1 := hz.2
        rw [Z.literal ⟨hz.1,mem_univ _⟩,chordFlowSplicedTube_left _ _ _ _ _ _ _ _ _ hs.le]
        exact (hValL z hz).2
      · have hs : 1 < z.1 := hz.2
        rw [Z.literal ⟨hz.1,mem_univ _⟩,chordFlowSplicedTube_right _ _ _ _ _ _ _ _ _ hs.le]
        simpa only [heqR] using (hValR z hz).2
  have hTr (i : Option Bool) (j : Bool) (s : ℝ) (hs : (s,time j) ∈ reverseReadbackPiece i) :
      ξp i (s,time j) ∈ planes ℓ j s := by
    cases i with
    | none => exact hTrM j s hs
    | some i =>
      cases i
      · have hs' : s < -1 := hs
        rw [chordSplicedPlanes,ite_eq_left hs'.le]
        change I.left_alignment (ξL (s,time j)) ∈ trineSpatialPlanes L.representative.map L.transport (trineSpatialStripEdges L.representative) j (s+ℓ)
        exact hTrL j s hs
      · have hs' : 1 < s := hs
        have hneg : ¬ s ≤ -1 := by linarith only [hs']
        rw [chordSplicedPlanes,ite_eq_right hneg,ite_eq_left hs'.le]
        change I.right_alignment (ξR (s,time j)) ∈ trineSpatialPlanes R.representative.map R.transport (trineSpatialStripEdges R.representative) j (s-ℓ)
        simpa only [sub_eq_add_neg] using hTrR j s hs
  obtain ⟨CL,RL,hCL,_,hEndL⟩ := exists_trine_exterior_difference_firstJet_decay ε₀ hε₀ hπ hH
    (L.representative.longitudinalShift ℓ) w true rfl hγ hDecayL hDecay
  obtain ⟨CR,RR,hCR,_,hEndR⟩ := exists_trine_exterior_difference_firstJet_decay ε₀ hε₀ hπ hH
    (R.representative.longitudinalShift (-ℓ)) w false rfl hγ hDecayR hDecay
  have hδL (z : Point) (hz : z ∈ Floer.closedStrip) (hEnd : z.1 ≤ -RL) (hz' : z ∈ O₀) :
      ‖reverseReadbackJet ξL z‖ ≤ (K₀*CL) * Real.exp (-(γ * |z.1|)) := by
    have he : (fun y : Point ↦ ι (stripMap w.map y) - ι (stripMap L.representative.map (y+(ℓ,0)))) =
        (fun y : Point ↦ ι (stripMap w.map y) - ι (stripMap (L.representative.longitudinalShift ℓ).map y)) := by
      funext y
      rw [Strip.longitudinalShift_map,stripMap_compactStripShift]
      rw [show y+(ℓ,0) = (y.1+ℓ,y.2) from Prod.ext rfl (add_zero y.2)]
    have hh := hJetL z ⟨hz,hz'⟩
    dsimp only at hh
    have he₀ := congrFun he z
    rw [he₀,he] at hh
    have hh' := hh.trans (mul_le_mul_of_nonneg_left (hEndL z hz hEnd) hK₀.le)
    simpa only [mul_assoc] using hh'
  have hδR (z : Point) (hz : z ∈ Floer.closedStrip) (hEnd : RR ≤ z.1) (hz' : z ∈ O₁) :
      ‖reverseReadbackJet ξR z‖ ≤ (K₁*CR) * Real.exp (-(γ * |z.1|)) := by
    have he : (fun y : Point ↦ ι (stripMap w.map y) - ι (stripMap R.representative.map (y+(-ℓ,0)))) =
        (fun y : Point ↦ ι (stripMap w.map y) - ι (stripMap (R.representative.longitudinalShift (-ℓ)).map y)) := by
      funext y
      rw [Strip.longitudinalShift_map,stripMap_compactStripShift]
      rw [show y+(-ℓ,0) = (y.1+(-ℓ),y.2) from Prod.ext rfl (add_zero y.2)]
    have hh := hJetR z ⟨hz,hz'⟩
    dsimp only at hh
    have he₀ := congrFun he z
    rw [he₀,he] at hh
    have hh' := hh.trans (mul_le_mul_of_nonneg_left (hEndR z hz hEnd) hK₁.le)
    simpa only [mul_assoc] using hh'
  obtain ⟨ξ,hξ,hξr,x,hx,hMap,_,hRead⟩ := exists_regionalState_of_literal_reverseReadbackPieces
    Z.tube w.map ξp hr'.le (by rw [Z.radius_eq]; exact (min_le_right _ _).trans_lt (half_lt_self I.radius_pos))
    hSmooth hSmall hTube (fun j s hs ↦ hTr j false s hs) (fun j s hs ↦ hTr j true s hs)
    hδγ hδγ (mul_nonneg hK₀.le hCL) (mul_nonneg hK₁.le hCR) hδL hδR
  refine ⟨x,hx,hMap,?_ ,hξ.congr hRead⟩
  apply (BoundedContinuousFunction.norm_le hr.le).mpr
  intro z
  let z' := closedStripValuePoint z
  have hz' := z'.property
  have heq : Z.tube.fullBoundedValue x z = Z.tube.fullBoundedValue x z'.val := by
    simp only [Z.tube.fullBoundedValue_apply]
    exact congrArg (Z.tube.value x) (Subtype.ext (closedStripValuePoint_coe hz').symm)
  rw [heq,hRead z'.val hz']
  exact (hξr z'.val hz').trans (min_le_left _ _)

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trine_weighted_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trine_weighted_readback
