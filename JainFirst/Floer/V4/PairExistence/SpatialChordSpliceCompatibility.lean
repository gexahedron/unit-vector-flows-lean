module

public import JainFirst.Floer.V4.PairExistence.SpatialChordFibreSplice
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.ChordFlowPregluing
import all JainFirst.StripGluingPreglue

/-! The neck formula agrees with the true exterior tube germs and has the
original physical pregluing as its zero section. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti TauCeti.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 130000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M]
  {σ : SmoothTwoForm I M} {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "Chart" => PartialDiffeomorph I 𝓘(ℝ,E) M E ∞

omit [FiniteDimensional ℝ E] in
private theorem clm_inverse_apply_apply_of_isInvertible {L : E →L[ℝ] E}
    (hL : L.IsInvertible) (x : E) : L.inverse (L x) = x := by
  obtain ⟨e,he⟩ := hL
  rw [← he,ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply x

omit [FiniteDimensional ℝ E] in
private theorem clm_apply_inverse_apply_of_isInvertible {L : E →L[ℝ] E}
    (hL : L.IsInvertible) (x : E) : L (L.inverse x) = x := by
  obtain ⟨e,he⟩ := hL
  rw [← he,ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply x

theorem chordSplicedCoordinate_left
    (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate) (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) {z : Point} (x : E) (hz : z.1 ≤ -1)
    (hK : (chordFibreJacobian A hσ ψ S T ℓ z).1.IsInvertible) :
    chordSplicedCoordinate A hσ ψ S T eL eR ℓ z x = (S.undoHamiltonian A hσ).coordinateTube ψ (z + (ℓ,0),eL x) := by
  have hL := pregluingCutoff_of_le_neg_one hz
  have hR := pregluingCutoff_of_one_le (show 1 ≤ -z.1 by linarith)
  simp only [chordSplicedCoordinate,chordSplicedFibreJacobian,hL,hR,one_smul,zero_smul,
    add_zero,ContinuousLinearMap.comp_apply,clm_inverse_apply_apply_of_isInvertible hK]
  rfl

theorem chordSplicedCoordinate_right
    (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate) (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) {z : Point} (x : E) (hz : 1 ≤ z.1)
    (hK : (chordFibreJacobian A hσ ψ S T ℓ z).2.IsInvertible) :
    chordSplicedCoordinate A hσ ψ S T eL eR ℓ z x = (T.undoHamiltonian A hσ).coordinateTube ψ (z - (ℓ,0),eR x) := by
  have hL := pregluingCutoff_of_one_le hz
  have hR := pregluingCutoff_of_le_neg_one (show -z.1 ≤ -1 by linarith)
  simp only [chordSplicedCoordinate,chordSplicedFibreJacobian,hL,hR,one_smul,zero_smul,
    zero_add,ContinuousLinearMap.comp_apply,clm_inverse_apply_apply_of_isInvertible hK]
  rfl

/-- The central coordinate formula and the physical shifted component
tubes are literally equal on the plateau overlaps. -/
theorem chordFlowSplicedTube_eq_chart
    (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate) (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) {z : Point} (x : E) (hz : z ∈ closedStrip)
    (hK₀ : (chordFibreJacobian A hσ ψ S T ℓ z).1.IsInvertible)
    (hK₁ : (chordFibreJacobian A hσ ψ S T ℓ z).2.IsInvertible)
    (hS : z.1 ≤ -1 → (S.undoHamiltonian A hσ).tube (z + (ℓ,0),eL x) ∈ ψ.source)
    (hT : 1 ≤ z.1 → (T.undoHamiltonian A hσ).tube (z - (ℓ,0),eR x) ∈ ψ.source) :
    chordFlowSplicedTube A hσ ψ S T eL eR ℓ (z,x) =
      chordFlowChartTube A ψ (z.2,chordSplicedCoordinate A hσ ψ S T eL eR ℓ z x) := by
  by_cases hl : z.1 ≤ -1
  · rw [chordFlowSplicedTube_left A hσ ψ S T eL eR ℓ x hl,
      chordSplicedCoordinate_left A hσ ψ S T eL eR ℓ x hl hK₀]
    change _ = chordFlow A 0 z.2 (ψ.symm
      (ψ ((S.undoHamiltonian A hσ).tube (z+(ℓ,0),eL x))))
    have he : ψ.symm (ψ ((S.undoHamiltonian A hσ).tube (z+(ℓ,0),eL x))) =
        (S.undoHamiltonian A hσ).tube (z+(ℓ,0),eL x) :=
      ψ.toPartialEquiv.left_inv (hS hl)
    rw [he]
    have hz' : z + (ℓ,0) ∈ closedStrip := by
      change (z + (ℓ,0)).2 ∈ Icc (0 : ℝ) 1
      rw [Prod.snd_add,add_zero]
      exact hz
    rw [S.undoHamiltonian_tube A hσ hz' (eL x)]
    rw [Prod.snd_add,add_zero,chordFlow_trans A hσ,chordFlow_self]
  · by_cases hr : 1 ≤ z.1
    · rw [chordFlowSplicedTube_right A hσ ψ S T eL eR ℓ x hr,
        chordSplicedCoordinate_right A hσ ψ S T eL eR ℓ x hr hK₁]
      change _ = chordFlow A 0 z.2 (ψ.symm
        (ψ ((T.undoHamiltonian A hσ).tube (z-(ℓ,0),eR x))))
      have he : ψ.symm (ψ ((T.undoHamiltonian A hσ).tube (z-(ℓ,0),eR x))) =
          (T.undoHamiltonian A hσ).tube (z-(ℓ,0),eR x) :=
        ψ.toPartialEquiv.left_inv (hT hr)
      rw [he]
      have hz' : z - (ℓ,0) ∈ closedStrip := by
        change (z - (ℓ,0)).2 ∈ Icc (0 : ℝ) 1
        rw [Prod.snd_sub,sub_zero]
        exact hz
      rw [T.undoHamiltonian_tube A hσ hz' (eR x)]
      rw [Prod.snd_sub,sub_zero,chordFlow_trans A hσ,chordFlow_self]
    · simp only [chordFlowSplicedTube,ite_eq_right hl,ite_eq_right hr]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M] in
private theorem spatialTube_zero_eq (S : SpatialStripTube I (M := M) δ P) (z : Point) : S.tube (z,0) = stripMap (S.map 0) z :=
  (S.compactTube_pullback z 0).symm.trans (S.map_zero (stripParameter z.1,chordParameter z.2)).symm

/-- The whole nonlinear splice uses exactly the previously checked
physical preglued map as its zero displacement. -/
theorem chordFlowSplicedTube_zero
    (A : StripData (I := I) σ) (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    {L₀ L₁ : Set M} {input middle output : HamiltonianChord A L₀ L₁}
    (u : Strip A middle output) (v : Strip A input middle) (hω : σ.IsSymplectic)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ)
    (hS : S.map 0 = u.map) (hT : T.map 0 = v.map) {z : Point} (hz : z ∈ closedStrip) :
    chordFlowSplicedTube A hω.isNondegenerate ψ S T eL eR ℓ (z,0) =
      chordFlowChartPreglue A hω u v ψ ℓ z := by
  by_cases hl : z.1 ≤ -1
  · rw [chordFlowSplicedTube_left A hω.isNondegenerate ψ S T eL eR ℓ 0 hl,
      chordFlowChartPreglue_left A hω u v ψ ℓ hz hl,map_zero,spatialTube_zero_eq,hS]
  by_cases hr : 1 ≤ z.1
  · rw [chordFlowSplicedTube_right A hω.isNondegenerate ψ S T eL eR ℓ 0 hr,
      chordFlowChartPreglue_right A hω u v ψ ℓ hz hr,map_zero,spatialTube_zero_eq,hT]
  have hLeft (w : Point) (hw : w ∈ closedStrip) :
      SpatialStripTube.coordinateTube (S.undoHamiltonian A hω.isNondegenerate) ψ (w,0) =
        ψ (stripMap (chordFlowStraightenedMap hω.isNondegenerate u) w) := by
    change ψ ((S.undoHamiltonian A hω.isNondegenerate).tube (w,0)) = _
    rw [S.undoHamiltonian_tube A hω.isNondegenerate hw,spatialTube_zero_eq,hS]
    change _ = ψ (chordFlow A (chordParameter w.2 : ℝ) 0 (stripMap u.map w))
    rw [congrArg Subtype.val (projIcc_of_mem zero_le_one hw)]
  have hRight (w : Point) (hw : w ∈ closedStrip) :
      SpatialStripTube.coordinateTube (T.undoHamiltonian A hω.isNondegenerate) ψ (w,0) =
        ψ (stripMap (chordFlowStraightenedMap hω.isNondegenerate v) w) := by
    change ψ ((T.undoHamiltonian A hω.isNondegenerate).tube (w,0)) = _
    rw [T.undoHamiltonian_tube A hω.isNondegenerate hw,spatialTube_zero_eq,hT]
    change _ = ψ (chordFlow A (chordParameter w.2 : ℝ) 0 (stripMap v.map w))
    rw [congrArg Subtype.val (projIcc_of_mem zero_le_one hw)]
  have hL : z + (ℓ,0) ∈ closedStrip := by
    change (z + (ℓ,0)).2 ∈ Icc (0 : ℝ) 1
    rw [Prod.snd_add,add_zero]
    exact hz
  have hR : z - (ℓ,0) ∈ closedStrip := by
    change (z - (ℓ,0)).2 ∈ Icc (0 : ℝ) 1
    rw [Prod.snd_sub,sub_zero]
    exact hz
  simp only [chordFlowSplicedTube,ite_eq_right hl,ite_eq_right hr,chordFlowChartTube,
    chordFlowChartPreglue,chordFlowChartPreglueStraight,StripGluing.chartPreglue,
    chordSplicedCoordinate_zero,preglue,hLeft _ hL,hRight _ hR,Function.comp_apply]
  rfl

/-- True source planes of the piecewise nonlinear splice. They use the
original boundary traces outside and the common chord chart inside. -/
@[expose] def chordSplicedPlanes
    (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate) (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (B : Bool → Submodule ℝ E) (ℓ : ℝ) (side : Bool) (s : ℝ) : Submodule ℝ E :=
  if s ≤ -1 then (P side (s + ℓ)).comap eL.toLinearMap
  else if 1 ≤ s then (Q side (s - ℓ)).comap eR.toLinearMap else
    (B side).comap (chordSplicedFibreJacobian A hσ ψ S T eL eR ℓ (s,if side then 1 else 0)).toLinearMap

/-- On the neck, the source plane maps into both actual nonlinear
component trace fibres before their chart values are interpolated. -/
theorem chordSplicedCoordinate_mem_common_trace
    (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate) (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (B : Bool → Submodule ℝ E) (ℓ : ℝ)
    (side : Bool) {s : ℝ} (hs₀ : -1 < s) (hs₁ : s < 1) (x : E)
    (hx : x ∈ chordSplicedPlanes A hσ ψ S T eL eR B ℓ side s)
    (hK₀ : (chordFibreJacobian A hσ ψ S T ℓ (s,if side then 1 else 0)).1.IsInvertible)
    (hK₁ : (chordFibreJacobian A hσ ψ S T ℓ (s,if side then 1 else 0)).2.IsInvertible)
    (hPlane₀ : ∀ y, (chordFibreJacobian A hσ ψ S T ℓ (s,if side then 1 else 0)).1 y ∈ B side ↔
      y ∈ P side (s + ℓ))
    (hPlane₁ : ∀ y, (chordFibreJacobian A hσ ψ S T ℓ (s,if side then 1 else 0)).2 y ∈ B side ↔
      y ∈ Q side (s - ℓ))
    (hRead₀ : let z : Point := (s,if side then 1 else 0)
      let v := (chordFibreJacobian A hσ ψ S T ℓ z).1.inverse
        (chordSplicedFibreJacobian A hσ ψ S T eL eR ℓ z x)
      v ∈ P side (s + ℓ) →
        (S.undoHamiltonian A hσ).coordinateTube ψ ((s + ℓ,if side then 1 else 0),v) ∈ B side)
    (hRead₁ : let z : Point := (s,if side then 1 else 0)
      let v := (chordFibreJacobian A hσ ψ S T ℓ z).2.inverse
        (chordSplicedFibreJacobian A hσ ψ S T eL eR ℓ z x)
      v ∈ Q side (s - ℓ) →
        (T.undoHamiltonian A hσ).coordinateTube ψ ((s - ℓ,if side then 1 else 0),v) ∈ B side) :
    chordSplicedCoordinate A hσ ψ S T eL eR ℓ (s,if side then 1 else 0) x ∈ B side := by
  let z : Point := (s,if side then 1 else 0)
  let K := chordFibreJacobian A hσ ψ S T ℓ z
  let b := chordSplicedFibreJacobian A hσ ψ S T eL eR ℓ z x
  have hb : b ∈ B side := by
    rw [chordSplicedPlanes,ite_eq_right (not_le.mpr hs₀),ite_eq_right (not_le.mpr hs₁)] at hx
    exact hx
  have h₀ : K.1.inverse b ∈ P side (s + ℓ) := (hPlane₀ _).mp (by
    change K.1 (K.1.inverse b) ∈ B side
    rw [clm_apply_inverse_apply_of_isInvertible hK₀]
    exact hb)
  have h₁ : K.2.inverse b ∈ Q side (s - ℓ) := (hPlane₁ _).mp (by
    change K.2 (K.2.inverse b) ∈ B side
    rw [clm_apply_inverse_apply_of_isInvertible hK₁]
    exact hb)
  apply chordSplicedCoordinate_mem_plane A hσ ψ S T eL eR ℓ z x (B side)
  · simpa only [z,Prod.mk_add_mk,add_zero] using hRead₀ h₀
  · simpa only [z,Prod.mk_sub_mk,sub_zero] using hRead₁ h₁

end JainFirst.Floer.V4
