module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.DeepFrames
public import JainFirst.Unconditional.Polygon.Caps.Excision.GluedLoop
public import JainFirst.Floer.V4.PairExistence.FiniteSphereTransport

/-! Rotation frames on filled discs and continuous removal of the selected
polygon end cutoff. The cutoff homotopy preserves total reality of the
literal selected boundary condition. -/

public noncomputable section

open Complex Filter Function Manifold Matrix Metric Set TauCeti WithLp
open scoped BigOperators ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

namespace JainFirst.Unconditional.Polygon.Index

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Degree JainFirst.Unconditional.Polygon.Caps.Excision
  JainFirst.Unconditional.Polygon.Centre

section Rotation

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

private theorem smul_mem_closedDisc (t : ChordInterval) (w : closedDisc) :
    (t : ℝ) • (w : ℂ) ∈ closedDisc := by
  apply mem_closedBall_zero_iff.mpr
  rw [norm_smul, Real.norm_of_nonneg t.property.1]
  calc (t : ℝ) * ‖(w : ℂ)‖ ≤ (t : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.property) t.property.1
    _ ≤ 1 := by simpa only [mul_one] using t.property.2

@[expose] def polygonDiscCentre : closedDisc := ⟨0, mem_closedBall_self zero_le_one⟩

/-- Rotation transport of a continuous closed disc extends over its whole boundary. -/
theorem exists_closedDisc_rotation (u : C(closedDisc, UnitSphere)) :
    ∃ R : C(closedDisc, SO₃), ∀ w, TiltedTorus.sphereRotation (R w) (u polygonDiscCentre) = u w := by
  let radial (p : ChordInterval × closedDisc) : closedDisc :=
    ⟨(p.1 : ℝ) • (p.2 : ℂ), smul_mem_closedDisc p.1 p.2⟩
  have hradial : Continuous radial :=
    ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  let F : C(ChordInterval × closedDisc, UnitSphere) := ⟨u ∘ radial, u.continuous.comp hradial⟩
  obtain ⟨N, hN⟩ := exists_sphereTransportSubdivision F
  let point (j : ℕ) (w : closedDisc) : UnitSphere := F (sphereTransportSubdivision N j, w)
  let read (j : ℕ) (w : closedDisc) : R³ := ofLp (point j w : Vec3)
  have hread (j : ℕ) : Continuous (read j) := by
    change Continuous (fun w : closedDisc ↦ ofLp (point j w : Vec3))
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).continuous.comp
      (continuous_subtype_val.comp (F.continuous.comp (continuous_const.prodMk continuous_id)))
  have hNorm (w : closedDisc) (j : ℕ) : read j w ⬝ᵥ read j w = 1 :=
    unitSphere_dotProduct_self (point j w)
  have hDen (w : closedDisc) (j : ℕ) (hj : j < N + 1) :
      (read j w + read (j + 1) w) ⬝ᵥ (read j w + read (j + 1) w) ≠ 0 :=
    rotationPairDenominator_ne_zero_of_dist_lt (hN j hj w)
  let R (w : closedDisc) : SO₃ :=
    ⟨sphereTransportMatrix (fun j ↦ read j w) (N + 1),
      sphereTransportMatrix_mem_specialOrthogonal _ _ (fun j _ ↦ hNorm w j) (hDen w)⟩
  have hR : Continuous R :=
    (continuous_sphereTransportMatrix read (N + 1) (fun j _ ↦ hread j)
      (fun j hj w ↦ hDen w j hj)).subtype_mk _
  refine ⟨⟨R, hR⟩, fun w ↦ ?_⟩
  have hpoint0 : point 0 w = u polygonDiscCentre := by
    dsimp only [point]
    rw [sphereTransportSubdivision_zero]
    apply congrArg u
    apply Subtype.ext
    change (chordStart : ℝ) • (w : ℂ) = (polygonDiscCentre : ℂ)
    exact zero_smul ℝ (w : ℂ)
  have hpoint1 : point (N + 1) w = u w := by
    dsimp only [point]
    rw [sphereTransportSubdivision_last]
    apply congrArg u
    apply Subtype.ext
    exact one_smul ℝ (w : ℂ)
  apply Subtype.ext
  apply ofLp_injective (p := 2)
  change ofLp ((TiltedTorus.sphereRotation (R w) (u polygonDiscCentre) : UnitSphere) : Vec3) = ofLp (u w : Vec3)
  rw [TiltedTorus.sphereRotation_coordinates, ← hpoint0, ← hpoint1]
  exact sphereTransportMatrix_mulVec _ _ (fun j _ ↦ hNorm w j) (hDen w)

/-- The product rotation transport on a closed disc is an actual family of rotations. -/
theorem exists_closedDisc_productRotation (D : Type) [Fintype D]
    (u : C(closedDisc, D → UnitSphere)) :
    ∃ R : C(closedDisc, D → SO₃), ∀ w, TiltedTorus.productRotation (R w) (u polygonDiscCentre) = u w := by
  classical
  let coordinate (d : D) : C(closedDisc, UnitSphere) :=
    ⟨fun w ↦ u w d, (continuous_apply d).comp u.continuous⟩
  choose R hR using fun d ↦ exists_closedDisc_rotation (coordinate d)
  refine ⟨⟨fun w d ↦ R d w, continuous_pi fun d ↦ (R d).continuous⟩, fun w ↦ funext fun d ↦ ?_⟩
  exact hR d w

end Rotation

section EndPath

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "rk" => Fintype.card Dt
local notation "J₀" => potentialProductStructure Dt
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val
local notation "Rh" => harmonicAffineEndRadii d₀.val hn

variable (M : SelectedLocalModel G φ a hn X d₀ x z u) (k : Fin (n + 1))

/-- On the open strip the selected end symbol is the round structure in the chord chart. -/
theorem endP_eq_roundChart_open {q : Point} (hq : q ∈ Floer.openStrip)
    (hd : (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) q) :
    endP M k q = stripEndChartPrincipal J₀ (selectedEndChart M k)
      (chordFlowRawEnd (FloerGeometry.stripDataAtEnd (Base) X k)
        (u.toFun ∘ ((Kd).endChart k).toFun)) q := by
  rw [← selectedEnd_jetPrincipal M k hq hd, (selectedEndChord_spec M k).2.2.2.2.2]
  refine ContinuousLinearMap.ext fun a ↦ ?_
  rw [jetPrincipal_apply, stripEndChartJetSymbol_apply, zero_add, map_zero, add_zero]

/-- The selected collar margin works for the entire unfrozen family of end symbols. -/
theorem endComplexPath_totallyReal {q : Point} (hq : q ∈ Floer.closedStrip)
    (hd : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (b : Bool) (s : ℝ) :
    IsMaximalTotallyReal
      (complexPath (endP M k q) (endJ M k) β : Fibre →ₗ[ℝ] Fibre)
      ((selectedEndModel M k).c.planes b s) := by
  obtain ⟨θ, hθ, hdisj, hbound⟩ := selectedDeep_collar_margin M k
  have hsmall := selectedEnd_small M k hq hd
  have hJ₂ := endJ_mul_self M k
  have hP₂ := endP_mul_self M k (endDeep_of_collar M k hq hd)
  have hunit := (isUnit_complexPathFrame_and_norm_inverse_le hJ₂ hβ0 hβ1 hsmall).1
  have hsq := complexPath_mul_self hJ₂ hunit
  have hinj : Function.Injective (complexPath (endP M k q) (endJ M k) β) := by
    intro v w h
    have hv := congrArg (fun A : Fibre →L[ℝ] Fibre ↦ A v) hsq
    have hw := congrArg (fun A : Fibre →L[ℝ] Fibre ↦ A w) hsq
    change complexPath (endP M k q) (endJ M k) β
      (complexPath (endP M k q) (endJ M k) β v) = -v at hv
    change complexPath (endP M k q) (endJ M k) β
      (complexPath (endP M k q) (endJ M k) β w) = -w at hw
    rw [h, hw, neg_inj] at hv
    exact hv.symm
  have hnorm : ‖complexPath (endP M k q) (endJ M k) β - endJ M k‖ ≤ θ := by
    have h1 := endP_margin M k hbound hq hd
    have h2 := norm_complexPath_sub_le hP₂ hJ₂ hβ0 hβ1 hsmall
    calc ‖complexPath (endP M k q) (endJ M k) β - endJ M k‖
        ≤ ‖complexPath (endP M k q) (endJ M k) β - endP M k q‖ +
          ‖endP M k q - endJ M k‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ θ := by nlinarith only [h1, h2, hθ]
  exact isMaximalTotallyReal_of_disjoint (endJ_injective M k) hinj
    (endJ_planes_isMaximalTotallyReal M k b s) (hdisj _ hnorm b s)

/-- The selected end gauge with a variable rather than frozen principal cutoff. -/
@[expose] def scaledEndGauge (r : ChordInterval) (q : Point) : Fibre →L[ℝ] (Fin rk → ℂ) :=
  endHat M k ∘L Ring.inverse (complexPathFrame (endP M k q) (endJ M k)
    ((r : ℝ) * endBeta M k q)) ∘L (selectedEndModel M k).C q

private theorem scaledEndBeta_mem (r : ChordInterval) (q : Point) :
    0 ≤ (r : ℝ) * endBeta M k q ∧ (r : ℝ) * endBeta M k q ≤ 1 := by
  obtain ⟨hb0, hb1⟩ := endBeta_mem M k q
  exact ⟨mul_nonneg r.property.1 hb0, by nlinarith [mul_le_mul_of_nonneg_right r.property.2 hb0]⟩

private theorem scaledEndFrame_isUnit (r : ChordInterval) {q : Point}
    (hq : q ∈ Floer.closedStrip)
    (hd : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q) :
    IsUnit (complexPathFrame (endP M k q) (endJ M k) ((r : ℝ) * endBeta M k q)) :=
  (isUnit_complexPathFrame_and_norm_inverse_le (endJ_mul_self M k) (scaledEndBeta_mem M k r q).1
    (scaledEndBeta_mem M k r q).2 (selectedEnd_small M k hq hd)).1

@[simp] theorem scaledEndGauge_one (q : Point) : scaledEndGauge M k 1 q = endGauge M k q := by
  simp [scaledEndGauge, endGauge, endFrame]

theorem scaledEndGauge_eq_of_depth_le (r : ChordInterval) {q : Point}
    (hq : signedStripTailLength (decide (k = 0)) q ≤ selectedDeepDepth M k) :
    scaledEndGauge M k r q = endGauge M k q := by
  have hb : endBeta M k q = 0 := stripTailModelCutoff_eq_zero _ _ hq
  simp [scaledEndGauge, endGauge, endFrame, hb]

theorem scaledEndGauge_injective (r : ChordInterval) {q : Point}
    (hq : q ∈ endCollar k (selectedDeepDepth M k - 1)) :
    Function.Injective (scaledEndGauge M k r q) :=
  (endHat_injective M k).comp ((injective_inverse_of_isUnit (scaledEndFrame_isUnit M k r hq.1 hq.2)).comp
    (selectedEnd_C_injective M k (endCollar_subset_endDeep M k hq)))

/-- The family of gauges intertwines every intermediate end structure. -/
theorem scaledEndGauge_complex (r : ChordInterval) {q : Point}
    (hq : q ∈ endCollar k (selectedDeepDepth M k - 1)) (v : Fibre) :
    scaledEndGauge M k r q ((selectedEndModel M k).Ci q
      (complexPath (endP M k q) (endJ M k) ((r : ℝ) * endBeta M k q) ((selectedEndModel M k).C q v))) =
      Complex.I • scaledEndGauge M k r q v := by
  let F := complexPathFrame (endP M k q) (endJ M k) ((r : ℝ) * endBeta M k q)
  have huv := Ring.inverse_mul_cancel _ (scaledEndFrame_isUnit M k r hq.1 hq.2)
  have hinv : Ring.inverse F * F = 1 := huv
  change endHat M k (Ring.inverse F ((selectedEndModel M k).C q
    ((selectedEndModel M k).Ci q
      (complexPath (endP M k q) (endJ M k) ((r : ℝ) * endBeta M k q) ((selectedEndModel M k).C q v))))) = _
  rw [((selectedEndModel M k).C_inv q (endCollar_subset_endDeep M k hq) _).2]
  change endHat M k ((Ring.inverse F * F)
    (endJ M k (Ring.inverse F ((selectedEndModel M k).C q v)))) = _
  rw [hinv, one_apply_eq_self, endHat_complex]
  rfl

/-- At the unfrozen endpoint the family intertwines the actual body structure. -/
theorem scaledEndGauge_zero_complex {q : Point}
    (hq : q ∈ endCollar k (selectedDeepDepth M k - 1)) (v : Fibre) :
    scaledEndGauge M k 0 q (selectedBodyJ M (((Kd).endChart k).toFun q) v) =
      Complex.I • scaledEndGauge M k 0 q v := by
  have hu := scaledEndFrame_isUnit M k 0 hq.1 hq.2
  simp only [Set.Icc.coe_zero, zero_mul] at hu
  have hc := scaledEndGauge_complex M k 0 hq v
  simp only [Set.Icc.coe_zero, zero_mul] at hc
  rw [complexPath_zero (endP_mul_self M k (endCollar_subset_endDeep M k hq)) (endJ_mul_self M k) hu,
    endP_conj M k (endCollar_subset_endDeep M k hq)] at hc
  exact hc

/-- Joint continuity is available on the entire closed strip collar. -/
theorem continuousOn_scaledEndGauge :
    ContinuousOn (fun p : ChordInterval × Point ↦ scaledEndGauge M k p.1 p.2)
      (Set.univ ×ˢ endCollar k (selectedDeepDepth M k - 1)) := by
  let S : Set (ChordInterval × Point) := Set.univ ×ˢ endCollar k (selectedDeepDepth M k - 1)
  have hβ : ContinuousOn (fun p : ChordInterval × Point ↦ (p.1 : ℝ) * endBeta M k p.2) S :=
    ((continuous_subtype_val.comp continuous_fst).mul
      ((contDiff_stripTailModelCutoff _ _).continuous.comp continuous_snd)).continuousOn
  have hend (p : ChordInterval × Point) (hp : p ∈ S) :
      p.2 ∈ endDeep (decide (k = 0)) (selectedEndModel M k).start :=
    endCollar_subset_endDeep M k hp.2
  have hP := (continuousOn_endP M k).comp continuous_snd.continuousOn hend
  have hF : ContinuousOn (fun p : ChordInterval × Point ↦
      complexPathFrame (endP M k p.2) (endJ M k) ((p.1 : ℝ) * endBeta M k p.2)) S :=
    ((continuousOn_const.sub hβ).smul hP).add
      ((continuousOn_const.add hβ).smul continuousOn_const)
  have hInverse : ContinuousOn (fun p : ChordInterval × Point ↦
      Ring.inverse (complexPathFrame (endP M k p.2) (endJ M k) ((p.1 : ℝ) * endBeta M k p.2))) S := by
    intro p hp
    have hu := scaledEndFrame_isUnit M k p.1 hp.2.1 hp.2.2
    have hi := (contDiffAt_ringInverse ℝ (n := 0) hu.unit).continuousAt
    rw [IsUnit.unit_spec] at hi
    exact hi.comp_continuousWithinAt
      (f := fun x : ChordInterval × Point ↦
        complexPathFrame (endP M k x.2) (endJ M k) ((x.1 : ℝ) * endBeta M k x.2)) (hF p hp)
  exact continuousOn_const.clm_comp (hInverse.clm_comp
    ((selectedEndModel M k).C_smooth.continuousOn.comp continuous_snd.continuousOn hend))

/-- The selected trace on each side inside an end is the corresponding constant chord plane. -/
theorem polygonPlanes_map_endC_eq_model {i : Fin (n + 1)} {w : ℂ}
    (hw : w ∈ d₀.val.side i) (hd : (selectedEndModel M k).start < (Rh).endDepth k w) :
    ∃ b : Bool, ((Rh).chartCoordinate k w).2 = (if b then 1 else 0) ∧
      (polygonPlanes M i w).map
      ((selectedEndModel M k).C ((Rh).chartCoordinate k w) : Fibre →ₗ[ℝ] Fibre) =
      (selectedEndModel M k).c.planes b ((Rh).chartCoordinate k w).1 := by
  have hwS := side_subset_surface' d₀.val i hw
  set q := (Rh).chartCoordinate k w
  have hd' : (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) q := by
    rwa [← endDepth_eq_signed]
  have hpos := (selectedEndModel M k).start_nonneg.trans_lt hd'
  obtain ⟨b, hb, hHalf, horig⟩ := exists_side_point (selectedEndModel M k) hwS
    (side_subset_discBoundary d₀.val i hw) hpos
  have hdq : q ∈ endDeep (decide (k = 0)) (selectedEndModel M k).start :=
    ⟨hd', (Rh).chartCoordinate_mem_closedStrip k hwS⟩
  have hik := side_eq_of_mem (selectedEndModel M k) hw hHalf horig
  have htr := (selectedEndModel M k).trace b q.1 hHalf (by rw [← hb]; exact hd')
  rw [horig, ← hb, ← hik] at htr
  refine ⟨b, congrArg Prod.snd hb, ?_⟩
  apply le_antisymm
  · rintro a ⟨v, hv, rfl⟩
    exact (htr v).2 hv
  · intro a ha
    refine ⟨(selectedEndModel M k).Ci q a, (htr _).1 ?_, ((selectedEndModel M k).C_inv q hdq a).2⟩
    rwa [((selectedEndModel M k).C_inv q hdq a).2]

/-- Throughout the cutoff variation the actual side planes stay maximal totally real. -/
theorem scaledEndGauge_polygonPlanes (r : ChordInterval) {i : Fin (n + 1)} {w : ℂ}
    (hw : w ∈ d₀.val.side i) (hd : selectedDeepDepth M k - 1 < (Rh).endDepth k w) :
    IsMaximalTotallyReal (imagUnit rk)
      ((polygonPlanes M i w).map
        (scaledEndGauge M k r ((Rh).chartCoordinate k w) : Fibre →ₗ[ℝ] (Fin rk → ℂ))) := by
  have hwS := side_subset_surface' d₀.val i hw
  set q := (Rh).chartCoordinate k w
  have hq : q ∈ endCollar k (selectedDeepDepth M k - 1) := chartCoordinate_mem_endCollar hwS hd
  have hs : (selectedEndModel M k).start < (Rh).endDepth k w := by
    rw [endDepth_eq_signed]
    exact start_lt_of_collar M k hq.2
  obtain ⟨b, -, hb⟩ := polygonPlanes_map_endC_eq_model M k hw hs
  let β := (r : ℝ) * endBeta M k q
  let A := endHat M k ∘L Ring.inverse (complexPathFrame (endP M k q) (endJ M k) β)
  have hF := scaledEndFrame_isUnit M k r hq.1 hq.2
  have hA := (endHat_injective M k).comp (injective_inverse_of_isUnit hF)
  have hAJ (v : Fibre) : A (complexPath (endP M k q) (endJ M k) β v) = Complex.I • A v := by
    let F := complexPathFrame (endP M k q) (endJ M k) β
    change endHat M k ((Ring.inverse F * F) (endJ M k (Ring.inverse F v))) = _
    rw [Ring.inverse_mul_cancel _ hF, one_apply_eq_self, endHat_complex]
    rfl
  have hmap : ((polygonPlanes M i w).map
      (scaledEndGauge M k r q : Fibre →ₗ[ℝ] (Fin rk → ℂ))) =
      ((selectedEndModel M k).c.planes b q.1).map (A : Fibre →ₗ[ℝ] (Fin rk → ℂ)) := by
    rw [← hb, ← Submodule.map_comp]
    rfl
  rw [hmap]
  exact isMaximalTotallyReal_map_of_complex _
    (endComplexPath_totallyReal M k hq.1 hq.2 (scaledEndBeta_mem M k r q).1
      (scaledEndBeta_mem M k r q).2 b q.1)
    finrank_fibre hA hAJ

end EndPath

section ScaledPolygon

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "rk" => Fintype.card Dt
local notation "J₀" => potentialProductStructure Dt
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val
local notation "Rh" => harmonicAffineEndRadii d₀.val hn

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

/-- The wall of the cutoff correction lies strictly inside the end gauge collar. -/
@[expose] def scaledExcisionGauge (r : ChordInterval) (w : ℂ) : Fibre →L[ℝ] (Fin rk → ℂ) :=
  excisionGauge M w + ∑ k, if selectedDeepDepth M k < (Rh).endDepth k w then
    scaledEndGauge M k r ((Rh).chartCoordinate k w) - endGauge M k ((Rh).chartCoordinate k w) else 0

@[simp] theorem scaledExcisionGauge_one (w : ℂ) : scaledExcisionGauge M 1 w = excisionGauge M w := by
  simp [scaledExcisionGauge]

private theorem scaledExcisionGauge_eq_of_no_deep (r : ChordInterval) {w : ℂ}
    (h : ∀ k, ¬ selectedDeepDepth M k < (Rh).endDepth k w) :
    scaledExcisionGauge M r w = excisionGauge M w := by
  rw [scaledExcisionGauge, sum_ite_none _ _ h, add_zero]

private theorem scaledExcisionGauge_eq_of_deep (r : ChordInterval)
    {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ d₀.val.surface)
    (hd : selectedDeepDepth M k < (Rh).endDepth k w) :
    scaledExcisionGauge M r w = scaledEndGauge M k r ((Rh).chartCoordinate k w) := by
  have hk : selectedDeepDepth M k - 1 < (Rh).endDepth k w := by linarith
  have h' : ∀ j, j ≠ k → ¬ selectedDeepDepth M j < (Rh).endDepth j w :=
    fun j hj hdep ↦ other_inactive M hw hk j hj (by linarith)
  have hq : selectedDeepDepth M k - 1 / 4 <
      signedStripTailLength (decide (k = 0)) ((Rh).chartCoordinate k w) := by
    rw [← endDepth_eq_signed]
    linarith
  rw [scaledExcisionGauge, sum_ite_single _ _ hd h', excisionGauge_eq_end M hw hk,
    endPatched_eq_end M k hq]
  abel

private theorem excisionJ_eq_body_of_no_deep {w : ℂ} (hw : w ∈ d₀.val.surface)
    (h : ∀ k, ¬ selectedDeepDepth M k < (Rh).endDepth k w) :
    excisionJ M w = selectedBodyJ M w := by
  by_cases he : ∃ k, selectedDeepDepth M k - 1 < (Rh).endDepth k w
  · obtain ⟨k, hk⟩ := he
    have hq := chartCoordinate_mem_endCollar hw hk
    have hdep : signedStripTailLength (decide (k = 0)) ((Rh).chartCoordinate k w) ≤
        selectedDeepDepth M k := by rw [← endDepth_eq_signed]; exact le_of_not_gt (h k)
    have hs := start_lt_of_collar M k hq.2
    rw [← endDepth_eq_signed] at hs
    rw [excisionJ_eq_end M hw hk, endStructure_of_le M k hq.1 hq.2 hdep,
      endChart_chartCoordinate M hw hs]
  · exact excisionJ_eq_body M (not_exists.mp he)

/-- Removing the model cutoff restores a frame for the actual body structure. -/
theorem scaledExcisionGauge_zero_complex {w : ℂ} (hw : w ∈ d₀.val.surface) (v : Fibre) :
    scaledExcisionGauge M 0 w (selectedBodyJ M w v) = Complex.I • scaledExcisionGauge M 0 w v := by
  by_cases h : ∃ k, selectedDeepDepth M k < (Rh).endDepth k w
  · obtain ⟨k, hk⟩ := h
    have hq := chartCoordinate_mem_endCollar hw (show selectedDeepDepth M k - 1 < _ by linarith)
    have hs := start_lt_of_collar M k hq.2
    rw [← endDepth_eq_signed] at hs
    have he := endChart_chartCoordinate M hw hs
    rw [scaledExcisionGauge_eq_of_deep M 0 hw hk]
    simpa only [he] using scaledEndGauge_zero_complex M k hq v
  · rw [scaledExcisionGauge_eq_of_no_deep M 0 (not_exists.mp h)]
    simpa only [excisionJ_eq_body_of_no_deep M hw (not_exists.mp h)] using excisionGauge_complex M hw v

/-- The full family is a family of actual frames over the original surface. -/
theorem scaledExcisionGauge_injective (r : ChordInterval) {w : ℂ}
    (hw : w ∈ d₀.val.surface) : Function.Injective (scaledExcisionGauge M r w) := by
  by_cases h : ∃ k, selectedDeepDepth M k < (Rh).endDepth k w
  · obtain ⟨k, hk⟩ := h
    rw [scaledExcisionGauge_eq_of_deep M r hw hk]
    exact scaledEndGauge_injective M k r (chartCoordinate_mem_endCollar hw (by linarith))
  · rw [scaledExcisionGauge_eq_of_no_deep M r (not_exists.mp h)]
    exact excisionGauge_injective M hw

theorem scaledExcisionGauge_polygonPlanes (r : ChordInterval) {i : Fin (n + 1)} {w : ℂ}
    (hw : w ∈ d₀.val.side i) :
    IsMaximalTotallyReal (imagUnit rk)
      ((polygonPlanes M i w).map (scaledExcisionGauge M r w : Fibre →ₗ[ℝ] (Fin rk → ℂ))) := by
  have hwS := side_subset_surface' d₀.val i hw
  by_cases h : ∃ k, selectedDeepDepth M k < (Rh).endDepth k w
  · obtain ⟨k, hk⟩ := h
    rw [scaledExcisionGauge_eq_of_deep M r hwS hk]
    exact scaledEndGauge_polygonPlanes M k r hw (by linarith)
  · rw [scaledExcisionGauge_eq_of_no_deep M r (not_exists.mp h)]
    exact gluedPolygonPlane_isMaximalTotallyReal M hw

/-- Near its patch wall the full family is already the continuously varied end gauge. -/
theorem scaledExcisionGauge_eq_end (r : ChordInterval) {k : Fin (n + 1)} {w : ℂ}
    (hw : w ∈ d₀.val.surface) (hd : selectedDeepDepth M k - 1 / 4 < (Rh).endDepth k w) :
    scaledExcisionGauge M r w = scaledEndGauge M k r ((Rh).chartCoordinate k w) := by
  by_cases h : selectedDeepDepth M k < (Rh).endDepth k w
  · exact scaledExcisionGauge_eq_of_deep M r hw h
  have h' : selectedDeepDepth M k - 1 < (Rh).endDepth k w := by linarith
  have hall (j : Fin (n + 1)) : ¬ selectedDeepDepth M j < (Rh).endDepth j w := by
    by_cases hj : j = k
    · simpa only [hj] using h
    · exact fun hdep ↦ other_inactive M hw h' j hj (by linarith)
  have hq : selectedDeepDepth M k - 1 / 4 <
      signedStripTailLength (decide (k = 0)) ((Rh).chartCoordinate k w) := by
    rwa [← endDepth_eq_signed]
  have hq' : signedStripTailLength (decide (k = 0)) ((Rh).chartCoordinate k w) ≤
      selectedDeepDepth M k := by
    rw [← endDepth_eq_signed]
    exact le_of_not_gt h
  rw [scaledExcisionGauge_eq_of_no_deep M r hall, excisionGauge_eq_end M hw h',
    endPatched_eq_end M k hq, scaledEndGauge_eq_of_depth_le M k r hq']

/-- The selected cutoff can be removed continuously on the full punctured closed disc. -/
theorem continuousOn_scaledExcisionGauge :
    ContinuousOn (fun p : ChordInterval × ℂ ↦ scaledExcisionGauge M p.1 p.2)
      (Set.univ ×ˢ d₀.val.surface) := by
  let S : Set (ChordInterval × ℂ) := Set.univ ×ˢ d₀.val.surface
  intro p hp
  have hdepth (k : Fin (n + 1)) : ContinuousAt (fun v : ChordInterval × ℂ ↦ (Rh).endDepth k v.2) p :=
    ((Rh).endDepth_contDiffAt k hp.2).continuousAt.comp continuousAt_snd
  by_cases he : ∃ k, selectedDeepDepth M k - 1 / 4 < (Rh).endDepth k p.2
  · obtain ⟨k, hk⟩ := he
    let q (v : ChordInterval × ℂ) := (v.1, (Rh).chartCoordinate k v.2)
    let C : Set (ChordInterval × Point) := Set.univ ×ˢ endCollar k (selectedDeepDepth M k - 1)
    have hpC : q p ∈ C := ⟨mem_univ _, chartCoordinate_mem_endCollar hp.2 (by linarith)⟩
    have hq : ContinuousAt q p := continuousAt_fst.prodMk
      (((Rh).chartCoordinate_contDiffAt k hp.2).continuousAt.comp continuousAt_snd)
    have hnear : ∀ᶠ v in 𝓝[S] p, selectedDeepDepth M k - 1 / 4 < (Rh).endDepth k v.2 :=
      nhdsWithin_le_nhds ((hdepth k).eventually (Ioi_mem_nhds hk))
    have hqC : q ⁻¹' C ∈ 𝓝[S] p := by
      filter_upwards [hnear, self_mem_nhdsWithin] with v hv hvs
      exact ⟨mem_univ _, chartCoordinate_mem_endCollar hvs.2 (by linarith)⟩
    exact (((continuousOn_scaledEndGauge M k) _ hpC).comp_of_preimage_mem_nhdsWithin
      hq.continuousWithinAt hqC).congr_of_eventuallyEq
      (by filter_upwards [hnear, self_mem_nhdsWithin] with v hv hvs
          exact scaledExcisionGauge_eq_end M v.1 hvs.2 hv)
      (scaledExcisionGauge_eq_end M p.1 hp.2 hk)
  have hl (k : Fin (n + 1)) : (Rh).endDepth k p.2 < selectedDeepDepth M k := by
    linarith [le_of_not_gt (not_exists.mp he k)]
  have hnear : ∀ᶠ v in 𝓝[S] p, ∀ k, ¬ selectedDeepDepth M k < (Rh).endDepth k v.2 :=
    Filter.eventually_all.mpr fun k ↦ nhdsWithin_le_nhds
      (((hdepth k).eventually (Iio_mem_nhds (hl k))).mono fun _ hv ↦ not_lt_of_ge hv.le)
  have hbase := ((contDiffOn_excisionGauge M).continuousOn.comp continuous_snd.continuousOn
    (fun v (hv : v ∈ S) ↦ hv.2)) p hp
  exact hbase.congr_of_eventuallyEq (hnear.mono fun v hv ↦ scaledExcisionGauge_eq_of_no_deep M v.1 hv)
    (scaledExcisionGauge_eq_of_no_deep M p.1 fun k ↦ not_lt_of_ge (hl k).le)

end ScaledPolygon


end JainFirst.Unconditional.Polygon.Index
