module

public import JainFirst.Unconditional.Polygon.Index.PolygonEndRotationCap
public import JainFirst.Unconditional.Polygon.Index.PolygonCappedWinding
public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.CircleParam
import JainFirst.NativeInterface.V2.AffineHarmonicNormalizedCollars
import all JainFirst.Floer.Cards.ClassInvariant3Collars
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Unconditional.Polygon.Caps.InputCapPlanes
import all JainFirst.Unconditional.Polygon.Caps.OutputCapPlanes
import all JainFirst.Unconditional.Polygon.Caps.Excision.GluedLoop

/-! Read the selected excision loop on the original sides and caps. -/

public noncomputable section

open Complex Filter Function Manifold Matrix Metric Set TauCeti WithLp
open scoped BigOperators ContDiff Manifold MatrixGroups Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

namespace JainFirst.Unconditional.Polygon.Index

open JainFirst.DiscSobolev JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Degree JainFirst.Unconditional.Polygon.Caps.Excision
  JainFirst.Unconditional.Polygon.Centre


section ExtendPolygonGauge

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "rk" => Fintype.card Dt
local notation "J₀" => potentialProductStructure Dt
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt
local notation "P" => Dt → UnitSphere
local notation "Iₛ" => sphereProductModel Dt
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Sq" => (ChordInterval × ChordInterval)

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
set_option quotPrecheck false in
local notation "Dₐ" => (selectedGeometry G φ a).polygonData n X d₀.val
set_option quotPrecheck false in
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val
set_option quotPrecheck false in
local notation "Rh" => harmonicAffineEndRadii d₀.val hn
set_option quotPrecheck false in
local notation "Q" => FloerGeometry.expand (selectedGeometry G φ a) n X d₀.val
local notation "B" i:max => FloerGeometry.stripDataAtEnd (Base) X i
local notation "XL" i:max => Fin.cases (X 0) (fun j ↦ X (Fin.castSucc j)) i
local notation "XU" i:max => Fin.cases (X (Fin.last n)) (fun j ↦ X (Fin.succ j)) i
set_option quotPrecheck false in
local notation "hσ" => (sphereProductForm_isSymplectic Dt).isNondegenerate
local notation "Y" => Fibre →L[ℝ] (Fin rk → ℂ)
set_option quotPrecheck false in
local notation "p₀" => u.toFun 0

set_option quotPrecheck false in
local notation "Filled" => FilledPolygon (Q)
  ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)


/-- Up to the actual cap depth, the selected glued loop is the polygon
trace in its excision gauge, including the rotation window. -/
theorem excisionLoop_polygon_of_le_cap (γ : SelectedCapPaths M) {L : ℝ} (cut : ExcisionCut M L)
    {i : Fin (n + 1)} {w : Circle} (hw : (w : ℂ) ∈ d₀.val.side i)
    (hL : ∀ k, (Rh).endDepth k w ≤ L) :
    circlePlanes (excisionLoop M γ cut) w =
      (polygonPlanes M i w).map (excisionGauge M w : Fibre →ₗ[ℝ] (Fin rk → ℂ)) := by
  by_cases h : ∃ k, cut.ρ k ≤ (Rh).endDepth k w
  · obtain ⟨k,hk⟩ := h
    have hwS := side_subset_surface' d₀.val i hw
    rw [excisionLoop_cap M γ cut (Or.inr ⟨hwS,hk⟩)]
    exact (excisionPlanes_agree M γ L hw ((cut.deep k).le.trans hk) (hL k)).symm
  · exact excisionLoop_polygon M γ cut hw fun k ↦ by linarith [lt_of_not_ge (not_exists.mp h k)]

/-- The selected excision trace at either side of the constant neck has
exactly the chord-plane value read from the strip time. -/
theorem excisionLoop_neck_eq_model (γ : SelectedCapPaths M) {L : ℝ} (cut : ExcisionCut M L)
    {i k : Fin (n + 1)} {w : Circle} (hw : (w : ℂ) ∈ d₀.val.side i)
    (hdeep : selectedDeepDepth M k + 1 ≤ (Rh).endDepth k w)
    (hL : (Rh).endDepth k w ≤ L) (b : Bool)
    (hb : ((Rh).chartCoordinate k w).2 = (if b then 1 else 0)) :
    circlePlanes (excisionLoop M γ cut) w =
      ((selectedEndModel M k).c.planes b 0).map (excisionCapGauge M k : Fibre →ₗ[ℝ] (Fin rk → ℂ)) := by
  have hwS := side_subset_surface' d₀.val i hw
  have hp : 0 < (Rh).endDepth k w := by linarith [selectedDeepDepth_pos M k]
  have hL₀ : 0 ≤ L := hp.le.trans hL
  have hAll (j : Fin (n + 1)) : (Rh).endDepth j w ≤ L := by
    by_cases hj : j = k
    · simpa only [hj] using hL
    · exact (endDepth_nonpos_of_ne hj hwS hp).trans hL₀
  have hS : (selectedEndModel M k).start < (Rh).endDepth k w := by
    linarith [selectedDeep_start_add_four_le M k (le_refl (selectedDeepDepth M k + 1))]
  obtain ⟨b',hb',hq⟩ := polygonPlanes_map_endC_eq_model M k hw hS
  have hbb : b' = b := by cases b <;> cases b' <;> simp_all
  subst b'
  rw [excisionLoop_polygon_of_le_cap M γ cut hw hAll, excisionGauge_deep M hwS hdeep]
  let z : ℂ := (w : ℂ)
  let A := (excisionCapGauge M k).toLinearMap
  let C := ((selectedEndModel M k).C ((Rh).chartCoordinate k z)).toLinearMap
  change (polygonPlanes M i z).map (A.comp C) = ((selectedEndModel M k).c.planes b 0).map A
  have hC : (polygonPlanes M i z).map C = (selectedEndModel M k).c.planes b ((Rh).chartCoordinate k z).1 := hq
  rw [Submodule.map_comp, hC]
  cases b <;> rfl


/-- The analytic cap coordinate before and after the collapse reads the
same literal plane in the fixed chord model. -/
theorem geometricCap_mapped_eq_excisionLoop
    (U : Filled) (R : C(closedDisc, Dt → SO₃)) (hR : ∀ w : closedDisc, TiltedTorus.productRotation (R w) p₀ = U.map w) (γ : SelectedCapPaths M) {L : ℝ} (cut : ExcisionCut M L)
    (F : C((ChordInterval ⊕ ChordInterval) × closedDisc, Y))
    (hF : ∀ param i t, F (param,(Q).endBoundary i t) = excisionCapGauge M i ∘L geometricCapReadout M R i t)
    (param : ChordInterval ⊕ ChordInterval) (i : Fin (n + 1)) (r t : ChordInterval) (hr : r ≠ 0)
    (hcap : (r : ℝ) ≤ Real.exp (-L)) (w : Circle)
    (hw : (w : ℂ) = ((Rh).chart i).positivePoint (-Real.log (r : ℝ)) t)
    (hdepth : L ≤ (Rh).endDepth i (w : ℂ)) :
    let t' := collapsedCollarTime (Real.exp (-L)) r t
    ((excisionCapStart M i).map (geometricCapPlaneFrame M R γ i t' : Fibre →ₗ[ℝ] Fibre)).map
      (F (param,(Q).endBoundary i t') : Fibre →ₗ[ℝ] (Fin rk → ℂ)) = circlePlanes (excisionLoop M γ cut) w := by
  let t' := collapsedCollarTime (Real.exp (-L)) r t
  let s := -Real.log (r : ℝ)
  let x := -Real.exp (Real.pi * (L - s)) * Real.cos (Real.pi * (t : ℝ))
  have hL : L ≤ s := by
    have hr' : 0 < (r : ℝ) := lt_of_le_of_ne r.property.1 (fun h ↦ hr (Subtype.ext h.symm))
    have he := Real.log_le_log hr' hcap
    rw [Real.log_exp] at he
    dsimp [s]
    linarith
  have exp_le : Real.exp (Real.pi * (L - s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (sub_nonpos.mpr hL))
  have hx : x ∈ Icc (-1 : ℝ) 1 := by
    have h' : |x| ≤ 1 := by
      rw [show |x| = Real.exp (Real.pi * (L - s)) * |Real.cos (Real.pi * (t : ℝ))| by
        simp [x, abs_mul, abs_of_nonneg (Real.exp_pos _).le]]
      exact (mul_le_mul exp_le (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact abs_le.mp h'
  have ht' : -Real.cos (Real.pi * (t' : ℝ)) = x := by
    rw [show t' = capChordParameter x from collapsedCollarTime_at_cap hr hcap t]
    exact neg_cos_capChordParameter hx
  have hws := ((Rh).chart i).positivePoint_mem_surface
    (neg_nonneg.mpr (Real.log_nonpos r.property.1 r.property.2)) t
  have hws' : (w : ℂ) ∈ d₀.val.surface := hw.symm ▸ hws
  have hρ : cut.ρ i ≤ (Rh).endDepth i w := by linarith [cut.cap i]
  rw [excisionLoop_cap M γ cut (Or.inr ⟨hws',hρ⟩)]
  let w₀ : ℂ := (w : ℂ)
  change ((excisionCapStart M i).map (geometricCapPlaneFrame M R γ i t').toLinearMap).map
    (F (param,(Q).endBoundary i t')).toLinearMap =
      (excisionCapPlanes M γ L i w₀).map (excisionCapGauge M i).toLinearMap
  rw [hF param i t', ← Submodule.map_comp, excisionCapPlanes_eq_map, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro v
  change excisionCapGauge M i
      (geometricCapReadout M R i t' (geometricCapPlaneFrame M R γ i t' v)) =
    excisionCapGauge M i (excisionCapFrame M γ L i w₀ v)
  rw [geometricCapReadout_apply_CapPlaneFrame M U R hR γ i t' v, ht']
  apply congrArg (excisionCapGauge M i)
  have hc := capCoordinate_positivePoint (Rh) i L s t
  have hw₀ : w₀ = ((Rh).chart i).positivePoint s t := hw
  rw [← hw₀] at hc
  change (if i = 0 then outputCapCoordinate (Rh) L w₀
      else inputCapCoordinate (Rh) i L w₀) = x at hc
  cases i using Fin.cases with
  | zero =>
    simp only [↓reduceIte] at hc
    change γ.out.frame x v = (γ.out.frame (outputCapCoordinate (Rh) L w₀)) v
    rw [hc]
  | succ j =>
    simp only [Fin.succ_ne_zero, ↓reduceIte] at hc
    change (γ.inp j).frame x v = ((γ.inp j).frame (inputCapCoordinate (Rh) j.succ L w₀)) v
    rw [hc]


/-- The selected cap is read at the midpoint of the added interval at its
filled analytic puncture. -/
theorem geometricCap_mapped_eq_excisionLoop_at_puncture
    (U : Filled) (R : C(closedDisc, Dt → SO₃)) (hR : ∀ w : closedDisc, TiltedTorus.productRotation (R w) p₀ = U.map w) (γ : SelectedCapPaths M) {L : ℝ}
    (cut : ExcisionCut M L) (F : C((ChordInterval ⊕ ChordInterval) × closedDisc, Y))
    (hF : ∀ param i t, F (param,(Q).endBoundary i t) = excisionCapGauge M i ∘L geometricCapReadout M R i t)
    (param : ChordInterval ⊕ ChordInterval) (i : Fin (n + 1)) (w : Circle)
    (hw : (w : ℂ) = d₀.val.puncture i) :
    let t := capChordParameter 0
    ((excisionCapStart M i).map (geometricCapPlaneFrame M R γ i t).toLinearMap).map
      (F (param,(Q).endBoundary i t)).toLinearMap = circlePlanes (excisionLoop M γ cut) w := by
  let t := capChordParameter 0
  have ht : -Real.cos (Real.pi * (t : ℝ)) = 0 :=
    neg_cos_capChordParameter (x := 0) ⟨neg_nonpos.mpr zero_le_one,zero_le_one⟩
  rw [excisionLoop_cap M γ cut (Or.inl hw)]
  let w₀ : ℂ := (w : ℂ)
  change ((excisionCapStart M i).map (geometricCapPlaneFrame M R γ i t).toLinearMap).map
    (F (param,(Q).endBoundary i t)).toLinearMap =
      (excisionCapPlanes M γ L i w₀).map (excisionCapGauge M i).toLinearMap
  rw [hF param i t, ← Submodule.map_comp, excisionCapPlanes_eq_map, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro v
  change excisionCapGauge M i (geometricCapReadout M R i t (geometricCapPlaneFrame M R γ i t v)) =
    excisionCapGauge M i (excisionCapFrame M γ L i w₀ v)
  rw [geometricCapReadout_apply_CapPlaneFrame M U R hR γ i t v, ht]
  apply congrArg (excisionCapGauge M i)
  have hw₀ : w₀ = d₀.val.puncture i := hw
  cases i using Fin.cases with
  | zero =>
    change γ.out.frame 0 v = γ.out.frame (outputCapCoordinate (Rh) L w₀) v
    rw [hw₀, outputCapCoordinate_outputPuncture]
  | succ j =>
    change (γ.inp j).frame 0 v = (γ.inp j).frame (inputCapCoordinate (Rh) j.succ L w₀) v
    rw [hw₀, inputCapCoordinate]
    change (γ.inp j).frame 0 v = (γ.inp j).frame (Real.exp (Real.pi * L) *
      (((outputHalfPlaneCoordinate d₀.val (d₀.val.puncture j.succ)).re - finiteCoordinate d₀.val j) /
        (Rh).radius j.succ)) v
    rw [outputHalfPlaneCoordinate_finitePuncture, Complex.ofReal_re, sub_self, zero_div, mul_zero]

end ExtendPolygonGauge

end JainFirst.Unconditional.Polygon.Index

#print axioms JainFirst.Unconditional.Polygon.Index.excisionLoop_polygon_of_le_cap
#print axioms JainFirst.Unconditional.Polygon.Index.excisionLoop_neck_eq_model
#print axioms JainFirst.Unconditional.Polygon.Index.geometricCap_mapped_eq_excisionLoop
#print axioms JainFirst.Unconditional.Polygon.Index.geometricCap_mapped_eq_excisionLoop_at_puncture
