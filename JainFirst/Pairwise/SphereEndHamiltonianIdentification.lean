module

public import JainFirst.Pairwise.SphereEndHamiltonianTrajectories
public import JainFirst.Pairwise.NativeCylindricalTraceEnds
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import all JainFirst.Pairwise.PlaneHandleSmoothing

/-!
# Hamiltonian identification of the completed sphere end

The time-one shear sends the actual outgoing sphere to the lift of the
longitude graph. The same set is the time-one image of the antidiagonal
under the opposite rotations. Thus the inverse shear after the rotations
sends the antidiagonal to the actual outgoing sphere.
-/

@[expose] public noncomputable section

open Set Topology Filter TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

set_option backward.isDefEq.respectTransparency false

local notation "N" => (UnitSphere × UnitSphere)
local notation "I₂" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "σedge" => (SmoothTwoForm.prod sphereAreaForm sphereAreaForm)

private theorem circle_exp_pi : Circle.exp Real.pi = -1 := by
  apply Subtype.ext
  simpa only [Circle.coe_exp, Circle.coe_neg, Circle.coe_one] using Complex.exp_pi_mul_I

private theorem circle_exp_two_pi : Circle.exp (2 * Real.pi) = 1 := by
  rw [two_mul, Circle.exp_add, circle_exp_pi]
  simp

/-- The angular chart description agrees exactly with the existing circle lift. -/
theorem edgeAngleMap_sphereEndLiftChart (h : heightDomain) (x θ : ℝ) :
    edgeAngleMap (sphereEndLiftChart h x θ) =
      nativeCircleBundle ((h, Circle.exp (Real.pi + 2 * x)), Circle.exp θ) := by
  change (nativeAnglePoint (sphereEndLiftChart h x θ).1,
    nativeAnglePoint (sphereEndLiftChart h x θ).2) =
    (point h (Circle.exp (Real.pi + 2 * x) * Circle.exp θ), point (negHeight h) (Circle.exp θ))
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change angleVector (θ + (Real.pi + 2 * x), h.val) =
      (point h (Circle.exp (Real.pi + 2 * x) * Circle.exp θ) : Vec3)
    rw [angleVector_eq_point (θ + (Real.pi + 2 * x)) h, Circle.exp_add, mul_comm]
  · exact angleVector_eq_point θ (negHeight h)

private theorem edgeAngleMap_sphereEndLiftChart_pi (h : heightDomain) (θ : ℝ) :
    edgeAngleMap (sphereEndLiftChart h Real.pi θ) =
      edgeAngleMap (sphereEndAntidiagonalChart h θ) := by
  rw [← sphereEndLiftChart_zero, edgeAngleMap_sphereEndLiftChart,
    edgeAngleMap_sphereEndLiftChart, mul_zero, add_zero, Circle.exp_add,
    circle_exp_two_pi, mul_one]

private theorem sphereEndAntidiagonalChart_mem (h : heightDomain) (θ : ℝ) :
    edgeAngleMap (sphereEndAntidiagonalChart h θ) ∈ {p : N | p.1 = -p.2} := by
  rw [← sphereEndLiftChart_zero, edgeAngleMap_sphereEndLiftChart, mul_zero, add_zero]
  apply Subtype.ext
  exact (lift_antidiagonal_iff (h, Circle.exp Real.pi) (Circle.exp θ)).mpr circle_exp_pi

private theorem edgeSphereHeight_abs_le_one (b : UnitSphere) :
    |edgeSphereCoordinate 2 b| ≤ 1 :=
  abs_le_of_sq_le_sq (by
    change ((b : Vec3) 2) ^ 2 ≤ (1 : ℝ) ^ 2
    nlinarith [horizontal_norm_sq b, sq_nonneg ‖horizontal b‖]) zero_le_one

private theorem polarAntidiagonal_hasChart (b : UnitSphere) (hb : |edgeSphereCoordinate 2 b| < 1) :
    ∃ (h : heightDomain) (θ : ℝ), edgeAngleMap (sphereEndAntidiagonalChart h θ) =
        polarAntidiagonal b ∧ h.val = -edgeSphereCoordinate 2 b := by
  let bn : Nonpolar := ⟨b, abs_lt.mp hb⟩
  let h₀ : heightDomain := height bn
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (longitude bn)
  have he : point h₀ (Circle.exp θ) = b := by
    rw [hθ]
    exact congrArg Subtype.val (pointNonpolar_height_longitude bn)
  have hh : negHeight (negHeight h₀) = h₀ := Subtype.ext (neg_neg _)
  refine ⟨negHeight h₀, θ, ?_, rfl⟩
  rw [← sphereEndLiftChart_zero, edgeAngleMap_sphereEndLiftChart, mul_zero, add_zero,
    circle_exp_pi]
  change (point (negHeight h₀) (-1 * Circle.exp θ),
    point (negHeight (negHeight h₀)) (Circle.exp θ)) = (-b, b)
  rw [neg_one_mul, hh]
  refine Prod.ext (Subtype.ext ?_) he
  exact (point_neg h₀ (Circle.exp θ)).trans
    (congrArg (fun p : UnitSphere ↦ -(p : Vec3)) he)

/-- Only the two actual pairs of opposite poles. The larger end caps overlap
with the nonpolar chart, unlike this set. -/
def nativeSphereEndPolePairs : Set N :=
  polarAntidiagonal '' {b : UnitSphere | |edgeSphereCoordinate 2 b| = 1}

private theorem nativeAntidiagonal_eq_range_union :
    {p : N | p.1 = -p.2} = range (fun q : heightDomain × ℝ ↦ edgeAngleMap (sphereEndAntidiagonalChart q.1 q.2)) ∪
      nativeSphereEndPolePairs := by
  ext p
  constructor
  · intro hp
    have he : polarAntidiagonal p.2 = p := Prod.ext hp.symm rfl
    rcases eq_or_lt_of_le (edgeSphereHeight_abs_le_one p.2) with hb | hb
    · exact Or.inr ⟨p.2, hb, he⟩
    · obtain ⟨h, θ, hh, _⟩ := polarAntidiagonal_hasChart p.2 hb
      exact Or.inl ⟨(h, θ), hh.trans he⟩
  · rintro (⟨⟨h, θ⟩, rfl⟩ | ⟨b, _, rfl⟩)
    · exact sphereEndAntidiagonalChart_mem h θ
    · rfl

private theorem edgeHeightDifference_abs_le_two (p : N) : |edgeHeightDifference p| ≤ 2 :=
  (abs_sub _ _).trans (by linarith [edgeSphereHeight_abs_le_one p.1,
    edgeSphereHeight_abs_le_one p.2])

private theorem mvfderiv_heightDifference_polar (b : UnitSphere)
    (hb : |edgeSphereCoordinate 2 b| = 1) :
    mvfderiv I₂ edgeHeightDifference (polarAntidiagonal b) = 0 := by
  let p := polarAntidiagonal b
  have hp : edgeHeightDifference p = -2 * edgeSphereCoordinate 2 b := by
    change -edgeSphereCoordinate 2 b - edgeSphereCoordinate 2 b = _
    ring
  change mvfderiv I₂ edgeHeightDifference p = 0
  rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]
  have hc : (edgeHeightDifference ∘ (extChartAt I₂ p).symm) (extChartAt I₂ p p) =
      edgeHeightDifference p :=
    congrArg edgeHeightDifference ((extChartAt I₂ p).left_inv (mem_extChartAt_source p))
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hb with hb | hb
  · apply IsLocalMin.fderiv_eq_zero
    unfold IsLocalMin IsMinFilter
    filter_upwards with y
    rw [hc, hp, hb]
    have h := (abs_le.mp (edgeHeightDifference_abs_le_two ((extChartAt I₂ p).symm y))).1
    change -2 * (1 : ℝ) ≤ edgeHeightDifference ((extChartAt I₂ p).symm y)
    simpa only [mul_one] using h
  · apply IsLocalMax.fderiv_eq_zero
    unfold IsLocalMax IsMaxFilter
    filter_upwards with y
    rw [hc, hp, hb]
    have h := (abs_le.mp (edgeHeightDifference_abs_le_two ((extChartAt I₂ p).symm y))).2
    change edgeHeightDifference ((extChartAt I₂ p).symm y) ≤ -2 * (-1 : ℝ)
    simpa only [mul_neg_one, neg_neg] using h

/-- The height-difference field, hence the opposite rotation, fixes both pole pairs. -/
theorem nativeSphereEndRotationFlow_poles {R : ℝ} (D : SphereEndShearData R) (t : ℝ)
    {b : UnitSphere} (hb : |edgeSphereCoordinate 2 b| = 1) :
    nativeSphereEndRotationFlow D t (polarAntidiagonal b) = polarAntidiagonal b := by
  apply edgeHamiltonianFlow_eq_self (contMDiff_nativeSphereEndRotationHamiltonian D)
  rw [edgeHamiltonianField, nativeSphereEndRotationHamiltonian_vectorField]
  have hσ : (σedge).IsNondegenerate :=
    (isSymplectic_sphereAreaForm.prod isSymplectic_sphereAreaForm).isNondegenerate
  rw [hσ.hamiltonianVectorField_eq_zero_iff.mpr (mvfderiv_heightDifference_polar b hb), smul_zero]

/-- Every point of the antidiagonal is fixed by the shear, including those
outside either height cutoff and at the poles. -/
theorem nativeSphereEndShearFlow_fixes_antidiagonal {a : ℝ} (ha : 1 < a) (ε t : ℝ)
    {p : N} (hp : p ∈ {p : N | p.1 = -p.2}) : nativeSphereEndShearFlow a ε t p = p := by
  rw [nativeAntidiagonal_eq_range_union] at hp
  rcases hp with ⟨⟨h, θ⟩, rfl⟩ | ⟨b, hb, rfl⟩
  · exact nativeSphereEndShearFlow_antidiagonal ha ε t h θ
  · apply nativeSphereEndShearFlow_polar ha ε t
    change 3 / 4 < |-(edgeSphereCoordinate 2 b)|
    rw [abs_neg, show |edgeSphereCoordinate 2 b| = 1 from hb]
    norm_num

/-- The full fibre of the sheared nonpolar height graph. -/
def nativeSphereEndShearedGraph {R : ℝ} (D : SphereEndShearData R) : Set N :=
  range (fun q : heightDomain × ℝ ↦
    edgeAngleMap (sphereEndLiftChart q.1 (D.longitudeGraph (2 * q.1.val)) q.2))

private theorem nativeSphereEndPolePairs_subset_caps :
    nativeSphereEndPolePairs ⊆ nativePolarEndCaps := by
  rintro p ⟨b, hb, rfl⟩
  refine ⟨b, ?_, rfl⟩
  change 1 / 2 < |edgeSphereCoordinate 2 b|
  rw [show |edgeSphereCoordinate 2 b| = 1 from hb]
  norm_num

private theorem caps_subset_shearedGraph_union {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (D : SphereEndShearData R) :
    nativePolarEndCaps ⊆ nativeSphereEndShearedGraph D ∪ nativeSphereEndPolePairs := by
  rintro p ⟨b, hb, rfl⟩
  rcases eq_or_lt_of_le (edgeSphereHeight_abs_le_one b) with hbp | hbn
  · exact Or.inr ⟨b, hbp, rfl⟩
  · obtain ⟨h, θ, he, hh⟩ := polarAntidiagonal_hasChart b hbn
    have habs : 1 / 2 < |h.val| := by
      rwa [hh, abs_neg]
    refine Or.inl ⟨(h, θ), ?_⟩
    change edgeAngleMap (sphereEndLiftChart h (D.longitudeGraph (2 * h.val)) θ) = polarAntidiagonal b
    by_cases hz : 0 ≤ h.val
    · rw [abs_of_nonneg hz] at habs
      rw [D.longitudeGraph_upper (by linarith) hR hsmall, edgeAngleMap_sphereEndLiftChart_pi]
      exact he
    · rw [abs_of_neg (lt_of_not_ge hz)] at habs
      rw [D.longitudeGraph_lower (by linarith) hR hsmall, sphereEndLiftChart_zero]
      exact he

private theorem nativeSphereEndShearFlow_arcParameter {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) (D : SphereEndShearData R)
    (hscale : D.scale < (D.angularParameter - 1) / 4)
    (d : smoothedSurgeryArcSource) (θ : ℝ) :
    nativeSphereEndShearFlow D.angularParameter D.scale 1
        (nativeCircleBundle (smoothedSurgeryArcParametrization hR hsmall d, Circle.exp θ)) =
      edgeAngleMap (sphereEndLiftChart (sphereEndShearedHeightParameter D d)
        (sphereEndLongitude R d) θ) := by
  let h := (smoothedSurgeryArcParametrization hR hsmall d).1
  let x := sphereEndLongitude R d
  have he : edgeAngleMap (sphereEndLiftChart h x θ) =
      nativeCircleBundle (smoothedSurgeryArcParametrization hR hsmall d, Circle.exp θ) :=
    edgeAngleMap_sphereEndLiftChart h x θ
  rw [← he]
  by_cases hx : x = 0 ∨ x = Real.pi
  · have hs : EdgeShear.shift D.angularParameter x = 0 := by
      rcases hx with hx | hx
      · rw [hx, (EdgeShear.normalization _).2]
      · rw [hx, ← zero_add Real.pi, (EdgeShear.periodic _ 0).2, (EdgeShear.normalization _).2]
    have hh : sphereEndShearedHeightParameter D d = h := by
      apply Subtype.ext
      change (sphereEndHeight R d + D.scale * EdgeShear.shift D.angularParameter x) / 2 =
        sphereEndHeight R d / 2
      rw [hs, mul_zero, add_zero]
    have hchart : edgeAngleMap (sphereEndLiftChart h x θ) =
        edgeAngleMap (sphereEndAntidiagonalChart h θ) := by
      rcases hx with hx | hx
      · rw [hx, sphereEndLiftChart_zero]
      · rw [hx, edgeAngleMap_sphereEndLiftChart_pi]
    rw [hh, hchart]
    exact nativeSphereEndShearFlow_antidiagonal D.parameter_gt_one D.scale 1 h θ
  · exact nativeSphereEndShearFlow_moving hR hsmall D hscale d θ
      (fun h₀ ↦ hx (Or.inl h₀)) (fun hπ ↦ hx (Or.inr hπ))

/-- The first native time-one map sends the actual rounded arc lift onto the
entire sheared longitude graph, including both nonpolar tails. -/
theorem nativeSphereEndShearFlow_image_arc {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (D : SphereEndShearData R) (hscale : D.scale < (D.angularParameter - 1) / 4) :
    nativeSphereEndShearFlow D.angularParameter D.scale 1 '' nativeArcLift (smoothedSurgeryArc R) =
      nativeSphereEndShearedGraph D := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨b, hb, w, rfl⟩ := (mem_nativeArcLift _ _).mp hq
    rw [← range_smoothedSurgeryArcParametrization hR hsmall] at hb
    obtain ⟨d, rfl⟩ := hb
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    rw [nativeSphereEndShearFlow_arcParameter hR hsmall D hscale]
    refine ⟨(sphereEndShearedHeightParameter D d, θ), ?_⟩
    change edgeAngleMap (sphereEndLiftChart (sphereEndShearedHeightParameter D d)
      (D.longitudeGraph (2 * (D.height d / 2))) θ) = _
    rw [show 2 * (D.height d / 2) = D.height d by ring, D.longitudeGraph_height]
  · rintro ⟨⟨h, θ⟩, rfl⟩
    have hH : 2 * h.val ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [h.property.1],
      by linarith [h.property.2]⟩
    obtain ⟨d, hd, _⟩ := sphereEndShearedHeight_unique_parameter D.parameter_gt_one
      D.strictMono_height D.lower_tail D.upper_tail hH
    change D.height d = 2 * h.val at hd
    have hh : sphereEndShearedHeightParameter D d = h := Subtype.ext (by
      change D.height d / 2 = h.val
      rw [hd]
      ring)
    refine ⟨nativeCircleBundle (smoothedSurgeryArcParametrization hR hsmall d, Circle.exp θ), ?_, ?_⟩
    · exact (mem_nativeArcLift _ _).mpr ⟨_, by
        rw [← range_smoothedSurgeryArcParametrization hR hsmall]
        exact ⟨d, rfl⟩, _, rfl⟩
    · change _ = edgeAngleMap (sphereEndLiftChart h (D.longitudeGraph (2 * h.val)) θ)
      rw [nativeSphereEndShearFlow_arcParameter hR hsmall D hscale, hh, ← hd,
        D.longitudeGraph_height]

private theorem image_eq_self_of_fixes {f : N → N} {S : Set N}
    (h : ∀ p ∈ S, f p = p) : f '' S = S := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [h q hq]
  · intro hp
    exact ⟨p, hp, h p hp⟩

/-- Time-one shear of the completed outgoing sphere, not just its nonpolar chart. -/
theorem nativeSphereEndShearFlow_image_outgoing {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (D : SphereEndShearData R) (hscale : D.scale < (D.angularParameter - 1) / 4) :
    nativeSphereEndShearFlow D.angularParameter D.scale 1 '' nativeSmoothedSurgerySphere R =
      nativeSphereEndShearedGraph D ∪ nativeSphereEndPolePairs := by
  rw [nativeSmoothedSurgerySphere, image_union, nativeSphereEndShearFlow_image_arc hR hsmall D hscale]
  have hc : nativeSphereEndShearFlow D.angularParameter D.scale 1 '' nativePolarEndCaps =
      nativePolarEndCaps := by
    apply image_eq_self_of_fixes
    rintro p ⟨b, _, rfl⟩
    exact nativeSphereEndShearFlow_fixes_antidiagonal D.parameter_gt_one D.scale 1 rfl
  rw [hc]
  exact Subset.antisymm
    (union_subset (subset_union_left) (caps_subset_shearedGraph_union hR hsmall D))
    (union_subset (subset_union_left) (nativeSphereEndPolePairs_subset_caps.trans subset_union_right))

/-- Opposite rotations of the native antidiagonal give exactly the same sheared graph
with its two polar points. -/
theorem nativeSphereEndRotationFlow_image_antidiagonal {R : ℝ} (D : SphereEndShearData R) :
    nativeSphereEndRotationFlow D 1 '' {p : N | p.1 = -p.2} =
      nativeSphereEndShearedGraph D ∪ nativeSphereEndPolePairs := by
  rw [nativeAntidiagonal_eq_range_union, image_union]
  have hp : nativeSphereEndRotationFlow D 1 '' nativeSphereEndPolePairs = nativeSphereEndPolePairs := by
    apply image_eq_self_of_fixes
    rintro p ⟨b, hb, rfl⟩
    exact nativeSphereEndRotationFlow_poles D 1 hb
  rw [hp]
  congr 1
  ext p
  constructor
  · rintro ⟨q, ⟨⟨h, θ⟩, rfl⟩, rfl⟩
    rw [nativeSphereEndRotationFlow_antidiagonal, one_mul]
    exact ⟨(h, θ - D.longitudeGraph (2 * h.val)), rfl⟩
  · rintro ⟨⟨h, θ⟩, rfl⟩
    let x := D.longitudeGraph (2 * h.val)
    refine ⟨edgeAngleMap (sphereEndAntidiagonalChart h (θ + x)), ⟨(h, θ + x), rfl⟩, ?_⟩
    rw [nativeSphereEndRotationFlow_antidiagonal, one_mul]
    change edgeAngleMap (sphereEndLiftChart h x (θ + x - x)) =
      edgeAngleMap (sphereEndLiftChart h x θ)
    rw [add_sub_cancel_right]

/-- The explicit composite of the native time-one rotation and the inverse native
time-one cutoff shear takes the antidiagonal onto the actual smoothed sphere. -/
theorem nativeSphereEndHamiltonianIdentification {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) :
    ∃ D : SphereEndShearData R,
      (nativeSphereEndShearFlow D.angularParameter D.scale (-1) ∘
        nativeSphereEndRotationFlow D 1) '' {p : N | p.1 = -p.2} = nativeSmoothedSurgerySphere R := by
  obtain ⟨D, hs⟩ := exists_controlled_sphereEndShearData hR hsmall
  refine ⟨D, ?_⟩
  rw [Function.comp_def, ← image_image (nativeSphereEndShearFlow D.angularParameter D.scale (-1))
    (nativeSphereEndRotationFlow D 1) {p : N | p.1 = -p.2},
    nativeSphereEndRotationFlow_image_antidiagonal D,
    ← nativeSphereEndShearFlow_image_outgoing hR hsmall D hs]
  have hi : LeftInvOn (nativeSphereEndShearFlow D.angularParameter D.scale (-1))
      (nativeSphereEndShearFlow D.angularParameter D.scale 1) (nativeSmoothedSurgerySphere R) :=
    fun p _ ↦ edgeHamiltonianFlow_neg_flow
      (contMDiff_nativeSphereEndShearHamiltonian D.parameter_gt_one D.scale) 1 p
  exact hi.image_image

end JainFirst.Pairwise.GraphTrace
