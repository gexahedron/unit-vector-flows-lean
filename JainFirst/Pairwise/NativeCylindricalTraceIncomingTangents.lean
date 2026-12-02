module

public import JainFirst.Pairwise.NativeCylindricalTraceMaslovCore
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.MFDeriv.Opens
import all JainFirst.Pairwise.NativeCylindricalTraceMaslovCore
import all JainFirst.SphereProductMaslovSections
import all JainFirst.TrineDiscArea

/-!
# The tangent planes on the actual incoming cylinder

A smooth product with two independently parametrized equators maps into the
accepted trace. Its derivative in the trace atlas is onto by dimension and its
actual ambient embedding. It therefore supplies the entire three-dimensional
tangent plane, including the fixed real line in the planar factor.
-/

public noncomputable section

open Bundle Set Topology TopologicalSpace TauCeti CategoryTheory
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "X₃" => (ℂ × (UnitSphere × UnitSphere))
local notation "F₃" => (ℂ × (ℂ × ℂ))
local notation "Iₘ" => ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iᵥ" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Iₜ" => ModelWithCorners.prod (𝓡 1) (𝓡 1)
local notation "Iᵢ" => ModelWithCorners.prod 𝓘(ℝ) Iₜ

/-- The parameter interval on which the incoming handle is exactly a cylinder. -/
@[expose] def cylindricalTraceIncomingTail (R : ℝ) : Opens ℝ := ⟨Ioi (5 * R), isOpen_Ioi⟩

/-- The linear planar coordinate of the incoming torus end. -/
@[expose] def cylindricalTraceIncomingPlanar : ℝ →L[ℝ] ℂ :=
  (-2 * horizontalTraceRotation.im) • Complex.ofRealCLM

/-- On the incoming torus end the planar factor is a fixed real line, with
nonzero constant velocity. -/
theorem cylindricalTraceIncomingPlanar_eq {R : ℝ} (hR : 0 < R)
    (q : cylindricalTraceIncomingTail R) :
    horizontalPlanarArc R (-1) horizontalTraceRotation q.val =
      cylindricalTraceIncomingPlanar q.val := by
  rw [horizontalPlanarArc_incoming_coordinates hR (-1) horizontalTraceRotation_re q.val q.property]
  apply Complex.ext <;> simp [cylindricalTraceIncomingPlanar, Complex.real_smul]
  ring

/-- The actual planar tangent factor is exactly the same real line at every
point of the incoming end. -/
theorem cylindricalTraceIncomingPlanar_tangent_range {R : ℝ}
    (q : cylindricalTraceIncomingTail R) :
    (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ)
      (cylindricalTraceIncomingPlanar ∘
        (Subtype.val : cylindricalTraceIncomingTail R → ℝ)) q).toLinearMap.range =
      Submodule.span ℝ {(1 : ℂ)} := by
  rw [TauCeti.Manifold.range_mfderiv_comp_subtype_val, ContinuousLinearMap.mfderiv_eq]
  change cylindricalTraceIncomingPlanar.toLinearMap.range = _
  let c : ℝ := -2 * horizontalTraceRotation.im
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) horizontalTraceRotation_im_pos.ne'
  ext z
  constructor
  · rintro ⟨r, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨c * r, ?_⟩
    change (c * r) • (1 : ℂ) = c • (r : ℂ)
    rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_mul, mul_one]
  · intro hz
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨r / c, ?_⟩
    change c • ((r / c : ℝ) : ℂ) = r • (1 : ℂ)
    rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr hc]

/-- The round equator with its native stereographic parameter. -/
@[expose] def cylindricalTraceRoundEquator (w : Circle) : UnitSphere :=
  OnePoint.homeomorphSphere ((w : ℂ) : OnePoint ℂ)

private theorem equatorialPoint_eq_round (w : Circle) :
    point (surgeryEquator w).1 w = cylindricalTraceRoundEquator w⁻¹ := by
  apply Subtype.ext
  apply WithLp.ofLp_injective (p := 2)
  change WithLp.ofLp (point (surgeryEquator w).1 w : Vec3) =
    WithLp.ofLp (OnePoint.homeomorphSphere ((w⁻¹ : Circle) : ℂ) : Vec3)
  rw [OnePoint.coe_homeomorphSphere, WithLp.ofLp_toLp, OnePoint.sphereCoords_coe]
  ext i
  fin_cases i <;> norm_num [point, vector, radius, surgeryEquator, Circle.normSq_coe] <;> ring

/-- Independent stereographic equator coordinates on the literal lifted torus. -/
theorem nativeCircleBundle_surgeryEquator_eq_round (u v : Circle) :
    nativeCircleBundle (surgeryEquator u, v) =
      (cylindricalTraceRoundEquator (u * v)⁻¹, cylindricalTraceRoundEquator v⁻¹) := by
  change (point (surgeryEquator u).1 (u * v), point (negHeight (surgeryEquator u).1) v) = _
  rw [show (surgeryEquator u).1 = (surgeryEquator (u * v)).1 from rfl,
    equatorialPoint_eq_round,
    show negHeight (surgeryEquator (u * v)).1 = (surgeryEquator v).1 from
      Subtype.ext (by simp [surgeryEquator]), equatorialPoint_eq_round]

/-- The boundary coordinates specified by the native lift for independent
round equator variables. -/
@[expose] def cylindricalTraceIncomingCircleCoordinates (p : Circle × Circle) : Circle × Circle :=
  (p.1⁻¹ / p.2⁻¹, p.2⁻¹)

/-- These independent coordinates give the same ambient torus point as the
literal incoming pair. -/
theorem cylindricalTraceIncomingCircleCoordinates_eq (p : Circle × Circle) :
    nativeCircleBundle ((surgeryEquator (cylindricalTraceIncomingCircleCoordinates p).1),
      (cylindricalTraceIncomingCircleCoordinates p).2) =
        (cylindricalTraceRoundEquator p.1, cylindricalTraceRoundEquator p.2) := by
  simp [cylindricalTraceIncomingCircleCoordinates, nativeCircleBundle_surgeryEquator_eq_round]

private theorem cylindricalTraceCircle_coe_smooth :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle ↦ (w : ℂ)) := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp [Complex.finrank_real_complex]⟩
  exact contMDiff_coe_sphere (E := ℂ) (n := 1)

private theorem cylindricalTraceOnePoint_coe_hasMFDerivAt (z : ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℂ → OnePoint ℂ) z
      (ContinuousLinearMap.id ℝ ℂ) := by
  have hfun : (fun x : ℂ ↦ ((1 * x : ℂ) : OnePoint ℂ)) = ((↑) : ℂ → OnePoint ℂ) := by simp
  have hd := hasMFDerivAt_affineMul 1 z
  rw [hfun] at hd
  convert hd using 1
  ext v
  change v = v * 1
  exact (mul_one v).symm

private theorem cylindricalTraceOnePoint_coe_smooth :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((↑) : ℂ → OnePoint ℂ) := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    ((OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le (show (∞ : ℕ∞ω) ≤ ω from le_top)

private theorem cylindricalTraceRoundEquator_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ cylindricalTraceRoundEquator := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp [Complex.finrank_real_complex]⟩
  have he : cylindricalTraceRoundEquator = (sphereDiffeomorph : OnePoint ℂ → UnitSphere) ∘
      (((↑) : ℂ → OnePoint ℂ) ∘ fun z : Circle ↦ (z : ℂ)) := by
    funext z
    exact (roundRiemannSphere_apply ((z : ℂ) : OnePoint ℂ)).symm
  have hbase : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle ↦ (w : ℂ)) := by
    refine ⟨cylindricalTraceCircle_coe_smooth.isImmersion_of_injective_mfderiv (by simp) ?_,
      IsEmbedding.subtypeVal⟩
    intro w a b hab
    apply injective_mvfderiv_subtypeVal_sphere w
    exact congrArg (NormedSpace.fromTangentSpace (w : ℂ)) hab
  have hs := cylindricalTraceOnePoint_coe_smooth
  have hcoe : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((↑) : ℂ → OnePoint ℂ) := by
    refine ⟨hs.isImmersion_of_injective_mfderiv (by simp) ?_, (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding⟩
    intro z
    rw [(cylindricalTraceOnePoint_coe_hasMFDerivAt z).mfderiv]
    exact Function.injective_id
  have hmid : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (((↑) : ℂ → OnePoint ℂ) ∘ fun z : Circle ↦ (z : ℂ)) := by
    refine ⟨(hs.comp cylindricalTraceCircle_coe_smooth).isImmersion_of_injective_mfderiv (by simp) ?_,
      hcoe.isEmbedding.comp hbase.isEmbedding⟩
    intro w
    rw [mfderiv_comp w (hs.mdifferentiableAt (by simp))
      (cylindricalTraceCircle_coe_smooth.mdifferentiableAt (by simp))]
    exact (hcoe.isImmersion.mfderiv_injective (by simp) (w : ℂ)).comp
      (hbase.isImmersion.mfderiv_injective (by simp) w)
  rw [he]
  exact sphereDiffeomorph.isSmoothEmbedding_comp (by simp) hmid

/-- The actual independent three-dimensional incoming product parametrization. -/
@[expose] def cylindricalTraceIncomingCylinderAmbient {R : ℝ}
    (p : cylindricalTraceIncomingTail R × (Circle × Circle)) : X₃ :=
  (cylindricalTraceIncomingPlanar p.1.val,
    (cylindricalTraceRoundEquator p.2.1, cylindricalTraceRoundEquator p.2.2))

theorem cylindricalTraceIncomingCylinderAmbient_isSmoothEmbedding {R : ℝ} (hR : 0 < R) :
    Manifold.IsSmoothEmbedding Iᵢ Iₘ ∞
      (cylindricalTraceIncomingCylinderAmbient (R := R)) := by
  have hp : (cylindricalTraceIncomingPlanar ∘ (Subtype.val : cylindricalTraceIncomingTail R → ℝ)) =
      (horizontalPlanarArc R (-1) horizontalTraceRotation ∘ Subtype.val) :=
    funext fun r ↦ (cylindricalTraceIncomingPlanar_eq hR r).symm
  have he : Manifold.IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞
      (cylindricalTraceIncomingPlanar ∘ (Subtype.val : cylindricalTraceIncomingTail R → ℝ)) := by
    rw [hp]
    exact (horizontalPlanarArc_isSmoothEmbedding hR (-1) horizontalTraceRotation_ne_zero).comp_subtypeVal
      (cylindricalTraceIncomingTail R)
  exact he.prodMap (cylindricalTraceRoundEquator_isSmoothEmbedding.prodMap cylindricalTraceRoundEquator_isSmoothEmbedding)

/-- The product parametrization in the same actual trace atlas. -/
def cylindricalTraceIncomingCylinder {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (p : cylindricalTraceIncomingTail R × (Circle × Circle)) : cylindricalTrace hR :=
  ⟨cylindricalTraceIncomingCylinderAmbient p, by
    have h := (traceIncomingCylindricalTorusMap hR hsmall p.1.property
      (cylindricalTraceIncomingCircleCoordinates p.2)).property
    rw [traceIncomingCylindricalTorusMap_val] at h
    change (horizontalPlanarArc R (-1) horizontalTraceRotation p.1.val,
      nativeCircleBundle (surgeryEquator (cylindricalTraceIncomingCircleCoordinates p.2).1,
        (cylindricalTraceIncomingCircleCoordinates p.2).2)) ∈ _ at h
    rw [cylindricalTraceIncomingPlanar_eq hR p.1, cylindricalTraceIncomingCircleCoordinates_eq] at h
    exact h⟩

theorem contMDiff_cylindricalTraceIncomingCylinder {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) :
    letI := cylindricalTraceDeterminantAtlas hR hsmall
    ContMDiff Iᵢ Iᵥ ∞ (cylindricalTraceIncomingCylinder hR hsmall) := by
  let := cylindricalTraceDeterminantAtlas hR hsmall
  exact ((cylindricalTraceDeterminantAtlas_isLagrangian hR hsmall).isSmoothEmbedding.contMDiff_iff_comp).mpr
      (cylindricalTraceIncomingCylinderAmbient_isSmoothEmbedding hR).contMDiff

/-- The derivative of the cylinder reaches the entire tangent of the accepted
trace atlas at each point. -/
theorem cylindricalTraceIncomingCylinder_mfderiv_surjective {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (p : cylindricalTraceIncomingTail R × (Circle × Circle)) :
    letI := cylindricalTraceDeterminantAtlas hR hsmall
    Function.Surjective (mfderiv Iᵢ Iᵥ (cylindricalTraceIncomingCylinder hR hsmall) p) := by
  let := cylindricalTraceDeterminantAtlas hR hsmall
  let := cylindricalTraceDeterminantAtlas_isManifold hR hsmall
  have hcomp : (Subtype.val : cylindricalTrace hR → X₃) ∘
      cylindricalTraceIncomingCylinder hR hsmall = cylindricalTraceIncomingCylinderAmbient := rfl
  have hderiv := mfderiv_comp p
    ((contMDiff_cylindricalTraceDeterminant_inclusion hR hsmall).mdifferentiableAt (by simp))
    ((contMDiff_cylindricalTraceIncomingCylinder hR hsmall).mdifferentiableAt (by simp))
  rw [hcomp] at hderiv
  have hi : Function.Injective
      (mfderiv Iᵢ Iᵥ (cylindricalTraceIncomingCylinder hR hsmall) p) := by
    apply Function.Injective.of_comp
      (f := mfderiv Iᵥ Iₘ (Subtype.val : cylindricalTrace hR → X₃)
        (cylindricalTraceIncomingCylinder hR hsmall p))
    rw [← ContinuousLinearMap.coe_comp, ← hderiv]
    exact (cylindricalTraceIncomingCylinderAmbient_isSmoothEmbedding hR).isImmersion.mfderiv_injective (by simp) p
  have hdim : Module.finrank ℝ (TangentSpace Iᵢ p) =
      Module.finrank ℝ (TangentSpace Iᵥ (cylindricalTraceIncomingCylinder hR hsmall p)) := by
    change Module.finrank ℝ (ℝ × (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) =
      Module.finrank ℝ ((ℝ × ℝ) × ℝ)
    simp [Module.finrank_prod]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi

/-- The tangent to the unit circle in its complex coordinate. -/
@[expose] def cylindricalTraceRoundEquatorLine (w : Circle) : Submodule ℝ ℂ := ℝ ∙ (Complex.I * (w : ℂ))

/-- The real derivative of the circle embedding has the stated tangent image. -/
theorem traceRange_mfderiv_circleVal (w : Circle) :
    (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun c : Circle ↦ (c : ℂ)) w).toLinearMap.range =
      cylindricalTraceRoundEquatorLine w := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp [Complex.finrank_real_complex]⟩
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 (fun c : Circle ↦ (c : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  have hd := hcoe.mdifferentiableAt one_ne_zero (x := Circle.exp t)
  have h := toSpanSingleton_deriv_comp_circleExp
    (f := fun c : Circle ↦ (c : ℂ)) hd
  have h' := congrArg (fun A : ℝ →L[ℝ] ℂ ↦ A.toLinearMap.range) h
  change (LinearMap.toSpanSingleton ℝ ℂ _).range =
    ((mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun c : Circle ↦ (c : ℂ)) (Circle.exp t)).toLinearMap.comp
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t).toLinearMap).range at h'
  have htop : (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t).toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.2 (surjective_mfderiv_circleExp t)
  rw [LinearMap.range_comp_of_range_eq_top _ htop] at h'
  have hvel : deriv ((fun c : Circle ↦ (c : ℂ)) ∘ Circle.exp) t = Complex.I * (Circle.exp t : ℂ) :=
    (hasDerivAt_coe_circleExp t).deriv
  rw [hvel] at h'
  exact h'.symm.trans (LinearMap.range_toSpanSingleton _)

/-- Reading an independent equator in the preferred complex tangent chart. -/
theorem cylindricalTraceRoundEquator_tangent (w : Circle) :
    (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun u : Circle ↦ ((u : ℂ) : OnePoint ℂ)) w).toLinearMap.range =
      cylindricalTraceRoundEquatorLine w := by
  have hd := cylindricalTraceOnePoint_coe_hasMFDerivAt (w : ℂ)
  change (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (((↑) : ℂ → OnePoint ℂ) ∘
    (fun u : Circle ↦ (u : ℂ))) w).toLinearMap.range = _
  have hcomp := mfderiv_comp w hd.mdifferentiableAt
    (cylindricalTraceCircle_coe_smooth.mdifferentiableAt (by simp))
  rw [hd.mfderiv] at hcomp
  rw [hcomp]
  exact traceRange_mfderiv_circleVal w

/-- The actual incoming tangent split in the preferred product complex chart. -/
theorem cylindricalTraceIncomingComplexTangent_split {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (p : cylindricalTraceIncomingTail R × (Circle × Circle)) :
    cylindricalTraceComplexTangentPlane hR hsmall
        (cylindricalTraceIncomingCylinder hR hsmall p) =
      (Submodule.span ℝ {(1 : ℂ)}).prod
        ((cylindricalTraceRoundEquatorLine p.2.1).prod (cylindricalTraceRoundEquatorLine p.2.2)) := by
  let := cylindricalTraceDeterminantAtlas hR hsmall
  let e (x : cylindricalTrace hR) := cylindricalTraceRiemannCoordinates x.val
  have he := contMDiff_cylindricalTraceRiemannEmbedding hR hsmall
  have hi := contMDiff_cylindricalTraceIncomingCylinder hR hsmall
  have hcomp := mfderiv_comp p (he.mdifferentiableAt (by simp))
    (hi.mdifferentiableAt (by simp))
  have hsurj := cylindricalTraceIncomingCylinder_mfderiv_surjective hR hsmall p
  have hfull :
      (mfderiv Iᵢ 𝓘(ℝ, F₃) (e ∘ cylindricalTraceIncomingCylinder hR hsmall) p).toLinearMap.range =
        cylindricalTraceComplexTangentPlane hR hsmall
          (cylindricalTraceIncomingCylinder hR hsmall p) := by
    rw [hcomp]
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)
  rw [← hfull]
  let g : Circle → OnePoint ℂ := fun u ↦ ((u : ℂ) : OnePoint ℂ)
  have hg : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ g :=
    cylindricalTraceOnePoint_coe_smooth.comp cylindricalTraceCircle_coe_smooth
  have hfun : e ∘ cylindricalTraceIncomingCylinder hR hsmall =
      Prod.map (cylindricalTraceIncomingPlanar ∘
        (Subtype.val : cylindricalTraceIncomingTail R → ℝ)) (Prod.map g g) := by
    funext r
    simp only [Function.comp_apply, e, cylindricalTraceRiemannCoordinates_apply,
      cylindricalTraceIncomingCylinder, cylindricalTraceIncomingCylinderAmbient,
      antidiagonalRiemannCoordinates_apply]
    change (_, OnePoint.homeomorphSphere.symm (OnePoint.homeomorphSphere ((r.2.1 : ℂ) : OnePoint ℂ)),
      OnePoint.homeomorphSphere.symm (OnePoint.homeomorphSphere ((r.2.2 : ℂ) : OnePoint ℂ))) = _
    simp only [Homeomorph.symm_apply_apply]
    rfl
  have hp : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞
      (cylindricalTraceIncomingPlanar ∘
        (Subtype.val : cylindricalTraceIncomingTail R → ℝ)) :=
    cylindricalTraceIncomingPlanar.contDiff.contMDiff.comp contMDiff_subtype_val
  rw [hfun, modelWithCornersSelf_prod (E := ℂ) (F := ℂ × ℂ),
    modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
  rw [mfderiv_prodMap (hp.mdifferentiableAt (by simp))
    ((hg.prodMap hg).mdifferentiableAt (by simp)),
    mfderiv_prodMap (hg.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))]
  change ((mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (cylindricalTraceIncomingPlanar ∘
        (Subtype.val : cylindricalTraceIncomingTail R → ℝ)) p.1).toLinearMap.prodMap
      ((mfderiv (𝓡 1) 𝓘(ℝ, ℂ) g p.2.1).toLinearMap.prodMap
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) g p.2.2).toLinearMap)).range = _
  rw [LinearMap.range_prodMap, LinearMap.range_prodMap,
    cylindricalTraceIncomingPlanar_tangent_range, cylindricalTraceRoundEquator_tangent,
    cylindricalTraceRoundEquator_tangent]

end JainFirst.Pairwise.GraphTrace
