module

public import JainFirst.Pairwise.NativeFlattenedEdgeCollar
public import JainFirst.Pairwise.NativeEdgeLiftImmersion
import all TauCeti.Geometry.Symplectic.Manifold.TwoForm
import all TauCeti.Geometry.Symplectic.Manifold.Sphere

@[expose] public section

noncomputable section

open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

abbrev LiftedCollarSpace := TraceBase × ℝ

/-- The nonpolar domain is the actual open preimage of the sphere-height band. -/
def liftedCollarDomain {R : ℝ} (hR : 0 < R) (σ v : ℝ) (ν : ℂ) :
    Opens LiftedCollarSpace :=
  ⟨{p | |p.1.1| < R / 4 ∧ |(complexFlattenedGraph R σ v ν p.1).2.im| < 2}, by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hq : {p : LiftedCollarSpace | |p.1.1| < R / 4} ∈ nhds p :=
      (isOpen_lt ((continuous_abs.comp continuous_fst).comp continuous_fst)
        continuous_const).mem_nhds hp.1
    have hc := (Complex.imCLM.continuous.continuousAt.comp
      ((contDiffAt_complexFlattenedGraph hR σ v ν p.1 hp.1).snd.continuousAt.comp
        continuous_fst.continuousAt)).abs
    exact Filter.inter_mem hq (hc.preimage_mem_nhds (Iio_mem_nhds hp.2))⟩

/-- The scaled angular-height coordinates make the sphere product area equal to
ordinary area in the second complex coordinate. -/
def collarAngularCoordinates (R σ v : ℝ) (ν : ℂ) (p : LiftedCollarSpace) : AngularSpace :=
  ((Real.pi + 2 * (complexFlattenedGraph R σ v ν p.1).2.re,
    (complexFlattenedGraph R σ v ν p.1).2.im / 2), p.2)

def collarAngularDerivative (R σ v : ℝ) (ν : ℂ) (p u : LiftedCollarSpace) : AngularSpace :=
  ((2 * (fderiv ℝ (complexFlattenedGraph R σ v ν) p.1 u.1).2.re,
    (fderiv ℝ (complexFlattenedGraph R σ v ν) p.1 u.1).2.im / 2), u.2)

theorem contDiffAt_collarAngularCoordinates {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) (ν : ℂ) (p : LiftedCollarSpace) (hp : |p.1.1| < R / 4) :
    ContDiffAt ℝ ∞ (collarAngularCoordinates R σ v ν) p := by
  have hw := (contDiffAt_complexFlattenedGraph hR σ v ν p.1 hp).snd.comp p contDiffAt_fst
  have hx := Complex.reCLM.contDiff.contDiffAt.comp p hw
  have hh := Complex.imCLM.contDiff.contDiffAt.comp p hw
  exact (contDiffAt_const.add (contDiffAt_const.mul hx)).prodMk
    (hh.div_const 2) |>.prodMk contDiffAt_snd

theorem collarAngularCoordinates_fderiv {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) (ν : ℂ) (p : LiftedCollarSpace) (hp : |p.1.1| < R / 4)
    (u : LiftedCollarSpace) :
    fderiv ℝ (collarAngularCoordinates R σ v ν) p u =
      collarAngularDerivative R σ v ν p u := by
  have hw := ((contDiffAt_complexFlattenedGraph hR σ v ν p.1 hp).differentiableAt
    (by simp)).hasFDerivAt.snd.comp p hasFDerivAt_fst
  have hx := Complex.reCLM.hasFDerivAt.comp p hw
  have hh := Complex.imCLM.hasFDerivAt.comp p hw
  have hd := (((hx.const_mul 2).const_add Real.pi).prodMk
    (hh.mul_const ((2 : ℝ)⁻¹))).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  change fderiv ℝ (fun x : LiftedCollarSpace =>
    ((Real.pi + 2 * (complexFlattenedGraph R σ v ν x.1).2.re,
      (complexFlattenedGraph R σ v ν x.1).2.im / 2), x.2)) p u = _
  simpa [collarAngularDerivative, div_eq_mul_inv,
    Function.comp_def, mul_comm] using
    congrArg (fun L : LiftedCollarSpace →L[ℝ] AngularSpace => L u) hd.fderiv

def nativeCollarAngularCoordinates {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) (ν : ℂ) (p : liftedCollarDomain hR σ v ν) : angularDomain :=
  ⟨collarAngularCoordinates R σ v ν p, by
    have h := abs_lt.mp p.property.2
    constructor <;> dsimp [collarAngularCoordinates] <;> linarith⟩

theorem contMDiff_nativeCollarAngularCoordinates {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) (ν : ℂ) :
    ContMDiff 𝓘(ℝ, LiftedCollarSpace) 𝓘(ℝ, AngularSpace) ∞
      (nativeCollarAngularCoordinates hR σ v ν) := by
  apply (_root_.ContMDiff.subtypeVal_comp_iff angularDomain _).mp
  intro p
  exact (contDiffAt_collarAngularCoordinates hR σ v ν p p.property.1).contMDiffAt.comp p
    contMDiff_subtype_val.contMDiffAt

theorem nativeCollarAngularCoordinates_derivative {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) (ν : ℂ) (p : liftedCollarDomain hR σ v ν)
    (u : TangentSpace 𝓘(ℝ, LiftedCollarSpace) p) :
    mfderiv 𝓘(ℝ, LiftedCollarSpace) 𝓘(ℝ, AngularSpace)
      (nativeCollarAngularCoordinates hR σ v ν) p u =
      collarAngularDerivative R σ v ν p u := by
  rw [← Manifold.mfderiv_subtype_val_comp_apply u]
  change mfderiv 𝓘(ℝ, LiftedCollarSpace) 𝓘(ℝ, AngularSpace)
    (collarAngularCoordinates R σ v ν ∘ Subtype.val) p u = _
  rw [Manifold.mfderiv_comp_subtype_val_apply]
  change mfderiv 𝓘(ℝ, LiftedCollarSpace) 𝓘(ℝ, AngularSpace)
    (collarAngularCoordinates R σ v ν) (p : LiftedCollarSpace)
      (show LiftedCollarSpace from u) = _
  rw [mfderiv_eq_fderiv]
  exact collarAngularCoordinates_fderiv hR σ v ν p p.property.1 (show LiftedCollarSpace from u)

/-- The flattened collar lifted into the actual complex line and the two native spheres. -/
def nativeLiftedCollar {R : ℝ} (hR : 0 < R) (σ v : ℝ) (ν : ℂ)
    (p : liftedCollarDomain hR σ v ν) : ℂ × (UnitSphere × UnitSphere) :=
  ((complexFlattenedGraph R σ v ν (p : LiftedCollarSpace).1).1,
    nativeAngularLift (nativeCollarAngularCoordinates hR σ v ν p))

theorem contMDiff_nativeLiftedCollar {R : ℝ} (hR : 0 < R) (σ v : ℝ) (ν : ℂ) :
    ContMDiff 𝓘(ℝ, LiftedCollarSpace) (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2))) ∞
      (nativeLiftedCollar hR σ v ν) := by
  have hz : ContMDiff 𝓘(ℝ, LiftedCollarSpace) 𝓘(ℝ, ℂ) ∞
      (fun p : liftedCollarDomain hR σ v ν =>
        (complexFlattenedGraph R σ v ν (p : LiftedCollarSpace).1).1) := by
    intro p
    exact (((contDiffAt_complexFlattenedGraph hR σ v ν
      (p : LiftedCollarSpace).1 p.property.1).fst.comp _ contDiffAt_fst).contMDiffAt.comp p
        contMDiff_subtype_val.contMDiffAt)
  exact hz.prodMk (contMDiff_nativeAngularLift.comp
    (contMDiff_nativeCollarAngularCoordinates hR σ v ν))

/-- The first coordinate derivative of the actual lifted map. -/
theorem nativeLiftedCollar_complex_derivative {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) (ν : ℂ) (p : liftedCollarDomain hR σ v ν)
    (u : TangentSpace 𝓘(ℝ, LiftedCollarSpace) p) :
    mfderiv 𝓘(ℝ, LiftedCollarSpace) 𝓘(ℝ, ℂ)
      (fun p : liftedCollarDomain hR σ v ν =>
        (complexFlattenedGraph R σ v ν (p : LiftedCollarSpace).1).1) p u =
      (fderiv ℝ (complexFlattenedGraph R σ v ν) (p : LiftedCollarSpace).1
        (show LiftedCollarSpace from u).1).1 := by
  change mfderiv 𝓘(ℝ, LiftedCollarSpace) 𝓘(ℝ, ℂ)
    ((fun x : LiftedCollarSpace => (complexFlattenedGraph R σ v ν x.1).1) ∘ Subtype.val) p u = _
  rw [Manifold.mfderiv_comp_subtype_val_apply]
  change mfderiv 𝓘(ℝ, LiftedCollarSpace) 𝓘(ℝ, ℂ)
    ((fun x : TraceBase => (complexFlattenedGraph R σ v ν x).1) ∘ Prod.fst)
      (p : LiftedCollarSpace) (show LiftedCollarSpace from u) = _
  rw [mfderiv_eq_fderiv]
  have hf := (contDiffAt_complexFlattenedGraph hR σ v ν
    (p : LiftedCollarSpace).1 p.property.1).differentiableAt (by simp)
  rw [fderiv_comp _ hf.fst differentiableAt_fst, fderiv.fst hf, fderiv_fst]
  rfl

/-- The native derivative of the actual lifted flattened collar. -/
theorem nativeLiftedCollar_derivative {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) (ν : ℂ) (p : liftedCollarDomain hR σ v ν)
    (u : TangentSpace 𝓘(ℝ, LiftedCollarSpace) p) :
    mfderiv 𝓘(ℝ, LiftedCollarSpace) (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2)))
      (nativeLiftedCollar hR σ v ν) p u =
      (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℂ)) (J := (𝓡 2).prod (𝓡 2))
        (nativeLiftedCollar hR σ v ν p)).symm
        ((fderiv ℝ (complexFlattenedGraph R σ v ν) (p : LiftedCollarSpace).1
          (show LiftedCollarSpace from u).1).1,
         mfderiv 𝓘(ℝ, AngularSpace) ((𝓡 2).prod (𝓡 2)) nativeAngularLift
          (nativeCollarAngularCoordinates hR σ v ν p)
          (collarAngularDerivative R σ v ν p (show LiftedCollarSpace from u))) := by
  have hz := (contMDiff_nativeLiftedCollar hR σ v ν).fst.mdifferentiableAt (x := p) (by simp)
  have hs := (contMDiff_nativeAngularLift.comp
    (contMDiff_nativeCollarAngularCoordinates hR σ v ν)).mdifferentiableAt (x := p) (by simp)
  change mfderiv 𝓘(ℝ, LiftedCollarSpace) (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2)))
    (fun p : liftedCollarDomain hR σ v ν =>
      ((complexFlattenedGraph R σ v ν (p : LiftedCollarSpace).1).1,
        (nativeAngularLift ∘ nativeCollarAngularCoordinates hR σ v ν) p)) p u = _
  erw [mfderiv_prodMk hz hs]
  rw [Manifold.tangentSpaceProdEquiv_symm_apply]
  apply Prod.ext
  · exact nativeLiftedCollar_complex_derivative hR σ v ν p u
  · change mfderiv 𝓘(ℝ, LiftedCollarSpace) ((𝓡 2).prod (𝓡 2))
      (nativeAngularLift ∘ nativeCollarAngularCoordinates hR σ v ν) p u = _
    rw [mfderiv_comp_apply p (contMDiff_nativeAngularLift.mdifferentiableAt (by simp))
      ((contMDiff_nativeCollarAngularCoordinates hR σ v ν).mdifferentiableAt (by simp)),
      nativeCollarAngularCoordinates_derivative]

/-- The actual ambient form in the complex line times two native spheres. -/
abbrev nativeLiftedCollarForm :=
  SmoothTwoForm.prod stdComplexSymplecticForm.constSmooth
    (SmoothTwoForm.prod sphereAreaForm sphereAreaForm)

/-- Exact cancellation for the lifted collar, using native manifold derivatives
and the actual ambient product form. -/
theorem nativeLiftedCollar_area {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) {ν : ℂ} (hν : Complex.normSq ν = 1)
    (p : liftedCollarDomain hR σ v ν)
    (u w : TangentSpace 𝓘(ℝ, LiftedCollarSpace) p) :
    (show ℝ from nativeLiftedCollarForm.eval₂ (nativeLiftedCollar hR σ v ν p)
      (mfderiv 𝓘(ℝ, LiftedCollarSpace) (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2)))
        (nativeLiftedCollar hR σ v ν) p u)
      (mfderiv 𝓘(ℝ, LiftedCollarSpace) (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2)))
        (nativeLiftedCollar hR σ v ν) p w)) = 0 := by
  rw [nativeLiftedCollar_derivative hR, nativeLiftedCollar_derivative hR]
  unfold nativeLiftedCollarForm
  rw [SmoothTwoForm.eval₂_prod, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [SymplecticForm.constSmooth_apply]
  change stdComplexSymplecticForm
      (fderiv ℝ (complexFlattenedGraph R σ v ν) (p : LiftedCollarSpace).1
        (show LiftedCollarSpace from u).1).1
      (fderiv ℝ (complexFlattenedGraph R σ v ν) (p : LiftedCollarSpace).1
        (show LiftedCollarSpace from w).1).1 +
    (show ℝ from (SmoothTwoForm.prod sphereAreaForm sphereAreaForm).eval₂
      (nativeAngularLift (nativeCollarAngularCoordinates hR σ v ν p))
      (mfderiv 𝓘(ℝ, AngularSpace) ((𝓡 2).prod (𝓡 2)) nativeAngularLift
        (nativeCollarAngularCoordinates hR σ v ν p) (collarAngularDerivative R σ v ν p u))
      (mfderiv 𝓘(ℝ, AngularSpace) ((𝓡 2).prod (𝓡 2)) nativeAngularLift
        (nativeCollarAngularCoordinates hR σ v ν p) (collarAngularDerivative R σ v ν p w))) = 0
  erw [nativeAngularLift_mfderiv_area]
  have h := complexFlattenedGraph_area hR σ v hν (p : LiftedCollarSpace).1
    p.property.1 (show LiftedCollarSpace from u).1 (show LiftedCollarSpace from w).1
  simp only [stdComplexSymplecticForm_apply] at h
  simp only [collarAngularDerivative, stdComplexSymplecticForm_apply]
  convert h using 1; ring

/-- The nonpolar lifted collar has no infinitesimal self-intersections. -/
theorem nativeLiftedCollar_mfderiv_injective {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) {ν : ℂ} (hν : ν ≠ 0) (p : liftedCollarDomain hR σ v ν) :
    Function.Injective (mfderiv 𝓘(ℝ, LiftedCollarSpace)
      (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2))) (nativeLiftedCollar hR σ v ν) p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  rw [nativeLiftedCollar_derivative] at hu
  have he := congrArg (Manifold.tangentSpaceProdEquiv
    (I := 𝓘(ℝ, ℂ)) (J := (𝓡 2).prod (𝓡 2)) (nativeLiftedCollar hR σ v ν p)) hu
  simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero] at he
  have hz := congrArg Prod.fst he
  have ha := congrArg Prod.snd he
  have hc : collarAngularDerivative R σ v ν p (show LiftedCollarSpace from u) = 0 := by
    apply nativeAngularLift_mfderiv_injective (nativeCollarAngularCoordinates hR σ v ν p)
    have haz : mfderiv 𝓘(ℝ, AngularSpace) ((𝓡 2).prod (𝓡 2)) nativeAngularLift
        (nativeCollarAngularCoordinates hR σ v ν p)
        (collarAngularDerivative R σ v ν p (show LiftedCollarSpace from u)) = 0 := ha
    exact haz.trans (map_zero (mfderiv 𝓘(ℝ, AngularSpace) ((𝓡 2).prod (𝓡 2))
      nativeAngularLift (nativeCollarAngularCoordinates hR σ v ν p))).symm
  have hx := congrArg (fun x : AngularSpace => x.1.1) hc
  have hh := congrArg (fun x : AngularSpace => x.1.2) hc
  have hb := congrArg (fun x : AngularSpace => x.2) hc
  change 2 * (fderiv ℝ (complexFlattenedGraph R σ v ν) (p : LiftedCollarSpace).1
    (show LiftedCollarSpace from u).1).2.re = 0 at hx
  change (fderiv ℝ (complexFlattenedGraph R σ v ν) (p : LiftedCollarSpace).1
    (show LiftedCollarSpace from u).1).2.im / 2 = 0 at hh
  change (show LiftedCollarSpace from u).2 = 0 at hb
  have hw : (fderiv ℝ (complexFlattenedGraph R σ v ν) (p : LiftedCollarSpace).1
      (show LiftedCollarSpace from u).1).2 = 0 := by
    apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;> linarith
  have hd : fderiv ℝ (complexFlattenedGraph R σ v ν) (p : LiftedCollarSpace).1
      (show LiftedCollarSpace from u).1 = 0 := Prod.ext hz hw
  have hq : (show LiftedCollarSpace from u).1 = 0 := by
    apply complexFlattenedGraph_fderiv_injective hR σ v hν
      (p : LiftedCollarSpace).1 p.property.1
    simpa only [map_zero] using hd
  exact Prod.ext hq hb

theorem nativeLiftedCollarNondegenerate : nativeLiftedCollarForm.IsNondegenerate :=
  (SymplecticForm.isNondegenerate_constSmooth stdComplexSymplecticForm).prod
    (isSymplectic_sphereAreaForm.isNondegenerate.prod isSymplectic_sphereAreaForm.isNondegenerate)

/-- The actual lifted flattened collar is a native Lagrangian immersion. The
angular parameter is deliberately left real here; global embedding requires the
separate circle quotient and the global overlap assembly. -/
theorem nativeLiftedCollar_isLagrangianImmersion {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) {ν : ℂ} (hν : Complex.normSq ν = 1) :
    nativeLiftedCollarNondegenerate.IsLagrangianImmersion 𝓘(ℝ, LiftedCollarSpace)
      (nativeLiftedCollar hR σ v ν) := by
  have hn : ν ≠ 0 := by intro h; simp [h] at hν
  refine ⟨(contMDiff_nativeLiftedCollar hR σ v ν).isImmersion_of_injective_mfderiv
    (by simp) (nativeLiftedCollar_mfderiv_injective hR σ v hn),
    SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mpr
      (fun p u w => nativeLiftedCollar_area hR σ v hν p u w), ?_⟩
  simp [LiftedCollarSpace, TraceBase, Module.finrank_prod, Complex.finrank_real_complex]

end JainFirst.Pairwise.GraphTrace
