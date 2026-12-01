module

public import JainFirst.Pairwise.NativeCircleLift
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

/-- The actual reduced longitude chart: the graph collar, the nonpolar height
band, and one injective interval for the reduced circle coordinate. -/
def circleCollarDomain {R : ℝ} (hR : 0 < R) (σ v : ℝ) (ν : ℂ) : Opens TraceBase :=
  ⟨{p | |p.1| < R / 4 ∧ |(complexFlattenedGraph R σ v ν p).2.im| < 2 ∧
      |(complexFlattenedGraph R σ v ν p).2.re| < Real.pi / 2}, by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hq : {p : TraceBase | |p.1| < R / 4} ∈ nhds p :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds hp.1
    have hc := (contDiffAt_complexFlattenedGraph hR σ v ν p hp.1).snd.continuousAt
    have hh := (Complex.imCLM.continuous.continuousAt.comp hc).abs
    have hx := (Complex.reCLM.continuous.continuousAt.comp hc).abs
    exact Filter.inter_mem hq (Filter.inter_mem
      (hh.preimage_mem_nhds (Iio_mem_nhds hp.2.1))
      (hx.preimage_mem_nhds (Iio_mem_nhds hp.2.2)))⟩

/-- Inclusion into the already constructed flattened collar. -/
def circleCollarInclusion {R : ℝ} (hR : 0 < R) (σ v : ℝ) (ν : ℂ)
    (p : circleCollarDomain hR σ v ν) : graphCollarDomain R := ⟨p, p.property.1⟩

theorem circleCollarInclusion_isEmbedding {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) (ν : ℂ) : Topology.IsEmbedding (circleCollarInclusion hR σ v ν) :=
  Topology.IsEmbedding.subtypeVal.of_comp_iff.mp Topology.IsEmbedding.subtypeVal

theorem continuous_circleCollarGraph {R : ℝ} (hR : 0 < R) (σ v : ℝ) (ν : ℂ) :
    Continuous (fun p : circleCollarDomain hR σ v ν => complexFlattenedGraph R σ v ν p) :=
  (contMDiff_nativeFlattenedCollar hR σ v ν).continuous.comp
    (circleCollarInclusion_isEmbedding hR σ v ν).continuous

/-- Coordinates before exponentiating the reduced angle. -/
def circleCollarCoordinates {R : ℝ} (hR : 0 < R) (σ v : ℝ) (ν : ℂ)
    (p : circleCollarDomain hR σ v ν) : ℂ × (Height × Ioo (0 : ℝ) (2 * Real.pi)) :=
  ((complexFlattenedGraph R σ v ν p).1,
    (⟨(complexFlattenedGraph R σ v ν p).2.im / 2, by
      have h := abs_lt.mp p.property.2.1
      constructor <;> linarith⟩,
     ⟨Real.pi + 2 * (complexFlattenedGraph R σ v ν p).2.re, by
      have h := abs_lt.mp p.property.2.2
      constructor <;> linarith⟩))

theorem continuous_circleCollarCoordinates {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) (ν : ℂ) : Continuous (circleCollarCoordinates hR σ v ν) := by
  have hc := continuous_circleCollarGraph hR σ v ν
  exact hc.fst.prodMk (((Complex.continuous_im.comp hc.snd).div_const 2).subtype_mk _ |>.prodMk
    ((continuous_const.add (continuous_const.mul (Complex.continuous_re.comp hc.snd))).subtype_mk _))

/-- The reduced graph is embedded before exponentiation, by explicit continuous
recovery of its second complex coordinate. -/
theorem circleCollarCoordinates_isEmbedding {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) {ν : ℂ} (hν : ν ≠ 0) :
    Topology.IsEmbedding (circleCollarCoordinates hR σ v ν) := by
  let recover : ℂ × (Height × Ioo (0 : ℝ) (2 * Real.pi)) → ℂ × ℂ := fun z =>
    (z.1, ((((z.2.2 : ℝ) - Real.pi) / 2 : ℝ) : ℂ) +
      ((2 * (z.2.1 : ℝ) : ℝ) : ℂ) * Complex.I)
  have hr : Continuous recover := by
    dsimp only [recover]
    fun_prop
  have he : recover ∘ circleCollarCoordinates hR σ v ν =
      nativeFlattenedCollar R σ v ν ∘ circleCollarInclusion hR σ v ν := by
    funext p
    dsimp only [Function.comp_apply, recover, circleCollarCoordinates,
      circleCollarInclusion, nativeFlattenedCollar]
    apply Prod.ext
    · rfl
    · apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  exact Topology.IsEmbedding.of_comp (continuous_circleCollarCoordinates hR σ v ν) hr
    (he ▸ (nativeFlattenedCollar_isEmbedding hR σ v hν).comp
      (circleCollarInclusion_isEmbedding hR σ v ν))

/-- Exponentiation is an embedding on the actual reduced-angle chart. -/
theorem circleExp_interval_isOpenEmbedding :
    Topology.IsOpenEmbedding (fun t : Ioo (0 : ℝ) (2 * Real.pi) => Circle.exp t) := by
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (Circle.exp.continuous.comp continuous_subtype_val)
  · intro s t h
    apply Subtype.ext
    exact (Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by linarith))
      ⟨s.property.1.le, s.property.2⟩ ⟨t.property.1.le, t.property.2⟩ h
  · exact isLocalHomeomorph_circleExp.isOpenMap.comp isOpen_Ioo.isOpenMap_subtype_val

/-- The reduced embedded collar in the complex line times the actual annulus. -/
def reducedCircleCollar {R : ℝ} (hR : 0 < R) (σ v : ℝ) (ν : ℂ)
    (p : circleCollarDomain hR σ v ν) : ℂ × Base :=
  ((circleCollarCoordinates hR σ v ν p).1,
   ((circleCollarCoordinates hR σ v ν p).2.1,
     Circle.exp (circleCollarCoordinates hR σ v ν p).2.2))

theorem reducedCircleCollar_isEmbedding {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) {ν : ℂ} (hν : ν ≠ 0) :
    Topology.IsEmbedding (reducedCircleCollar hR σ v ν) :=
  (Topology.IsEmbedding.id.prodMap (Topology.IsEmbedding.id.prodMap
    circleExp_interval_isOpenEmbedding.isEmbedding)).comp
      (circleCollarCoordinates_isEmbedding hR σ v hν)

/-- The flattened collar with its genuine circle fibre, inside the native
complex line and the native product of two spheres. -/
def nativeCircleCollar {R : ℝ} (hR : 0 < R) (σ v : ℝ) (ν : ℂ)
    (p : circleCollarDomain hR σ v ν × Circle) : ℂ × (UnitSphere × UnitSphere) :=
  ((reducedCircleCollar hR σ v ν p.1).1,
    (lift (reducedCircleCollar hR σ v ν p.1).2 p.2).val)

theorem nativeCircleCollar_isEmbedding {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) {ν : ℂ} (hν : ν ≠ 0) :
    Topology.IsEmbedding (nativeCircleCollar hR σ v ν) :=
  (Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal).comp
    ((Topology.IsEmbedding.id.prodMap bundleHomeomorph.isEmbedding).comp
      ((Homeomorph.prodAssoc ℂ Base Circle).isEmbedding.comp
        ((reducedCircleCollar_isEmbedding hR σ v hν).prodMap Topology.IsEmbedding.id)))

/-- The identity on a product of vector spaces, with the two standard models. -/
def collarProductDiffeomorph : (TraceBase × ℝ) ≃ₘ⟮𝓘(ℝ, TraceBase).prod 𝓘(ℝ),
    𝓘(ℝ, LiftedCollarSpace)⟯ LiftedCollarSpace where
  toEquiv := Equiv.refl _
  contMDiff_toFun := contMDiff_fst.prodMk_space contMDiff_snd
  contMDiff_invFun := contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff

/-- The real angular parametrization is the actual open inclusion into the
previous native lifted collar domain. -/
def circleCollarRealInclusion {R : ℝ} (hR : 0 < R) (σ v : ℝ) (ν : ℂ)
    (p : circleCollarDomain hR σ v ν × ℝ) : liftedCollarDomain hR σ v ν :=
  ⟨((p.1 : TraceBase), p.2), p.1.property.1, p.1.property.2.1⟩

theorem circleCollarRealInclusion_raw_isLocalDiffeomorph {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) (ν : ℂ) :
    IsLocalDiffeomorph (𝓘(ℝ, TraceBase).prod 𝓘(ℝ)) 𝓘(ℝ, LiftedCollarSpace) ∞
      ((Subtype.val : liftedCollarDomain hR σ v ν → LiftedCollarSpace) ∘
        circleCollarRealInclusion hR σ v ν) := by
  have hi := (isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, TraceBase))
    (n := ∞) (U := circleCollarDomain hR σ v ν)).prodMap
      (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph
  intro p
  exact (hi p).comp 𝓘(ℝ, LiftedCollarSpace) LiftedCollarSpace
    (collarProductDiffeomorph.isLocalDiffeomorph _)

theorem contMDiff_circleCollarRealInclusion {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) (ν : ℂ) :
    ContMDiff (𝓘(ℝ, TraceBase).prod 𝓘(ℝ)) 𝓘(ℝ, LiftedCollarSpace) ∞
      (circleCollarRealInclusion hR σ v ν) :=
  (_root_.ContMDiff.subtypeVal_comp_iff (liftedCollarDomain hR σ v ν) _).mp
    (circleCollarRealInclusion_raw_isLocalDiffeomorph hR σ v ν).contMDiff

theorem circleCollarRealInclusion_mfderiv_injective {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) (ν : ℂ) (p : circleCollarDomain hR σ v ν × ℝ) :
    Function.Injective (mfderiv (𝓘(ℝ, TraceBase).prod 𝓘(ℝ)) 𝓘(ℝ, LiftedCollarSpace)
      (circleCollarRealInclusion hR σ v ν) p) := by
  intro u w he
  apply ((circleCollarRealInclusion_raw_isLocalDiffeomorph hR σ v ν p).mfderivToContinuousLinearEquiv
    (by simp)).injective
  change mfderiv _ _ (Subtype.val ∘ circleCollarRealInclusion hR σ v ν) p u =
    mfderiv _ _ (Subtype.val ∘ circleCollarRealInclusion hR σ v ν) p w
  rw [mfderiv_comp_apply p (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
    ((contMDiff_circleCollarRealInclusion hR σ v ν).mdifferentiableAt (by simp)),
    mfderiv_comp_apply p (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
    ((contMDiff_circleCollarRealInclusion hR σ v ν).mdifferentiableAt (by simp))]
  exact congrArg (mfderiv 𝓘(ℝ, LiftedCollarSpace) 𝓘(ℝ, LiftedCollarSpace)
    (Subtype.val : liftedCollarDomain hR σ v ν → LiftedCollarSpace)
    (circleCollarRealInclusion hR σ v ν p)) he

/-- The standard surjective smooth covering of the circle-fibre collar. -/
def circleCollarCover {R : ℝ} (hR : 0 < R) (σ v : ℝ) (ν : ℂ) :
    circleCollarDomain hR σ v ν × ℝ → circleCollarDomain hR σ v ν × Circle :=
  Prod.map id Circle.exp

theorem circleCollarCover_isLocalDiffeomorph {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) (ν : ℂ) :
    IsLocalDiffeomorph (𝓘(ℝ, TraceBase).prod 𝓘(ℝ)) (𝓘(ℝ, TraceBase).prod (𝓡 1)) ∞
      (circleCollarCover hR σ v ν) :=
  (Diffeomorph.refl 𝓘(ℝ, TraceBase) (circleCollarDomain hR σ v ν) ∞).isLocalDiffeomorph.prodMap
    circleExp_isLocalDiffeomorph

theorem circleCollarCover_surjective {R : ℝ} (hR : 0 < R) (σ v : ℝ) (ν : ℂ) :
    Function.Surjective (circleCollarCover hR σ v ν) :=
  Function.surjective_id.prodMap Circle.exp_surjective

/-- Equality of the actual maps, not an identification of formal tangent data. -/
theorem nativeCircleCollar_comp_cover {R : ℝ} (hR : 0 < R) (σ v : ℝ) (ν : ℂ) :
    nativeCircleCollar hR σ v ν ∘ circleCollarCover hR σ v ν =
      nativeLiftedCollar hR σ v ν ∘ circleCollarRealInclusion hR σ v ν := by
  funext p
  apply Prod.ext
  · rfl
  · exact (nativeAngularLift_eq_circleLift
      (nativeCollarAngularCoordinates hR σ v ν (circleCollarRealInclusion hR σ v ν p))).symm

theorem contMDiff_nativeCircleCollar {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) (ν : ℂ) :
    ContMDiff (𝓘(ℝ, TraceBase).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2))) ∞
      (nativeCircleCollar hR σ v ν) := by
  apply ((circleCollarCover_isLocalDiffeomorph hR σ v ν).contMDiff_comp_iff
    (circleCollarCover_surjective hR σ v ν) le_rfl).mp
  rw [nativeCircleCollar_comp_cover]
  exact (contMDiff_nativeLiftedCollar hR σ v ν).comp
    (contMDiff_circleCollarRealInclusion hR σ v ν)

theorem nativeCircleCollar_comp_cover_mfderiv_injective {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) {ν : ℂ} (hν : ν ≠ 0) (p : circleCollarDomain hR σ v ν × ℝ) :
    Function.Injective (mfderiv (𝓘(ℝ, TraceBase).prod 𝓘(ℝ))
      (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2)))
      (nativeCircleCollar hR σ v ν ∘ circleCollarCover hR σ v ν) p) := by
  rw [nativeCircleCollar_comp_cover, mfderiv_comp p
    ((contMDiff_nativeLiftedCollar hR σ v ν).mdifferentiableAt (by simp))
    ((contMDiff_circleCollarRealInclusion hR σ v ν).mdifferentiableAt (by simp))]
  exact (nativeLiftedCollar_mfderiv_injective hR σ v hν _).comp
    (circleCollarRealInclusion_mfderiv_injective hR σ v ν p)

/-- Exact vanishing of the native ambient form after the actual circle covering. -/
theorem nativeCircleCollar_comp_cover_area {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) {ν : ℂ} (hν : Complex.normSq ν = 1)
    (p : circleCollarDomain hR σ v ν × ℝ)
    (u w : TangentSpace (𝓘(ℝ, TraceBase).prod 𝓘(ℝ)) p) :
    (show ℝ from nativeLiftedCollarForm.eval₂
      ((nativeCircleCollar hR σ v ν ∘ circleCollarCover hR σ v ν) p)
      (mfderiv (𝓘(ℝ, TraceBase).prod 𝓘(ℝ)) (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2)))
        (nativeCircleCollar hR σ v ν ∘ circleCollarCover hR σ v ν) p u)
      (mfderiv (𝓘(ℝ, TraceBase).prod 𝓘(ℝ)) (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2)))
        (nativeCircleCollar hR σ v ν ∘ circleCollarCover hR σ v ν) p w)) = 0 := by
  rw [nativeCircleCollar_comp_cover]
  rw [mfderiv_comp_apply p
    ((contMDiff_nativeLiftedCollar hR σ v ν).mdifferentiableAt (by simp))
    ((contMDiff_circleCollarRealInclusion hR σ v ν).mdifferentiableAt (by simp)),
    mfderiv_comp_apply p
    ((contMDiff_nativeLiftedCollar hR σ v ν).mdifferentiableAt (by simp))
    ((contMDiff_circleCollarRealInclusion hR σ v ν).mdifferentiableAt (by simp))]
  exact nativeLiftedCollar_area hR σ v hν (circleCollarRealInclusion hR σ v ν p) _ _

/-- The descended native map is an immersion; the real angle cover has
invertible derivative, so the existing real-angle derivative detects every tangent vector. -/
theorem nativeCircleCollar_mfderiv_injective {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) {ν : ℂ} (hν : ν ≠ 0) (p : circleCollarDomain hR σ v ν × Circle) :
    Function.Injective (mfderiv (𝓘(ℝ, TraceBase).prod (𝓡 1))
      (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2))) (nativeCircleCollar hR σ v ν) p) := by
  obtain ⟨a, rfl⟩ := circleCollarCover_surjective hR σ v ν p
  let d := (circleCollarCover_isLocalDiffeomorph hR σ v ν a).mfderivToContinuousLinearEquiv
    (by simp)
  intro u w he
  obtain ⟨u', rfl⟩ := d.surjective u
  obtain ⟨w', rfl⟩ := d.surjective w
  apply congrArg d
  apply nativeCircleCollar_comp_cover_mfderiv_injective hR σ v hν a
  rw [mfderiv_comp_apply a
    ((contMDiff_nativeCircleCollar hR σ v ν).mdifferentiableAt (by simp))
    ((circleCollarCover_isLocalDiffeomorph hR σ v ν).mdifferentiable (by simp) a),
    mfderiv_comp_apply a
    ((contMDiff_nativeCircleCollar hR σ v ν).mdifferentiableAt (by simp))
    ((circleCollarCover_isLocalDiffeomorph hR σ v ν).mdifferentiable (by simp) a)]
  exact he

/-- The actual native ambient form vanishes on the genuine circle-fibre collar. -/
theorem nativeCircleCollar_area {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) {ν : ℂ} (hν : Complex.normSq ν = 1)
    (p : circleCollarDomain hR σ v ν × Circle)
    (u w : TangentSpace (𝓘(ℝ, TraceBase).prod (𝓡 1)) p) :
    (show ℝ from nativeLiftedCollarForm.eval₂ (nativeCircleCollar hR σ v ν p)
      (mfderiv (𝓘(ℝ, TraceBase).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2)))
        (nativeCircleCollar hR σ v ν) p u)
      (mfderiv (𝓘(ℝ, TraceBase).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2)))
        (nativeCircleCollar hR σ v ν) p w)) = 0 := by
  obtain ⟨a, rfl⟩ := circleCollarCover_surjective hR σ v ν p
  let d := (circleCollarCover_isLocalDiffeomorph hR σ v ν a).mfderivToContinuousLinearEquiv
    (by simp)
  obtain ⟨u', rfl⟩ := d.surjective u
  obtain ⟨w', rfl⟩ := d.surjective w
  have h := nativeCircleCollar_comp_cover_area hR σ v hν a u' w'
  rw [mfderiv_comp_apply a
    ((contMDiff_nativeCircleCollar hR σ v ν).mdifferentiableAt (by simp))
    ((circleCollarCover_isLocalDiffeomorph hR σ v ν).mdifferentiable (by simp) a),
    mfderiv_comp_apply a
    ((contMDiff_nativeCircleCollar hR σ v ν).mdifferentiableAt (by simp))
    ((circleCollarCover_isLocalDiffeomorph hR σ v ν).mdifferentiable (by simp) a)] at h
  exact h

/-- The actual circle quotient of the flattened collar is a native Lagrangian
embedding. The domain is the genuine product with Circle, not a real angular cover. -/
theorem nativeCircleCollar_isLagrangianEmbedding {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) {ν : ℂ} (hν : Complex.normSq ν = 1) :
    nativeLiftedCollarNondegenerate.IsLagrangianEmbedding
      (𝓘(ℝ, TraceBase).prod (𝓡 1)) (nativeCircleCollar hR σ v ν) := by
  have hn : ν ≠ 0 := by intro h; simp [h] at hν
  have hiso : nativeLiftedCollarNondegenerate.IsIsotropicMap
      (𝓘(ℝ, TraceBase).prod (𝓡 1)) (nativeCircleCollar hR σ v ν) :=
    SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mpr
      (fun p u w => nativeCircleCollar_area hR σ v hν p u w)
  apply hiso.isLagrangianEmbedding_of_finrank
    ⟨(contMDiff_nativeCircleCollar hR σ v ν).isImmersion_of_injective_mfderiv
      (by simp) (nativeCircleCollar_mfderiv_injective hR σ v hn),
      nativeCircleCollar_isEmbedding hR σ v hn⟩
  simp [TraceBase, Module.finrank_prod, Complex.finrank_real_complex]

end JainFirst.Pairwise.GraphTrace
