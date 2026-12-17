module

public import JainFirst.Pairwise.HamiltonianImageStripData
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import TauCeti.Geometry.Manifold.DifferentialForm.Flow.TimeDependent
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import all JainFirst.Pairwise.HamiltonianImageStripData
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Moving the upper brane by a second Hamiltonian flow

Let A generate the desired ambient isotopy. At time t, move the original
datum P by the map of A from zero to t. Its inverse derivative pulls the
new tangent vector back to the original point. The Hamiltonian of P need
not vanish, including at the terminal graph stage.
-/

public noncomputable section

open Bundle Function Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option autoImplicit false

namespace JainFirst.Floer.V4.UpperTransport

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  (A P : StripData form) (hform : form.IsNondegenerate)

include hform

/-- Actual tangent transport from the current time back to zero at the specified point. -/
def upperInverseTangent (x : M) (t : ℝ) :
    TangentSpace I x ≃L[ℝ] TangentSpace I (chordFlow A t 0 x) :=
  timeDependentFlowMFDerivEquiv (chordVectorField_complete A hform) (by simp)
    (chordVectorField_smooth A hform) t 0 x

theorem upperInverseTangent_apply (x : M) (t : ℝ) (v : TangentSpace I x) :
    upperInverseTangent A hform x t v = mfderiv I I (chordFlow A t 0) x v := by
  exact timeDependentFlowMFDerivEquiv_apply (chordVectorField_complete A hform) (by simp)
    (chordVectorField_smooth A hform) t 0 x v

theorem upperInverseTangent_symm_apply (x : M) (t : ℝ)
    (v : TangentSpace I (chordFlow A t 0 x)) :
    (upperInverseTangent A hform x t).symm v =
      mfderiv I I (chordFlow A 0 t) (chordFlow A t 0 x) v := by
  exact timeDependentFlowMFDerivEquiv_symm_apply (chordVectorField_complete A hform) (by simp)
    (chordVectorField_smooth A hform) t 0 x v

/-- The end structure in the frame pulled back by the actual Hamiltonian flow. -/
def upperFrameStructure (x : M) (t : ℝ) : AlmostComplexStructure E where
  toLinearMap := (upperInverseTangent A hform x t).symm.toLinearMap.comp
    ((P.complexStructure.tangentEndomorphism (t, chordFlow A t 0 x)).toLinearMap.comp
      (upperInverseTangent A hform x t).toLinearMap)
  square_neg := by
    ext v
    let e := upperInverseTangent A hform x t
    let J := P.complexStructure.tangentEndomorphism (t, chordFlow A t 0 x)
    change e.symm (J (e (e.symm (J (e v))))) = -v
    rw [e.apply_symm_apply, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply,
      map_neg, e.symm_apply_apply]

/-- Joint regularity of the actual pulled structure as a tangent-bundle action. -/
theorem contMDiff_upperFrameStructureAction :
    ContMDiff (𝓘(ℝ).prod I.tangent) I.tangent ∞
      (fun p : ℝ × TangentBundle I M ↦
        (⟨p.2.proj, upperFrameStructure A P hform p.2.proj p.1 p.2.2⟩ :
          TangentBundle I M)) := by
  have hfor : ContMDiff (𝓘(ℝ).prod I) I ∞ (uncurry (fun t ↦ chordFlow A t 0)) :=
    (chordFlow_contMDiff A hform).comp
      ((contMDiff_fst.prodMk (contMDiff_const (c := (0 : ℝ)))).prodMk contMDiff_snd)
  have hrev : ContMDiff (𝓘(ℝ).prod I) I ∞ (uncurry (chordFlow A 0)) :=
    (chordFlow_contMDiff A hform).comp
      (((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_fst).prodMk contMDiff_snd)
  let q (p : ℝ × TangentBundle I M) := chordFlow A p.1 0 p.2.proj
  let vf (p : ℝ × TangentBundle I M) : TangentSpace I (q p) :=
    upperInverseTangent A hform p.2.proj p.1 p.2.2
  have hq : ContMDiff (𝓘(ℝ).prod I.tangent) I ∞ q :=
    hfor.comp (contMDiff_fst.prodMk
      ((contMDiff_proj (TangentSpace I : M → Type)).comp contMDiff_snd))
  have hvf : ContMDiff (𝓘(ℝ).prod I.tangent) I.tangent ∞
      (fun p ↦ (⟨q p, vf p⟩ : TangentBundle I M)) := by
    refine (hfor.contMDiff_tangentMap_family (n := ∞) (by simp)).congr ?_
    intro p
    change (⟨q p, upperInverseTangent A hform p.2.proj p.1 p.2.2⟩ :
      TangentBundle I M) = ⟨q p, mfderiv I I (chordFlow A p.1 0) p.2.proj p.2.2⟩
    rw [upperInverseTangent_apply]
  let middle (p : ℝ × TangentBundle I M) : TangentSpace I (q p) :=
    P.complexStructure.tangentEndomorphism (p.1, q p) (vf p)
  have hm : ContMDiff (𝓘(ℝ).prod I.tangent) I.tangent ∞
      (fun p ↦ (⟨q p, middle p⟩ : TangentBundle I M)) :=
    (P.complexStructure.contMDiff_tangentEndomorphism.comp (contMDiff_fst.prodMk hq)
      ).clm_bundle_apply hvf
  apply ((hrev.contMDiff_tangentMap_family (n := ∞) (by simp)).comp
    (contMDiff_fst.prodMk hm)).congr
  intro p
  change (⟨p.2.proj, (upperInverseTangent A hform p.2.proj p.1).symm (middle p)⟩ :
    TangentBundle I M) =
    ⟨chordFlow A 0 p.1 (q p), mfderiv I I (chordFlow A 0 p.1) (q p) (middle p)⟩
  apply congrArg₂ (fun (x : M) (v : E) ↦ (⟨x, v⟩ : TangentBundle I M))
  · exact ((chordFlow_trans A hform p.1 0 p.1 p.2.proj).trans
      (chordFlow_self A p.1 p.2.proj)).symm
  · exact upperInverseTangent_symm_apply A hform p.2.proj p.1 (middle p)

/-- The smooth target family whose Cauchy–Riemann equation the transported strip solves. -/
def upperFrameFamily : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ)) ℝ ⊤ := by
  let Jₜ (q : ℝ × M) : TangentSpace I q.2 →L[ℝ] TangentSpace I q.2 :=
    let e := upperInverseTangent A hform q.2 q.1
    e.symm.toContinuousLinearMap.comp ((P.complexStructure.tangentEndomorphism
      (q.1, chordFlow A q.1 0 q.2)).comp e.toContinuousLinearMap)
  refine ContMDiffAlmostComplexStructureFamily.ofContMDiff Jₜ ?_ ?_
  · intro q
    refine (contMDiffAt_hom_bundle_prod_iff Jₜ q).2 fun v ↦ ?_
    exact (contMDiff_upperFrameStructureAction A P hform (q.1, ⟨q.2, v⟩))
  · intro q v
    change upperFrameStructure A P hform q.2 q.1
      (upperFrameStructure A P hform q.2 q.1 v) = -v
    exact (upperFrameStructure A P hform q.2 q.1).apply_apply v

theorem upperFrameFamily_apply (t : ℝ) (x : M) (v : TangentSpace I x) :
    (upperFrameFamily A P hform).tangentEndomorphism (t, x) v =
      upperFrameStructure A P hform x t v := by
  unfold upperFrameFamily
  rfl


variable [I.Boundaryless] (hω : form.IsSymplectic)

omit hform

/-- Tangent transport along the actual chord flow preserves the symplectic pairing. -/
theorem upperInverseTangent_area (x : M) (t : ℝ) (a b : TangentSpace I x) :
    form.eval₂ (chordFlow A t 0 x)
      (upperInverseTangent A hω.isNondegenerate x t a)
      (upperInverseTangent A hω.isNondegenerate x t b) =
    form.eval₂ x a b := by
  rw [upperInverseTangent_apply, upperInverseTangent_apply]
  have h := congrArg (fun α : RoughForm I M ℝ 2 ↦ α x ![a, b])
    (chordFinalFrame_flow_mpullback A hω t 0)
  simp only [mpullback_apply] at h
  simp only [SmoothBundleForm.eval₂_apply]
  convert h using 2
  ext i
  fin_cases i <;> simp

/-- The complex structure in the moving frame is compatible with the same form. -/
theorem upperFrameStructure_compatible (x : M) (t : ℝ) :
    (∀ v : TangentSpace I x, v ≠ 0 →
      0 < form.eval₂ x v (upperFrameStructure A P hω.isNondegenerate x t v)) ∧
    ∀ v w : TangentSpace I x,
      form.eval₂ x (upperFrameStructure A P hω.isNondegenerate x t v)
        (upperFrameStructure A P hω.isNondegenerate x t w) = form.eval₂ x v w := by
  let e := upperInverseTangent A hω.isNondegenerate x t
  let y := chordFlow A t 0 x
  let J := P.complexStructure.tangentEndomorphism (t, y)
  have he (a b : TangentSpace I x) : form.eval₂ y (e a) (e b) = form.eval₂ x a b :=
    upperInverseTangent_area A hω x t a b
  have heJ (a : TangentSpace I x) :
      e (upperFrameStructure A P hω.isNondegenerate x t a) = J (e a) :=
    e.apply_symm_apply _
  constructor
  · intro v hv
    rw [← he, heJ]
    exact P.tame t y (e v) (fun h ↦ hv (e.injective (h.trans e.map_zero.symm)))
  · intro v w
    rw [← he (upperFrameStructure A P hω.isNondegenerate x t v) _,
      heJ, heJ, P.invariant, he]

/-- The generating Hamiltonian is added to the transported original Hamiltonian. -/
@[expose]
def upperFrameData : StripData form where
  hamiltonian := ⟨fun q ↦ A.hamiltonian q + P.hamiltonian (q.1, chordFlow A q.1 0 q.2),
    A.hamiltonian.contMDiff.add (P.hamiltonian.contMDiff.comp
      (contMDiff_fst.prodMk ((chordFlow_contMDiff A hω.isNondegenerate).comp
        ((contMDiff_fst.prodMk (contMDiff_const (c := (0 : ℝ)))).prodMk contMDiff_snd))))⟩
  complexStructure := upperFrameFamily A P hω.isNondegenerate
  tame t x v hv := by
    rw [upperFrameFamily_apply]
    exact (upperFrameStructure_compatible A P hω x t).1 v hv
  invariant t x v w := by
    rw [upperFrameFamily_apply, upperFrameFamily_apply]
    exact (upperFrameStructure_compatible A P hω x t).2 v w


/-- The extra velocity of the ambient isotopy disappears on subtracting
the generating vector field. The remaining velocity pulls back to that
of the actual, possibly nonzero, ordinary Hamiltonian. -/
theorem upper_velocity (x : M) (t : ℝ) :
    upperInverseTangent A hω.isNondegenerate x t
      (chordVectorField (upperFrameData A P hω) t x - chordVectorField A t x) =
        chordVectorField P t (chordFlow A t 0 x) := by
  let e := upperInverseTangent A hω.isNondegenerate x t
  let F := chordFlow A t 0
  let f (z : M) := A.hamiltonian (t, z)
  let g (z : M) := P.hamiltonian (t, z)
  have hf : MDifferentiableAt I 𝓘(ℝ) f x :=
    (A.hamiltonian.contMDiff.comp ((contMDiff_const (c := t)).prodMk
      contMDiff_id)).mdifferentiable (by simp) x
  have hg : MDifferentiableAt I 𝓘(ℝ) g (F x) :=
    (P.hamiltonian.contMDiff.comp ((contMDiff_const (c := t)).prodMk
      contMDiff_id)).mdifferentiable (by simp) _
  have hF : MDifferentiableAt I I F x :=
    ((chordFlow_contMDiff A hω.isNondegenerate).comp
      ((contMDiff_const (c := (t, (0 : ℝ)))).prodMk contMDiff_id)).mdifferentiable (by simp) _
  change e (form.hamiltonianVectorField (f + g ∘ F) x -
    form.hamiltonianVectorField f x) = form.hamiltonianVectorField g (F x)
  rw [form.hamiltonianVectorField_add hf (hg.comp x hF), add_sub_cancel_left]
  refine hω.isNondegenerate.map_hamiltonianVectorField_of_eval₂
    hω.isNondegenerate (D := e.toContinuousLinearMap)
    (e.surjective _) (upperInverseTangent_area A hω x t) ?_
  intro v
  change mvfderiv I g (F x) (upperInverseTangent A hω.isNondegenerate x t v) =
    mvfderiv I (g ∘ F) x v
  rw [upperInverseTangent_apply]
  exact (mvfderiv_comp_apply x hg hF v).symm

/-- The complex structure is transported by exactly the same derivative. -/
theorem upper_complex (x : M) (t : ℝ) (v : TangentSpace I x) :
    let e := upperInverseTangent A hω.isNondegenerate x t
    e ((upperFrameData A P hω).complexStructure.tangentEndomorphism (t, x) v) =
      P.complexStructure.tangentEndomorphism (t, chordFlow A t 0 x) (e v) := by
  intro e
  change e ((upperFrameFamily A P hω.isNondegenerate).tangentEndomorphism (t, x) v) = _
  rw [upperFrameFamily_apply]
  exact e.apply_symm_apply _

end JainFirst.Floer.V4.UpperTransport
