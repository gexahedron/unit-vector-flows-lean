module

public import JainFirst.Pairwise.HamiltonianImageGenerators
import TauCeti.Geometry.Manifold.DifferentialForm.Flow.TimeDependent
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import all JainFirst.Pairwise.HamiltonianImageGenerators
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The ordinary Floer datum in the final-time Hamiltonian frame

We keep the upper boundary fixed and move the lower boundary by the actual
time-one map. On each intermediate time slice the new coordinate is obtained
by flowing from that time to time one. The almost complex family is the
pullback by the inverse time map, and the Hamiltonian is zero.
-/

public noncomputable section

open Bundle Function Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace JainFirst.Floer.V4

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  (P : StripData form) (hform : form.IsNondegenerate)

include hform

/-- Actual tangent transport from time one at the specified point. -/
def chordFinalFrameTransport (x : M) (t : ℝ) :
    TangentSpace I x ≃L[ℝ] TangentSpace I (chordFlow P 1 t x) :=
  timeDependentFlowMFDerivEquiv (chordVectorField_complete P hform) (by simp)
    (chordVectorField_smooth P hform) 1 t x

theorem chordFinalFrameTransport_apply (x : M) (t : ℝ) (v : TangentSpace I x) :
    chordFinalFrameTransport P hform x t v = mfderiv I I (chordFlow P 1 t) x v := by
  exact timeDependentFlowMFDerivEquiv_apply (chordVectorField_complete P hform) (by simp)
    (chordVectorField_smooth P hform) 1 t x v

theorem chordFinalFrameTransport_symm_apply (x : M) (t : ℝ)
    (v : TangentSpace I (chordFlow P 1 t x)) :
    (chordFinalFrameTransport P hform x t).symm v =
      mfderiv I I (chordFlow P t 1) (chordFlow P 1 t x) v := by
  exact timeDependentFlowMFDerivEquiv_symm_apply (chordVectorField_complete P hform) (by simp)
    (chordVectorField_smooth P hform) 1 t x v

/-- The end structure in the frame pulled back by the actual Hamiltonian flow. -/
def chordFinalFrameStructure (x : M) (t : ℝ) : AlmostComplexStructure E where
  toLinearMap := (chordFinalFrameTransport P hform x t).symm.toLinearMap.comp
    ((P.complexStructure.tangentEndomorphism (t, chordFlow P 1 t x)).toLinearMap.comp
      (chordFinalFrameTransport P hform x t).toLinearMap)
  square_neg := by
    ext v
    let e := chordFinalFrameTransport P hform x t
    let J := P.complexStructure.tangentEndomorphism (t, chordFlow P 1 t x)
    change e.symm (J (e (e.symm (J (e v))))) = -v
    rw [e.apply_symm_apply, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply,
      map_neg, e.symm_apply_apply]

/-- Joint regularity of the actual pulled structure as a tangent-bundle action. -/
theorem contMDiff_chordFinalFrameStructureAction :
    ContMDiff (𝓘(ℝ).prod I.tangent) I.tangent ∞
      (fun p : ℝ × TangentBundle I M ↦
        (⟨p.2.proj, chordFinalFrameStructure P hform p.2.proj p.1 p.2.2⟩ :
          TangentBundle I M)) := by
  have hfor : ContMDiff (𝓘(ℝ).prod I) I ∞ (uncurry (chordFlow P 1)) :=
    (chordFlow_contMDiff P hform).comp
      (((contMDiff_const (c := (1 : ℝ))).prodMk contMDiff_fst).prodMk contMDiff_snd)
  have hrev : ContMDiff (𝓘(ℝ).prod I) I ∞ (uncurry (fun t ↦ chordFlow P t 1)) :=
    (chordFlow_contMDiff P hform).comp
      ((contMDiff_fst.prodMk (contMDiff_const (c := (1 : ℝ)))).prodMk contMDiff_snd)
  let q (p : ℝ × TangentBundle I M) := chordFlow P 1 p.1 p.2.proj
  let vf (p : ℝ × TangentBundle I M) : TangentSpace I (q p) :=
    chordFinalFrameTransport P hform p.2.proj p.1 p.2.2
  have hq : ContMDiff (𝓘(ℝ).prod I.tangent) I ∞ q :=
    hfor.comp (contMDiff_fst.prodMk
      ((contMDiff_proj (TangentSpace I : M → Type)).comp contMDiff_snd))
  have hvf : ContMDiff (𝓘(ℝ).prod I.tangent) I.tangent ∞
      (fun p ↦ (⟨q p, vf p⟩ : TangentBundle I M)) := by
    refine (hfor.contMDiff_tangentMap_family (n := ∞) (by simp)).congr ?_
    intro p
    change (⟨q p, chordFinalFrameTransport P hform p.2.proj p.1 p.2.2⟩ :
      TangentBundle I M) = ⟨q p, mfderiv I I (chordFlow P 1 p.1) p.2.proj p.2.2⟩
    rw [chordFinalFrameTransport_apply]
  let middle (p : ℝ × TangentBundle I M) : TangentSpace I (q p) :=
    P.complexStructure.tangentEndomorphism (p.1, q p) (vf p)
  have hm : ContMDiff (𝓘(ℝ).prod I.tangent) I.tangent ∞
      (fun p ↦ (⟨q p, middle p⟩ : TangentBundle I M)) :=
    (P.complexStructure.contMDiff_tangentEndomorphism.comp (contMDiff_fst.prodMk hq)
      ).clm_bundle_apply hvf
  apply ((hrev.contMDiff_tangentMap_family (n := ∞) (by simp)).comp
    (contMDiff_fst.prodMk hm)).congr
  intro p
  change (⟨p.2.proj, (chordFinalFrameTransport P hform p.2.proj p.1).symm (middle p)⟩ :
    TangentBundle I M) =
    ⟨chordFlow P p.1 1 (q p), mfderiv I I (chordFlow P p.1 1) (q p) (middle p)⟩
  apply congrArg₂ (fun (x : M) (v : E) ↦ (⟨x, v⟩ : TangentBundle I M))
  · exact ((chordFlow_trans P hform 1 p.1 1 p.2.proj).trans
      (chordFlow_self P 1 p.2.proj)).symm
  · exact chordFinalFrameTransport_symm_apply P hform p.2.proj p.1 (middle p)

/-- The smooth target family whose Cauchy–Riemann equation the straightened strip solves. -/
def chordFinalFrameFamily : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ)) ℝ ⊤ := by
  let A (q : ℝ × M) : TangentSpace I q.2 →L[ℝ] TangentSpace I q.2 :=
    let e := chordFinalFrameTransport P hform q.2 q.1
    e.symm.toContinuousLinearMap.comp ((P.complexStructure.tangentEndomorphism
      (q.1, chordFlow P 1 q.1 q.2)).comp e.toContinuousLinearMap)
  refine ContMDiffAlmostComplexStructureFamily.ofContMDiff A ?_ ?_
  · intro q
    refine (contMDiffAt_hom_bundle_prod_iff A q).2 fun v ↦ ?_
    exact (contMDiff_chordFinalFrameStructureAction P hform (q.1, ⟨q.2, v⟩))
  · intro q v
    change chordFinalFrameStructure P hform q.2 q.1
      (chordFinalFrameStructure P hform q.2 q.1 v) = -v
    exact (chordFinalFrameStructure P hform q.2 q.1).apply_apply v

theorem chordFinalFrameFamily_apply (t : ℝ) (x : M) (v : TangentSpace I x) :
    (chordFinalFrameFamily P hform).tangentEndomorphism (t, x) v =
      chordFinalFrameStructure P hform x t v := by
  unfold chordFinalFrameFamily
  rfl

/-- The intermediate-time point of a chord is the same flow starting at
its final point, including both boundary times. -/
theorem chord_eq_flow_from_final {L₀ L₁ : Set M} (x : HamiltonianChord P L₀ L₁)
    (t : ChordInterval) : chordFlow P 1 t.val (x.val chordFinish) = x.val t := by
  rw [← chord_eq_flow P hform x chordFinish, chordFlow_trans P hform]
  exact chord_eq_flow P hform x t

variable [I.Boundaryless]

variable (hω : form.IsSymplectic)

omit hform

include hω in
/-- The actual moving-frame transport preserves the ambient form. This short
proof uses Hamiltonian-flow invariance directly, without the analytic
packages for gluing or end spectra. -/
private theorem chordFinalFrame_flow_mpullback (s t : ℝ) :
    TauCeti.mpullback I I (chordFlow P s t) form.1 = form.1 := by
  let H (r : ℝ) (y : M) := P.hamiltonian (r, y)
  have hH (r : ℝ) : ContMDiff I 𝓘(ℝ) 2 (H r) :=
    (P.hamiltonian.contMDiff.comp
      ((contMDiff_const (c := r)).prodMk contMDiff_id)).of_le (by simp)
  have hX (r : ℝ) : form.IsHamiltonianVectorField (H r) (chordVectorField P r) :=
    hω.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (H r)
  exact mpullback_timeDependentFlowOf_of_mextDeriv_interior_eq_zero
    (chordVectorField_complete P hω.isNondegenerate)
    ((chordVectorField_smooth P hω.isNondegenerate).of_le (by simp)) form.mdifferentiable
    ((SmoothForm.isClosed_def form).1 hω.isClosed)
    (fun r ↦ by
      rw [SmoothTwoForm.isHamiltonianVectorField_iff_interior_eq.1 (hX r),
        mextDeriv_mextDeriv_ofFunction (hH r)]) s t

/-- Tangent transport along the actual chord flow preserves the symplectic pairing. -/
theorem chordFinalFrameTransport_area (x : M) (t : ℝ) (a b : TangentSpace I x) :
    form.eval₂ (chordFlow P 1 t x)
      (chordFinalFrameTransport P hω.isNondegenerate x t a)
      (chordFinalFrameTransport P hω.isNondegenerate x t b) =
    form.eval₂ x a b := by
  rw [chordFinalFrameTransport_apply, chordFinalFrameTransport_apply]
  have h := congrArg (fun α : RoughForm I M ℝ 2 ↦ α x ![a, b])
    (chordFinalFrame_flow_mpullback P hω 1 t)
  simp only [mpullback_apply] at h
  simp only [SmoothBundleForm.eval₂_apply]
  convert h using 2
  ext i
  fin_cases i <;> simp

/-- The complex structure in the moving frame is compatible with the same form. -/
theorem chordFinalFrameStructure_compatible (x : M) (t : ℝ) :
    (∀ v : TangentSpace I x, v ≠ 0 →
      0 < form.eval₂ x v (chordFinalFrameStructure P hω.isNondegenerate x t v)) ∧
    ∀ v w : TangentSpace I x,
      form.eval₂ x (chordFinalFrameStructure P hω.isNondegenerate x t v)
        (chordFinalFrameStructure P hω.isNondegenerate x t w) = form.eval₂ x v w := by
  let e := chordFinalFrameTransport P hω.isNondegenerate x t
  let y := chordFlow P 1 t x
  let J := P.complexStructure.tangentEndomorphism (t, y)
  have he (a b : TangentSpace I x) : form.eval₂ y (e a) (e b) = form.eval₂ x a b :=
    chordFinalFrameTransport_area P hω x t a b
  have heJ (a : TangentSpace I x) :
      e (chordFinalFrameStructure P hω.isNondegenerate x t a) = J (e a) :=
    e.apply_symm_apply _
  constructor
  · intro v hv
    rw [← he, heJ]
    exact P.tame t y (e v) (fun h ↦ hv (e.injective (h.trans e.map_zero.symm)))
  · intro v w
    rw [← he (chordFinalFrameStructure P hω.isNondegenerate x t v) _,
      heJ, heJ, P.invariant, he]

/-- Zero-Hamiltonian strip datum carrying the exact pulled family. -/
@[expose]
def chordFinalFrameData : StripData form where
  hamiltonian := ⟨fun _ ↦ 0, contMDiff_const⟩
  complexStructure := chordFinalFrameFamily P hω.isNondegenerate
  tame t x v hv := by
    rw [chordFinalFrameFamily_apply]
    exact (chordFinalFrameStructure_compatible P hω x t).1 v hv
  invariant t x v w := by
    rw [chordFinalFrameFamily_apply, chordFinalFrameFamily_apply]
    exact (chordFinalFrameStructure_compatible P hω x t).2 v w


/-- The lower support in the final-time frame is the actual time-one image. -/
abbrev chordFinalLower (L₀ : Set M) : Set M := chordFlow P 0 1 '' L₀

/-- The native chord in the final frame is constant at its actual final point. -/
def chordFinalFrameChord {L₀ L₁ : Set M} (x : HamiltonianChord P L₀ L₁) :
    HamiltonianChord (chordFinalFrameData P hω) (chordFinalLower P L₀) L₁ := by
  let p := chordFinalEquiv P hω.isNondegenerate x
  refine ⟨ContinuousMap.const _ p.val, p.property.1, p.property.2,
    contMDiff_const.contMDiffOn, fun t _ ↦ ?_⟩
  rw [show (fun y ↦ (chordFinalFrameData P hω).hamiltonian (t, y)) = fun _ ↦ 0 from rfl,
    SmoothTwoForm.hamiltonianVectorField_const]
  change mfderiv 𝓘(ℝ) I (fun _ : ℝ ↦ p.val) t (1 : ℝ) = 0
  rw [mfderiv_const]
  rfl

/-- Final-frame chord values are the original final endpoint, at every time. -/
theorem chordFinalFrameChord_apply {L₀ L₁ : Set M} (x : HamiltonianChord P L₀ L₁)
    (t : ChordInterval) : (chordFinalFrameChord P hω x).val t = x.val chordFinish :=
  chordFinalEquiv_apply P hω.isNondegenerate x

/-- Every ordinary generator on the moved pair is the image of one actual
Hamiltonian chord, not merely a point of the same cardinality. -/
def chordFinalFrameChordEquiv {L₀ L₁ : Set M} :
    HamiltonianChord P L₀ L₁ ≃
      HamiltonianChord (chordFinalFrameData P hω) (chordFinalLower P L₀) L₁ := by
  let P' := chordFinalFrameData P hω
  let h := hω.isNondegenerate
  have hflow : chordFlow P' 0 1 = id := by
    funext x
    apply timeDependentFlowOf_eq_self_of_forall_eq_zero
      ((chordVectorField_smooth P' h).of_le (by simp))
    intro t
    unfold chordVectorField
    rw [show (fun y ↦ P'.hamiltonian (t, y)) = fun _ ↦ 0 from rfl,
      SmoothTwoForm.hamiltonianVectorField_const]
    rfl
  have he : chordInitialPoints P' (chordFinalLower P L₀) L₁ = chordFinalPoints P L₀ L₁ := by
    rw [chordInitialPoints, hflow, preimage_id]
    rfl
  exact (chordFinalEquiv P h).trans ((Set.equivOfEq he.symm).trans
    (chordInitialEquiv P' h).symm)

/-- In the preceding equivalence the ordinary chord is exactly the constant
path at the final endpoint. -/
theorem chordFinalFrameChordEquiv_apply {L₀ L₁ : Set M} (x : HamiltonianChord P L₀ L₁) :
    chordFinalFrameChordEquiv P hω x = chordFinalFrameChord P hω x := by
  apply chord_initial_injective (chordFinalFrameData P hω) hω.isNondegenerate
  change (chordFinalFrameChordEquiv P hω x).val chordStart =
    (chordFinalFrameChord P hω x).val chordStart
  rw [chordFinalFrameChord_apply]
  change chordFlow (chordFinalFrameData P hω) 0 0
    (chordFinalEquiv P hω.isNondegenerate x).val = x.val chordFinish
  rw [chordFlow_self]
  exact chordFinalEquiv_apply P hω.isNondegenerate x

/-- A zero-Hamiltonian time derivative is the ordinary derivative. -/
theorem chordFinalFrameData_timeDerivative (v : C(ChordInterval × ChordInterval, M))
    (z : ℝ × ℝ) :
    stripTimeDerivative (chordFinalFrameData P hω) v z =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap v) z (0, 1) := by
  unfold stripTimeDerivative
  rw [show (fun x ↦ (chordFinalFrameData P hω).hamiltonian (z.2, x)) =
        fun _ ↦ 0 from rfl, SmoothTwoForm.hamiltonianVectorField_const]
  exact sub_zero _

end JainFirst.Floer.V4
