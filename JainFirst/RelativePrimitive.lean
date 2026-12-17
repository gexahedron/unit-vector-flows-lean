module

public import JainFirst.CompactnessG3cGlobalRemoval
public import TauCeti.Geometry.Manifold.TubularNeighborhood.RelativePoincare
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.Immersion.Differential
public import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Relative primitives of a symplectic form near a Lagrangian

A closed two-form whose pullback to an embedded submanifold vanishes is exact on a neighbourhood
of the submanifold, with a primitive vanishing there as a full ambient tensor (relative Poincaré
lemma). For a compact symplectic manifold `M` with a smooth embedding `e : M → V` into a
finite-dimensional normed space, this primitive is transported to an open subset of `V` through
a smooth retraction onto `e(M)`. The transported one-form vanishes on the embedded Lagrangian and
its exterior derivative pulls back to the symplectic form under `e`.

These are exactly the hypotheses of
`JainFirst.exists_continuousOn_update_lagrangian_boundary_of_relativePrimitive`. With a Whitney
embedding this gives unconditional continuous removal of boundary punctures of finite-area
`J`-holomorphic half-discs with boundary on a compact embedded Lagrangian
(`JainFirst.exists_continuousOn_update_lagrangian_boundary_of_isClosed`).
-/

public noncomputable section

open Complex Filter Manifold MeasureTheory Metric Module Set TauCeti TopologicalSpace Topology
open scoped ContDiff Manifold Topology

namespace JainFirst

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F G}
  [I.Boundaryless] [I'.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless] [I'.Boundaryless]
  [T2Space M] [IsManifold I' ∞ N] in
/-- A Lagrangian embedding pulls the two-form back to zero. -/
theorem mpullback_eq_zero_of_isLagrangianEmbedding (hω : form.IsNondegenerate) {i : N → M}
    (hL : hω.IsLagrangianEmbedding I' i) : mpullback I' I i form.1 = 0 := by
  have hiso := SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mp
    hL.isLagrangianMap.isIsotropicMap
  funext n
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [mpullback_apply]
  have hv : (fun j ↦ mfderiv I' I i n (v j)) =
      ![mfderiv I' I i n (v 0), mfderiv I' I i n (v 1)] := by
    funext j
    fin_cases j <;> rfl
  rw [hv]
  have h := hiso n (v 0) (v 1)
  rw [SmoothBundleForm.eval₂_apply] at h
  exact h

/-- **Relative primitive near a Lagrangian.** A closed two-form vanishing on a Lagrangian
embedding has, on an open neighbourhood `W` of the Lagrangian, a smooth primitive `β`
vanishing at every point of the Lagrangian as a full tensor. -/
theorem exists_relativePrimitive_of_isLagrangianEmbedding [SecondCountableTopology M]
    (hω : form.IsNondegenerate) (hclosed : form.IsClosed) {i : N → M}
    (hL : hω.IsLagrangianEmbedding I' i) :
    ∃ (W : Opens M) (hW : range i ⊆ W) (β : RoughForm I W ℝ 1),
      IsSmoothForm I ∞ β ∧ mextDeriv β = mpullback I I (Subtype.val : W → M) form.1 ∧
        ∀ n, β ⟨i n, hW (mem_range_self n)⟩ = 0 := by
  let f : SmoothEmbedding I' I ∞ N M :=
    SmoothEmbedding.ofIsSmoothEmbedding i hL.isSmoothEmbedding
  have hf : ⇑f = i := SmoothEmbedding.coe_ofIsSmoothEmbedding _ _
  obtain ⟨W, -, hfW, hW⟩ :=
    f.exists_isSmoothForm_relative_primitive (F := ℝ) isOpen_univ (subset_univ _)
  have hpull : mpullback I' I f form.1 = 0 := by
    rw [hf]
    exact mpullback_eq_zero_of_isLagrangianEmbedding hω hL
  obtain ⟨β, hβ, hdβ, hβ₀, -⟩ := hW (k := 1) (r := ⊤) le_top (η := form.1)
    form.isSmoothForm ((SmoothForm.isClosed_def form).mp hclosed) hpull
  refine ⟨W, hf ▸ hfW, β, hβ, hdβ, fun n ↦ ?_⟩
  have hn : (⟨f n, hfW (mem_range_self n)⟩ : W) = ⟨i n, (hf ▸ hfW) (mem_range_self n)⟩ :=
    Subtype.ext (congrFun hf n)
  rw [← hn]
  exact hβ₀ n

/-- **Transport of the relative primitive through a smooth embedding.** For a smooth embedding
`e` of `M` into a finite-dimensional normed space, the relative primitive near a Lagrangian
pulls back through a smooth retraction onto `e(M)` to a smooth one-form `θ` on an open set `W`
containing `e(U)`, for an open neighbourhood `U` of the Lagrangian. It vanishes at the image of
the Lagrangian as a full tensor and `e^* dθ = ω` on `U`. -/
theorem exists_relativePrimitive_comp_isSmoothEmbedding [Nonempty M] [SecondCountableTopology M]
    (hω : form.IsNondegenerate) (hclosed : form.IsClosed) {i : N → M}
    (hL : hω.IsLagrangianEmbedding I' i)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {e : M → V}
    (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e) :
    ∃ (U : Opens M) (W : Set V) (θ : V → V [⋀^Fin 1]→L[ℝ] ℝ),
      range i ⊆ U ∧ IsOpen W ∧ MapsTo e U W ∧ ContDiffOn ℝ ∞ θ W ∧
      (∀ x ∈ range i, θ (e x) = 0) ∧
      (∀ (x : M) (_ : x ∈ U) (v w : TangentSpace I x),
        extDeriv θ (e x) ![mfderiv I 𝓘(ℝ, V) e x v, mfderiv I 𝓘(ℝ, V) e x w] =
          form.eval₂ x v w) := by
  obtain ⟨W, hW, β, hβ, hdβ, hβ₀⟩ := exists_relativePrimitive_of_isLagrangianEmbedding hω hclosed hL
  let e' : SmoothEmbedding I 𝓘(ℝ, V) ∞ M V := SmoothEmbedding.ofIsSmoothEmbedding e he
  have he' : ⇑e' = e := SmoothEmbedding.coe_ofIsSmoothEmbedding _ _
  obtain ⟨W₁, hW₁, hrange, -, ρ, hρ, hρe'⟩ :=
    e'.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  rw [he'] at hrange hρe'
  let W₂ : Opens V := ⟨W₁ ∩ ρ ⁻¹' W, hρ.continuousOn.isOpen_inter_preimage hW₁ W.isOpen⟩
  let ρ' : W₂ → W := fun y ↦ ⟨ρ y, y.2.2⟩
  have hρ' : ContMDiff 𝓘(ℝ, V) I ∞ ρ' := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
    intro y
    exact contMDiffAt_subtype_iff.mpr ((hρ _ y.2.1).contMDiffAt (hW₁.mem_nhds y.2.1))
  let θW : RoughForm 𝓘(ℝ, V) W₂ ℝ 1 := mpullback 𝓘(ℝ, V) I ρ' β
  have hθW : IsSmoothForm 𝓘(ℝ, V) ∞ θW := hβ.mpullback (hρ'.of_le (by simp))
  obtain ⟨θ, hθ, hθeq⟩ := hθW.exists_contDiffOn_opens
  have hdθW : mextDeriv θW =
      mpullback 𝓘(ℝ, V) I ρ' (mpullback I I (Subtype.val : W → M) form.1) := by
    rw [← hdβ]
    exact (mpullback_mextDeriv (hρ'.of_le (by simp))
      ((isSmoothBundleForm_def 1 β).mpr (hβ.of_le (by simp)).contMDiff)).symm
  have hmemW₂ (x : M) (hx : x ∈ W) : e x ∈ W₂ :=
    ⟨hrange (mem_range_self x), show ρ (e x) ∈ W by rw [hρe']; exact hx⟩
  refine ⟨⟨e ⁻¹' W₂, W₂.isOpen.preimage he.contMDiff.continuous⟩, W₂, θ,
    fun _ hx ↦ hmemW₂ _ (hW hx), W₂.isOpen, fun _ hx ↦ hx, hθ, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    have hn := hmemW₂ _ (hW (mem_range_self n))
    rw [← hθeq ⟨_, hn⟩]
    refine mpullback_apply_eq_zero ?_
    have hρn : ρ' ⟨e (i n), hn⟩ = ⟨i n, hW (mem_range_self n)⟩ := Subtype.ext (hρe' _)
    rw [hρn]
    exact hβ₀ n
  · intro x hx v w
    let y : W₂ := ⟨e x, hx⟩
    have hρd : MDifferentiableAt 𝓘(ℝ, V) I ρ (e x) :=
      ((hρ _ hx.1).contMDiffAt (hW₁.mem_nhds hx.1)).mdifferentiableAt (by simp)
    have hcomp : ρ ∘ e = id := funext hρe'
    have hchain := mfderiv_comp x hρd (he.contMDiff.mdifferentiableAt (by simp))
    rw [hcomp, mfderiv_id] at hchain
    have hval (a : TangentSpace I (ρ' y)) :
        mfderiv I I (Subtype.val : W → M) (ρ' y) a = a := by
      rw [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
      exact Manifold.tangentSpaceOpenEquiv_apply (ρ' y) a
    have hρ'd (a : TangentSpace 𝓘(ℝ, V) y) :
        mfderiv 𝓘(ℝ, V) I ρ' y a = mfderiv 𝓘(ℝ, V) I ρ (e x) a :=
      (Manifold.mfderiv_subtype_val_comp_apply (f := ρ') (x := y) a).symm.trans
        (Manifold.mfderiv_comp_subtype_val_apply (f := ρ) (x := y) a)
    have hd (a : TangentSpace I x) :
        mfderiv I I (Subtype.val : W → M) (ρ' y) (mfderiv 𝓘(ℝ, V) I ρ' y
          (mfderiv I 𝓘(ℝ, V) e x a)) = a :=
      (hval _).trans ((hρ'd _).trans (congrArg (fun L ↦ L a) hchain).symm)
    have hext : extDeriv θ (e x) = mextDeriv θW y :=
      (mextDeriv_opens_eq_extDeriv hθeq y).symm
    rw [hext]
    refine (congrArg (fun A ↦ A ![mfderiv I 𝓘(ℝ, V) e x v, mfderiv I 𝓘(ℝ, V) e x w])
      (congrFun hdθW y)).trans ?_
    simp only [mpullback_apply]
    rw [SmoothBundleForm.eval₂_apply]
    have key : ∀ p : M, p = x → ∀ a : Fin 2 → E, a = ![v, w] → form.1 p a = form.1 x ![v, w] := by
      rintro _ rfl _ rfl
      rfl
    refine key _ (hρe' x) _ ?_
    funext j
    fin_cases j
    exacts [hd v, hd w]

variable [CompactSpace M] [CompactSpace N] {J : SmoothAlmostComplexStructure I M}
  {u : ℂ → M} {x₀ : ℂ} {R : ℝ}

/-- **Continuous removal of boundary punctures.** On a compact symplectic manifold, a
finite-area `J`-holomorphic half-disc for a taming almost complex structure, punctured at a
boundary point and with boundary on a compact embedded Lagrangian, converges at the puncture to
a point of the Lagrangian and extends continuously to the full half-disc. -/
theorem exists_continuousOn_update_lagrangian_boundary_of_isClosed
    (hω : form.IsNondegenerate) (hclosed : form.IsClosed) (hJ : form.Tames J) {i : N → M}
    (hL : hω.IsLagrangianEmbedding I' i) (hx₀ : x₀.im = 0) (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ boundaryHalfPlane ∩ (ball x₀ R \ {x₀}),
      mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
        J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ)))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ range i)
    (henergy : IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane)
      (boundaryHalfPlane ∩ ball x₀ R)) :
    ∃ q ∈ range i, Tendsto u (𝓝[boundaryHalfPlane \ {x₀}] x₀) (𝓝 q) ∧
      ContinuousOn (Function.update u x₀ q) (boundaryHalfPlane ∩ ball x₀ R) := by
  have : Nonempty M := ⟨u x₀⟩
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨n, e, he, hemb, hinj⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have hse : Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e :=
    ⟨he.isImmersion_of_injective_mfderiv (by simp) hinj, hemb.isEmbedding⟩
  exact exists_continuousOn_update_lagrangian_boundary_of_relativePrimitive hω hJ hL
    hemb.isEmbedding he (exists_relativePrimitive_comp_isSmoothEmbedding hω hclosed hL hse)
    hx₀ hR hu hCR huL henergy

end JainFirst
