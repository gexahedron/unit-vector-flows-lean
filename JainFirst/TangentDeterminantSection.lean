module

public import JainFirst.DeterminantSquareSection
import all JainFirst.DeterminantSquareSection
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Topology.Algebra.Module.Complexification
import TauCeti.Topology.VectorBundle.Section

/-!
# Squared determinant sections of complex tangent bundles

A smooth immersion with maximal totally real tangent images gives the determinant rays of its
real tangent frames in the squared complex tangent determinant. The frames vary continuously
in tangent charts, which supplies the local sections used for gluing.
-/

public noncomputable section

open Bundle CategoryTheory Set TauCeti
open scoped ContDiff Manifold TensorProduct Topology TauCeti.Complexification

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

private theorem continuous_clm_of_basis {X F : Type} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ F) (A : X → F →L[ℂ] F)
    (h : ∀ i, Continuous (fun x => A x (b i))) : Continuous A := by
  classical
  have he (x : X) : A x =
      ∑ i, ContinuousLinearMap.smulRightL ℂ F F (b.coord i).toContinuousLinearMap
        (A x (b i)) := by
    ext v
    simp only [sum_apply, ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousLinearMap.smulRight_apply]
    change A x v = ∑ i, b.repr v i • A x (b i)
    simp_rw [← map_smul]
    rw [← map_sum, b.sum_repr]
  exact (continuous_finsetSum _ (fun i _ =>
    (ContinuousLinearMap.smulRightL ℂ F F (b.coord i).toContinuousLinearMap).continuous.comp
      (h i))).congr (fun x => (he x).symm)

private theorem continuous_phase_range {X W F : Type} [TopologicalSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {L₀ : Submodule ℝ F} (h₀ : IsComplexRealForm L₀) (x₀ : X) (D : X → W →L[ℝ] F)
    (hD : ∀ w, Continuous (fun x => D x w)) (hi : ∀ x, Function.Injective (D x))
    (hL : ∀ x, IsComplexRealForm (D x).toLinearMap.range) :
    Continuous (fun x => h₀.maslovPhase (hL x)) := by
  let e x := (D x).complexificationEquivOfIsMaximalTotallyReal (hi x) (hL x)
  let A x := (e x₀).symm.trans (e x)
  have hA (x : X) (w : W) : A x (D x₀ w) = D x w := by
    have he (y : X) : e y (1 ⊗ₜ[ℝ] w) = D y w := by simp [e]
    rw [← he x₀]
    exact congrArg (e x) ((e x₀).symm_apply_apply (1 ⊗ₜ[ℝ] w)) |>.trans (he x)
  let c := Module.finBasis ℝ W
  let b := (hL x₀).complexBasis (c.map
    (LinearEquiv.ofInjective (D x₀).toLinearMap (hi x₀)))
  have hb (i) : b i = D x₀ (c i) := by
    simp [b]
  have hac : Continuous fun x => (A x : F →L[ℂ] F) :=
    continuous_clm_of_basis b _ fun i => (hD (c i)).congr fun x => by
      rw [hb]
      exact (hA x (c i)).symm
  apply h₀.continuous_maslovPhase_of_frame (hL x₀) hL hac
  intro x
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨D x₀ w, ⟨w, rfl⟩, hA x w⟩
  · rintro ⟨v, ⟨w, rfl⟩, rfl⟩
    exact ⟨w, (hA x w).symm⟩

section Tangent

variable {P : TopPair.{0}} {F M : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℂ, F) 1 M]

/-- The complex tangent atlas pulled back along a continuous map from the ambient space of a
pair. -/
abbrev pairComplexTangentCore (e : C(P.fst, M)) :=
  pullbackBundleCore (tangentBundleCore 𝓘(ℂ, F) M) e

variable {W H : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace H]
  {J : ModelWithCorners ℝ W H} [ChartedSpace H P.snd] [IsManifold J ∞ P.snd]
  [FiniteDimensional ℝ W] [FiniteDimensional ℂ F] [IsManifold 𝓘(ℝ, F) ∞ M]

local notation "g[" e "]" => (fun x : P.snd => e (P.map x))
set_option quotPrecheck false in
local notation "L[" e "," x "]" =>
  (show Submodule ℝ F from
    LinearMap.range (ContinuousLinearMap.toLinearMap (mfderiv J 𝓘(ℝ, F) g[e] x)))

/-- The determinant rays of the tangent images of a smooth totally real immersion of the
subspace are represented by a continuous section on the ambient space. -/
theorem exists_tangentDeterminantSquareSection
    [NormalSpace P.fst] [ParacompactSpace P.fst] [NormalSpace P.snd] [ParacompactSpace P.snd]
    (e : C(P.fst, M)) (hclosed : IsClosed (range P.map))
    (hf : ContMDiff J 𝓘(ℝ, F) ∞ g[e])
    (hi : ∀ x, Function.Injective (mfderiv J 𝓘(ℝ, F) g[e] x))
    (hL : ∀ x, IsComplexRealForm L[e, x])
    {L₀ : Submodule ℝ F} (h₀ : IsComplexRealForm L₀) :
    ∃ σ : ∀ x : P.fst, (squaredDeterminantCore (pairComplexTangentCore (F := F) e)).Fiber x,
      Continuous (fun x => (⟨x, σ x⟩ :
        (squaredDeterminantCore (pairComplexTangentCore (F := F) e)).TotalSpace)) ∧
        ∀ x : P.snd, (σ (P.map x) : ℂ) ∈ determinantSquareRay h₀ (hL x) := by
  let C := pairComplexTangentCore (F := F) e
  apply exists_determinantSquareSection C h₀ (fun x => L[e, x]) hL hclosed
  intro x₀
  let i := C.indexAt (P.map x₀)
  let n := trivializationAt W (TangentSpace J) x₀
  let m := trivializationAt F (TangentSpace 𝓘(ℝ, F)) (g[e] x₀)
  let U := n.baseSet ∩ g[e] ⁻¹' m.baseSet
  have hx₀ : x₀ ∈ U := ⟨mem_baseSet_trivializationAt _ _ _,
    mem_baseSet_trivializationAt _ _ _⟩
  refine ⟨U, (n.open_baseSet.inter (m.open_baseSet.preimage hf.continuous)).mem_nhds hx₀,
    fun x hx => hx.2, ?_⟩
  have hm (x : U) (v : F) : m.continuousLinearMapAt ℝ (g[e] x.val) v =
      coreChartFrame C i (P.map x.val) v := by
    have hx : g[e] x.val ∈ (chartAt F (g[e] x₀)).source := x.property.2
    have hxi : P.map x.val ∈ C.baseSet i := x.property.2
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx,
      coreChartFrame_of_mem C hxi]
    exact DFunLike.congr_fun
      (tangentCoordChange_restrictScalars ℝ (𝕜' := ℂ) ⟨mem_chart_source F _, hx⟩) v
  let D (x : P.snd) : W →L[ℝ] F := (m.continuousLinearMapAt ℝ (g[e] x)).comp
      ((mfderiv J 𝓘(ℝ, F) g[e] x).comp (n.symmL ℝ x))
  have hDcont (v : W) : Continuous (fun x : U => D x v) := by
    let k (x : P.snd) : TangentBundle J P.snd := ⟨x, n.symmL ℝ x v⟩
    have hk : ContinuousOn k U :=
      (Trivialization.continuousOn_mk_symmL n v).mono inter_subset_left
    have ht := (hf.continuous_tangentMap (by simp)).comp_continuousOn hk
    have hc := (m.continuousOn.comp ht (fun x hx => m.mem_source.2 hx.2)).snd
    have hh : ContinuousOn (fun x : P.snd => D x v) U := by
      refine hc.congr fun x hx => ?_
      exact (m.continuousLinearMapAt_apply_of_mem ℝ hx.2 _)
    exact continuousOn_iff_continuous_domRestrict.mp hh
  have hDi (x : U) : Function.Injective (D x) := by
    change Function.Injective ((m.continuousLinearMapAt ℝ (g[e] x.val)) ∘
      (mfderiv J 𝓘(ℝ, F) g[e] x.val) ∘ (n.symmL ℝ x.val))
    rw [← m.coe_continuousLinearEquivAt_eq x.property.2,
      ← n.symm_continuousLinearEquivAt_eq x.property.1]
    exact (m.continuousLinearEquivAt ℝ _ x.property.2).injective.comp
      ((hi x.val).comp (n.continuousLinearEquivAt ℝ _ x.property.1).symm.injective)
  have hDrange (x : U) : (D x).toLinearMap.range = L[e, x.val].map
      ((coreChartFrame C i (P.map x.val) : F →ₗ[ℂ] F).restrictScalars ℝ) := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨_, ⟨n.symmL ℝ x.val w, rfl⟩, (hm x _).symm⟩
    · rintro ⟨q, ⟨w, rfl⟩, rfl⟩
      refine ⟨n.continuousLinearMapAt ℝ x.val w, ?_⟩
      change m.continuousLinearMapAt ℝ (g[e] x.val) (mfderiv J 𝓘(ℝ, F) g[e] x.val
        (n.symmL ℝ x.val (n.continuousLinearMapAt ℝ x.val w))) = _
      rw [n.symmL_continuousLinearMapAt x.property.1, hm]
      rfl
  have hDL (x : U) : IsComplexRealForm (D x).toLinearMap.range := by
    rw [hDrange x]
    exact (hL x.val).map_linearEquiv _
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine (continuous_phase_range h₀ ⟨x₀, hx₀⟩ (fun x : U => D x) hDcont hDi hDL).congr fun x => ?_
  exact h₀.maslovPhase_congr _ _ (hDrange x)

end Tangent

end JainFirst
