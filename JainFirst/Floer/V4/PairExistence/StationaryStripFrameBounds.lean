module

public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
public import JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Floer.Strip
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Uniform frame comparison for a native round strip tube

The derivative in the coordinate direction is estimated in the actual
ambient Euclidean space. The preferred sphere norm equality reads these
bounds in exactly the model norms of the native full-state chart.
-/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Floer.V4

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {D : Type} [Fintype D]

local notation "V" => (D → EuclideanSpace ℝ (Fin 2))
local notation "M" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D

/-- The actual Hamiltonian-flow frame is uniformly equivalent to the native
model norm over every closed coordinate ball contained in the adapted chart. -/
theorem exists_chordFlowChartTube_frameNormBounds
    (P : StripData (sphereProductForm D)) (hω : (sphereProductForm D).IsNondegenerate)
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, V) M V ∞)
    {r : ℝ} (hball : closedBall (0 : V) r ⊆ ψ.target) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ (q : V) (hq : q ∈ closedBall (0 : V) r),
      ∀ v : TangentSpace Iₛ (chordFlowChartTube P ψ (t, q)),
      ‖chordFlowChartTubeFrame P hω ψ t q (hball hq) v‖ ≤
        C * ‖tangentSpaceCastModel Iₛ (chordFlowChartTube P ψ (t, q)) v‖ ∧
      ‖tangentSpaceCastModel Iₛ (chordFlowChartTube P ψ (t, q)) v‖ ≤
        C * ‖chordFlowChartTubeFrame P hω ψ t q (hball hq) v‖ := by
  let tube := chordFlowChartTube P ψ
  let f : ℝ × V → (D → Vec3) := sphereProductInclusion D ∘ tube
  let U : Set (ℝ × V) := (univ : Set ℝ) ×ˢ ψ.target
  have hU : IsOpen U := isOpen_univ.prod ψ.open_target
  have hT := chordFlowChartTube_smooth P hω ψ
  have hf : ContDiffOn ℝ ∞ f U :=
    ((sphereProductInclusion_contMDiff D).comp_contMDiffOn hT).contDiffOn
  let A (q : ℝ × V) : V →L[ℝ] (D → Vec3) :=
    (fderiv ℝ f q).comp (ContinuousLinearMap.inr ℝ ℝ V)
  have hAc : ContinuousOn A U :=
    (hf.continuousOn_fderiv_of_isOpen hU (by simp)).clm_comp continuousOn_const
  have hnorm (t : ℝ) (x : V) (hxO : x ∈ ψ.target) (a : V) :
      ‖A (t, x) a‖ = ‖tangentSpaceCastModel Iₛ (tube (t, x))
        ((chordFlowChartTubeFrame P hω ψ t x hxO).symm a)‖ := by
    have hf' : DifferentiableAt ℝ f (t, x) :=
      (hf.contDiffAt (hU.mem_nhds (show (t, x) ∈ U from ⟨mem_univ _, hxO⟩))).differentiableAt (by simp)
    have hg : HasFDerivAt (fun v : V ↦ (t, v)) (ContinuousLinearMap.inr ℝ ℝ V) x := by
      have hpair : HasFDerivAt (fun v : V ↦ (t, v))
          ((0 : V →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ V)) x :=
        (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
      have hEq : ((0 : V →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ V)) =
          ContinuousLinearMap.inr ℝ ℝ V := by
        apply ContinuousLinearMap.ext
        intro v
        rfl
      rw [hEq] at hpair
      exact hpair
    let g : V → M := fun v ↦ tube (t, v)
    have hgi : MDifferentiableAt 𝓘(ℝ, V) Iₛ g x := by
      have hgs : ContMDiffOn 𝓘(ℝ, V) Iₛ ∞ g ψ.target :=
        hT.comp (contDiff_const.prodMk contDiff_id).contDiffOn.contMDiffOn
          (fun _ hv ↦ ⟨mem_univ _, hv⟩)
      exact ((hgs x hxO).contMDiffAt (ψ.open_target.mem_nhds hxO)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp x
      ((sphereProductInclusion_contMDiff D (g x)).mdifferentiableAt (by simp)) hgi
    rw [mfderiv_eq_fderiv] at hcomp
    have hDer : A (t, x) a =
        mvfderiv Iₛ (sphereProductInclusion D) (g x)
          (mfderiv 𝓘(ℝ, V) Iₛ g x a) :=
      (DFunLike.congr_fun (hf'.hasFDerivAt.comp x hg).fderiv a).symm.trans
        (DFunLike.congr_fun hcomp a)
    rw [hDer, ← chordFlowChartTubeFrame_symm P hω ψ t x hxO, norm_mvfderiv_sphereProductInclusion]
  let K : Set (ℝ × V) := Icc (0 : ℝ) 1 ×ˢ closedBall 0 r
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hinj : ∀ q ∈ K, Injective (A q) := by
    rintro ⟨t, x⟩ hq
    have hx := hball hq.2
    apply (injective_iff_map_eq_zero (A (t, x)).toLinearMap).2
    intro v hv
    have h := hnorm t x hx v
    change ‖A (t, x) v‖ = _ at h
    change A (t, x) v = 0 at hv
    rw [hv, norm_zero] at h
    apply (chordFlowChartTubeFrame P hω ψ t x hx).symm.injective
    apply (tangentSpaceCastModel Iₛ (tube (t, x))).injective
    simp only [map_zero]
    exact norm_eq_zero.mp h.symm
  have hKU : K ⊆ U := fun _ hq ↦ ⟨mem_univ _, hball hq.2⟩
  obtain ⟨C, hC, hb⟩ := exists_norm_bounds_of_compact_injective_family hK A (hAc.mono hKU) hinj
  refine ⟨C, hC, ?_⟩
  intro t ht q hq v
  let e := chordFlowChartTubeFrame P hω ψ t q (hball hq)
  have h := hb (t, q) ⟨ht, hq⟩ (e v)
  have hn := hnorm t q (hball hq) (e v)
  change ‖A (t, q) (e v)‖ = ‖tangentSpaceCastModel Iₛ (tube (t, q)) (e.symm (e v))‖ at hn
  rw [e.symm_apply_apply] at hn
  rw [hn] at h
  exact ⟨h.2, h.1⟩

end JainFirst.Floer.V4
