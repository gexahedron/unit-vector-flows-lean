module

public import JainFirst.Unconditional.FixedContinuationEnergy.Slices
import all JainFirst.TangentDeterminantSection
import all JainFirst.DeterminantSquareSection
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Topology.VectorBundle.Section

/-! The determinant rays of the derivatives in the second variable
give one continuous section over the entire family. Use the same
local frame argument as in TangentDeterminantSection. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

open Bundle CategoryTheory

variable {F M W H N X : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℂ, F) 1 M]
  [IsManifold 𝓘(ℝ, F) ∞ M] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [TopologicalSpace H] {J : ModelWithCorners ℝ W H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [TopologicalSpace X]

def planeAt (J : ModelWithCorners ℝ W H) (f : ℝ × N → M) (x : ℝ × N) :
    Submodule ℝ F :=
  (mfderiv J 𝓘(ℝ, F) (fun y ↦ f (x.1,y)) x.2).toLinearMap.range

theorem family_section [NormalSpace X] [ParacompactSpace X]
    [NormalSpace (ℝ × N)] [ParacompactSpace (ℝ × N)]
    (j : C(ℝ × N,X)) (hj : Topology.IsEmbedding j) (hclosed : IsClosed (range j))
    (e : C(X,M)) (hf : ContMDiff (𝓘(ℝ).prod J) 𝓘(ℝ,F) ∞ (e ∘ j))
    (hi : ∀ x : ℝ × N, Injective (mfderiv J 𝓘(ℝ,F) (fun y ↦ e (j (x.1,y))) x.2))
    (hL : ∀ x, IsComplexRealForm (planeAt J (e ∘ j) x))
    {L₀ : Submodule ℝ F} (h₀ : IsComplexRealForm L₀) :
    ∃ σ : ∀ x : X,
        (squaredDeterminantCore (pullbackBundleCore (tangentBundleCore 𝓘(ℂ,F) M) e)).Fiber x,
      Continuous (fun x ↦ (⟨x,σ x⟩ :
        (squaredDeterminantCore (pullbackBundleCore (tangentBundleCore 𝓘(ℂ,F) M) e)).TotalSpace)) ∧
        ∀ x, (σ (j x) : ℂ) ∈ determinantSquareRay h₀ (hL x) := by
  let C := pullbackBundleCore (tangentBundleCore 𝓘(ℂ,F) M) e
  let P := TopPair.of (A := TopCat.of (ℝ × N)) (X := TopCat.of X) (TopCat.ofHom j) hj
  let : NormalSpace P.fst := inferInstanceAs (NormalSpace X)
  let : ParacompactSpace P.fst := inferInstanceAs (ParacompactSpace X)
  let : NormalSpace P.snd := inferInstanceAs (NormalSpace (ℝ × N))
  let : ParacompactSpace P.snd := inferInstanceAs (ParacompactSpace (ℝ × N))
  apply exists_determinantSquareSection (P := P) C h₀ (planeAt J (e ∘ j)) hL hclosed
  intro x₀
  change ℝ × N at x₀
  let i := C.indexAt (j x₀)
  let n := trivializationAt W (TangentSpace J) x₀.2
  let m := trivializationAt F (TangentSpace 𝓘(ℝ,F)) (e (j x₀))
  let U := (Prod.snd : ℝ × N → N) ⁻¹' n.baseSet ∩ (e ∘ j) ⁻¹' m.baseSet
  have hx₀ : x₀ ∈ U := ⟨mem_baseSet_trivializationAt _ _ _,
    mem_baseSet_trivializationAt _ _ _⟩
  refine ⟨U, ((n.open_baseSet.preimage continuous_snd).inter
    (m.open_baseSet.preimage hf.continuous)).mem_nhds hx₀, fun x hx ↦ hx.2, ?_⟩
  have hm (x : U) (v : F) : m.continuousLinearMapAt ℝ (e (j x.val)) v =
      coreChartFrame (P := P) C i (j x.val) v := by
    have hx : e (j x.val) ∈ (chartAt F (e (j x₀))).source := x.property.2
    have hxi : j x.val ∈ C.baseSet i := x.property.2
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx,
      coreChartFrame_of_mem (P := P) C hxi]
    exact DFunLike.congr_fun
      (tangentCoordChange_restrictScalars ℝ (𝕜' := ℂ) ⟨mem_chart_source F _, hx⟩) v
  let D (x : ℝ × N) : W →L[ℝ] F := (m.continuousLinearMapAt ℝ (e (j x))).comp
      ((mfderiv J 𝓘(ℝ, F) (fun y ↦ e (j (x.1,y))) x.2).comp (n.symmL ℝ x.2))
  have hDcont (v : W) : Continuous (fun x : U ↦ D x v) := by
    have ht := slice_continuous hf U (fun x ↦ n.symmL ℝ x.2 v)
      ((Trivialization.continuousOn_mk_symmL n v).comp continuous_snd.continuousOn
        (fun _ hx ↦ hx.1))
    have hc := (m.continuousOn.comp ht (fun x hx ↦ m.mem_source.2 hx.2)).snd
    have hh : ContinuousOn (fun x : ℝ × N ↦ D x v) U := by
      refine hc.congr fun x hx ↦ ?_
      exact (m.continuousLinearMapAt_apply_of_mem ℝ hx.2 _)
    exact continuousOn_iff_continuous_domRestrict.mp hh
  have hDi (x : U) : Injective (D x) := by
    change Injective ((m.continuousLinearMapAt ℝ (e (j x.val))) ∘
      (mfderiv J 𝓘(ℝ, F) (fun y ↦ e (j (x.val.1,y))) x.val.2) ∘ (n.symmL ℝ x.val.2))
    have h₁ : x.val.2 ∈ n.baseSet := x.property.1
    have h₂ : e (j x.val) ∈ m.baseSet := x.property.2
    rw [← m.coe_continuousLinearEquivAt_eq h₂,
      ← n.symm_continuousLinearEquivAt_eq h₁]
    exact (m.continuousLinearEquivAt ℝ _ h₂).injective.comp
      ((hi x.val).comp (n.continuousLinearEquivAt ℝ _ h₁).symm.injective)
  have hDrange (x : U) : (D x).toLinearMap.range = (planeAt J (e ∘ j) x.val).map
      ((coreChartFrame (P := P) C i (j x.val) : F →ₗ[ℂ] F).restrictScalars ℝ) := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨_, ⟨n.symmL ℝ x.val.2 w, rfl⟩, (hm x _).symm⟩
    · rintro ⟨q, ⟨w, rfl⟩, rfl⟩
      refine ⟨n.continuousLinearMapAt ℝ x.val.2 w, ?_⟩
      change m.continuousLinearMapAt ℝ (e (j x.val))
        (mfderiv J 𝓘(ℝ, F) (fun y ↦ e (j (x.val.1,y))) x.val.2
          (n.symmL ℝ x.val.2 (n.continuousLinearMapAt ℝ x.val.2 w))) = _
      rw [n.symmL_continuousLinearMapAt x.property.1, hm]
      rfl
  have hDL (x : U) : IsComplexRealForm (D x).toLinearMap.range := by
    rw [hDrange x]
    exact (hL x.val).map_linearEquiv _
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine (continuous_phase_range h₀ ⟨x₀, hx₀⟩ (fun x : U ↦ D x) hDcont hDi hDL).congr fun x ↦ ?_
  exact h₀.maslovPhase_congr _ _ (hDrange x)

end JainFirst.Unconditional.FixedContinuationEnergy
