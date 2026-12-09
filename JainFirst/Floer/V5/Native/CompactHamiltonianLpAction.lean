module

public import JainFirst.Floer.V5.Native.CompactHamiltonianSeedDerivatives
public import JainFirst.Floer.V5.Native.CompactSupportedLpAction
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Banach
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! Smooth native feature pullback followed by a continuous coefficient on
a compact source window acts continuously from actual (C^1) seeds to (L^p). -/

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology TauCeti.ManifoldWeakWhitney

public noncomputable section

namespace JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false

variable {E H M F Q α B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [LocallyCompactSpace E] [TopologicalSpace H] [LocallyCompactSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : Set α}

local notation "Field" => C^1⟮I, M; 𝓘(ℝ,F), F⟯

set_option maxHeartbeats 2700000 in
/-- First derivatives in native features, followed by any continuous
physical coefficient on the original compact source, give a continuous
action from the compact manifold's (C^1) topology into the original (L^p). -/
theorem exists_compactHamiltonianLpAction
    (hK : IsCompact K) (hKm : MeasurableSet K) (hKμ : μ K < ⊤)
    {U : Set Q} (hU : IsOpen U) (g : Q → M)
    (hg : ContMDiffOn 𝓘(ℝ,Q) I ∞ g U)
    (u : α → Q) (hu : ContinuousOn u K) (huU : MapsTo u K U)
    (L : α → (Q →L[ℝ] F) →L[ℝ] B) (hL : ContinuousOn L K) :
    ∃ T : Field → Lp B p μ, Continuous T ∧
      ∀ f, ⇑(T f) =ᵐ[μ] K.indicator (fun z ↦ L z (fderiv ℝ (f ∘ g) (u z))) := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨N,c,A,hA⟩ := exists_finite_compact_chart_cover (I := I) (M := M)
  let : NormedAddCommGroup Field := ContMDiffMap.finiteAtlasNormedAddCommGroup (F := F) 1 hA
  let : NormedSpace ℝ Field := ContMDiffMap.finiteAtlasNormedSpace (F := F) 1 hA
  obtain ⟨C,hC,hDiff⟩ := exists_pullback_fderiv_bound_on_compact (F := F) c A hA g hU
    (hK.image_of_continuousOn hu) (image_subset_iff.2 huU) hg
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn (f := L) hL
  let a (f : Field) (z : α) := L z (fderiv ℝ (f ∘ g) (u z))
  have hSmooth (f : Field) (q : Q) (hq : q ∈ U) : ContDiffAt ℝ 1 (f ∘ g) q :=
    (((f.contMDiff.comp_contMDiffOn (hg.of_le (by simp))) q hq).contMDiffAt (hU.mem_nhds hq)).contDiffAt
  have hCont (f : Field) : ContinuousOn (a f) K := by
    have hf : ContinuousOn (fderiv ℝ (f ∘ g)) U :=
      fun q hq ↦ ((hSmooth f q hq).continuousAt_fderiv one_ne_zero).continuousWithinAt
    exact hL.clm_apply (hf.comp hu huU)
  have hBound (f : Field) (z : α) (hz : z ∈ K) : ‖a f z‖ ≤ (max D 0 * C) * ‖f‖ := by
    have hDz : ‖L z‖ ≤ max D 0 := (hD z hz).trans (le_max_left _ _)
    have hDer : ‖fderiv ℝ (f ∘ g) (u z)‖ ≤ C * ‖f‖ := by
      rw [ContMDiffMap.norm_finiteAtlas 1 hA]
      exact hDiff (u z) (mem_image_of_mem _ hz) f
    exact ((L z).le_opNorm _).trans
      ((mul_le_mul hDz hDer (norm_nonneg _) (le_max_right _ _)).trans_eq (by ring))
  have hAdd (f₁ f₂ : Field) (z : α) (hz : z ∈ K) : a (f₁+f₂) z = a f₁ z + a f₂ z := by
    have hf₁ := ((hSmooth f₁ (u z) (huU hz)).differentiableAt one_ne_zero).hasFDerivAt
    have hf₂ := ((hSmooth f₂ (u z) (huU hz)).differentiableAt one_ne_zero).hasFDerivAt
    have h := (hf₁.add hf₂).fderiv
    change L z (fderiv ℝ ((f₁ ∘ g) + (f₂ ∘ g)) (u z)) = _
    rw [h,map_add]
  have hSmul (t : ℝ) (f : Field) (z : α) (hz : z ∈ K) : a (t • f) z = t • a f z := by
    have hf := ((hSmooth f (u z) (huU hz)).differentiableAt one_ne_zero).hasFDerivAt
    have h := (hf.const_smul t).fderiv
    change L z (fderiv ℝ (t • (f ∘ g)) (u z)) = _
    rw [h,map_smul]
  obtain ⟨T,hT⟩ := exists_compactSupportedLpAction (p := p) hK hKm hKμ a hCont hAdd hSmul
    (mul_nonneg (le_max_right _ _) hC) hBound
  exact ⟨T,T.continuous,hT⟩

end JainFirst.Floer.V5.Native

