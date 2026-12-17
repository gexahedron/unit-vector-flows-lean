module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Smooth compact convergence of actual parameter slices

Joint smoothness on a neighbourhood of the limiting slice gives compact
convergence of its spatial Taylor maps, including within derivatives on a
closed source with unique differentials.
-/

public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem slice_derivative {G : P × E → F} {U : Set (P × E)} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) {p : P} {x : E} (hpx : (p, x) ∈ U) {S : Set E}
    (hS : UniqueDiffOn ℝ S) (hx : x ∈ S) (k : ℕ) :
    iteratedFDerivWithin ℝ k (fun z ↦ G (p, z)) S x =
      (iteratedFDerivWithin ℝ k G U (p, x)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inr ℝ P E) := by
  let g := ContinuousLinearMap.inr ℝ P E
  let T : P × E → P × E := fun z ↦ (p, 0) + z
  let V := T ⁻¹' U
  have hT : ContDiff ℝ ∞ T := contDiff_const.add contDiff_id
  have hV : IsOpen V := hU.preimage hT.continuous
  have hVG : ContDiffOn ℝ ∞ (G ∘ T) V :=
    hG.comp hT.contDiffOn (mapsTo_preimage _ _)
  have hg : g x ∈ V := by simpa [g, V, T] using hpx
  have hslice : (G ∘ T) ∘ g = (fun z ↦ G (p, z)) := by
    funext z
    simp [T, g]
  have hW : IsOpen (g ⁻¹' V) := hV.preimage g.continuous
  have hcont : ContDiffAt ℝ ∞ ((G ∘ T) ∘ g) x :=
    ((hVG.comp_continuousLinearMap g) x hg).contDiffAt (hW.mem_nhds hg)
  have hDer := g.iteratedFDerivWithin_comp_right hVG hV.uniqueDiffOn hW.uniqueDiffOn hg
    (show (↑k : ℕ∞ω) ≤ ∞ by simp)
  rw [← hslice]
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hS (hcont.of_le (by simp)) hx,
    ← iteratedFDerivWithin_eq_iteratedFDeriv hW.uniqueDiffOn (hcont.of_le (by simp)) hg, hDer]
  have hgCont : ContDiffAt ℝ ∞ (G ∘ T) (g x) := (hVG _ hg).contDiffAt (hV.mem_nhds hg)
  have hpCont : ContDiffAt ℝ ∞ G (p, x) := (hG _ hpx).contDiffAt (hU.mem_nhds hpx)
  congr 1
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn (hgCont.of_le (by simp)) hg,
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn (hpCont.of_le (by simp)) hpx]
  simpa [T, g, comp_def] using
    (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := G) k (p, (0 : E)) (g x))

/-- Joint smoothness gives convergence of the actual within derivatives in
the spatial variable, uniformly on any compact subset of the limiting slice. -/
theorem joint_smooth_iteratedFDerivWithin_tendstoUniformlyOn
    {G : P × E → F} {U : Set (P × E)} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    {q : ℕ → P} {p : P} (hq : Tendsto q atTop (𝓝 p)) {S K : Set E}
    (hS : UniqueDiffOn ℝ S) (hK : IsCompact K) (hKS : K ⊆ S) (hKU : ∀ z ∈ K, (p, z) ∈ U)
    (k : ℕ) :
    TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (fun z ↦ G (q n, z)) S)
      (iteratedFDerivWithin ℝ k (fun z ↦ G (p, z)) S) atTop K := by
  let g := ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
    (fun _ : Fin k ↦ ContinuousLinearMap.inr ℝ P E)
  let A := g ∘ iteratedFDerivWithin ℝ k G U
  have hA : ContinuousOn A U :=
    g.continuous.comp_continuousOn (hG.continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn)
  have hc : TendstoUniformlyOn (fun n z ↦ A (q n, z)) (fun z ↦ A (p, z)) atTop K := by
    apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro z hz
    have hp : Tendsto (fun v : ℕ × E ↦ (q v.1, v.2)) (atTop ×ˢ 𝓝[K] z) (𝓝 (p, z)) :=
      (hq.comp tendsto_fst).prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
    have ht : Tendsto (fun v : ℕ × E ↦ (p, v.2)) (atTop ×ˢ 𝓝[K] z) (𝓝 (p, z)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
    have h := (hA.continuousAt (hU.mem_nhds (hKU z hz))).tendsto
    exact ((h.comp ht).prodMk_nhds (h.comp hp)).mono_right (nhds_le_uniformity _)
  have he : ∀ᶠ n in atTop, ∀ z ∈ K, (q n, z) ∈ U :=
    hq.eventually (hK.eventually_forall_of_forall_eventually
      (P := fun a z ↦ (a, z) ∈ U) (fun z hz ↦ hU.mem_nhds (hKU z hz)))
  refine (hc.congr (he.mono fun n hn z hz ↦ ?_)).congr_right (fun z hz ↦ ?_)
  · exact (slice_derivative hU hG (hn z hz) hS (hKS hz) k).symm
  · exact (slice_derivative hU hG (hKU z hz) hS (hKS hz) k).symm

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
