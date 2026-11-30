module

public import JainFirst.BoundaryBootstrap
public import JainFirst.BoundaryBootstrapChainRule
public import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Sobolev.Local.Morrey.HalfDisc

/-!
# Local weak graph changes and smooth regularity at an adapted edge
-/

public noncomputable section

open Complex Function MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false

section WeakGraph

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {Ω : Opens ℂ} {p : ℝ≥0}
  {u : ℂ → E} {J : ℂ → E → E →L[ℝ] E} {η : ℂ → E → E}
  {J' : ℂ → F → F →L[ℝ] F} {η' : ℂ → F → F} {g : ℂ × E → F}
  {W : Set (ℂ × E)}

local notation "Half" => Set.inter (Ω : Set ℂ) (Set.preimage Complex.im (Set.Ici 0))

/-- Carry a weak half-domain equation through a position-dependent coordinate
change. The graph chain rule fixes the two directional derivatives on the
interior. Local Sobolev composition controls them up to the actual edge. -/
theorem isWeakCauchyRiemannOn_comp_graph_halfPlane
    (hp : 2 < p) (h : IsWeakCauchyRiemannOn p Half J η u)
    (hW : IsOpen W) (hg : ContDiffOn ℝ 1 g (W ∩ {q | 0 ≤ q.1.im}))
    (hgraph : ∀ z ∈ Half, (z, u z) ∈ W)
    (hcalc : ∀ z ∈ interior Half, ∀ a b : E,
      a + J z (u z) b = η z (u z) →
      fderiv ℝ g (z, u z) (1, a) +
          J' z (g (z, u z)) (fderiv ℝ g (z, u z) (I, b)) = η' z (g (z, u z))) :
    IsWeakCauchyRiemannOn p Half J' η' (fun z ↦ g (z, u z)) := by
  let v : ℂ → F := fun z ↦ g (z, u z)
  have hc : ContinuousOn v Half :=
    hg.continuousOn.comp (continuousOn_id.prodMk h.continuousOn)
      (fun z hz ↦ ⟨hgraph z hz, hz.2⟩)
  have hSob : MemWkpLoc p Half 1 v :=
    h.memWkpLoc_one.contDiffOn_comp_graph_succ_halfPlane (k := 0)
      hp h.continuousOn hW hg hgraph
  obtain ⟨_, _, D, hD, _, hEq⟩ := isWeakCauchyRiemannOn_iff.1 h
  let W' : Set (ℂ × E) := W ∩ {q | 0 < q.1.im}
  have hW' : IsOpen W' :=
    hW.inter (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst))
  have hgraph' : ∀ z ∈ interior Half, (z, u z) ∈ W' := by
    intro z hz
    refine ⟨hgraph z (interior_subset hz), ?_⟩
    exact ((interior_inter_setOf_im_nonneg Ω.isOpen).subset hz).2
  let D' : ℂ → ℂ →L[ℝ] F := fun z ↦
    (fderiv ℝ g (z, u z)).comp ((ContinuousLinearMap.id ℝ ℂ).prod (D z))
  have hsub : W' ⊆ W ∩ {q | 0 ≤ q.1.im} := fun w hw ↦
    ⟨hw.1, show 0 ≤ w.1.im from (show 0 < w.1.im from hw.2).le⟩
  have hD' : HasWeakFDerivOn volume (Opens.interior Half) v D' :=
    hD.contDiffOn_comp_graph (h.continuousOn.mono interior_subset) hW'
      (hg.mono hsub) hgraph'
  refine isWeakCauchyRiemannOn_iff_forall_hasWeakFDerivOn.2 ⟨hc, hSob, ?_⟩
  intro Dv hDv
  filter_upwards [hEq, hDv.ae_eq hD', ae_restrict_mem measurableSet_interior] with z hz hd hzi
  rw [hd]
  exact hcalc z hzi (D z 1) (D z I) hz

end WeakGraph

section Regularity

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens ℂ} {W : Set (ℂ × (F × F))}
  {J : ℂ → F × F → (F × F) →L[ℝ] (F × F)} {η : ℂ → F × F → F × F}
  {u : ℂ → F × F}

local notation "Half" => Set.inter (Ω : Set ℂ) (Set.preimage Complex.im (Set.Ici 0))

/-- The product-adapted bootstrap gives smoothness of the actual continuous
representative, including its values on the real axis. -/
theorem contDiffOn_of_isWeakCauchyRiemannOn_halfPlane_prod
    (hW : IsOpen W)
    (hJ : ContDiffOn ℝ ∞ (fun q : ℂ × (F × F) ↦ J q.1 q.2) (W ∩ {q | 0 ≤ q.1.im}))
    (hη : ContDiffOn ℝ ∞ (fun q : ℂ × (F × F) ↦ η q.1 q.2) (W ∩ {q | 0 ≤ q.1.im}))
    (hgraph : ∀ z ∈ Half, (z, u z) ∈ W)
    (hJ2 : ∀ᵐ z ∂volume.restrict Half, J z (u z) * J z (u z) = -1)
    (htrace : ∀ s : ℝ, (s : ℂ) ∈ Ω → (u s).2 = 0)
    (hstd : ∀ s : ℝ, (s : ℂ) ∈ Ω →
      J s (u s) = (-ContinuousLinearMap.snd ℝ F F).prod (ContinuousLinearMap.fst ℝ F F))
    (h : IsWeakCauchyRiemannOn 4 Half J η u) :
    ContDiffOn ℝ ∞ u Half := by
  apply contDiffOn_infty.2
  intro k
  have hs : MemWkpLoc 3 Half (k + 1) u :=
    memWkpLoc_of_isWeakCauchyRiemannOn_halfPlane_prod (Ω := Ω) (W' := W)
      (p := 3) (ℓ := k) (by norm_num) (by norm_num) hW
      (hJ.of_le (by simp)) (hη.of_le (by simp)) hgraph hJ2 htrace hstd
      (h.mono_exponent (by norm_num))
  obtain ⟨V, hV, _, v, hv, hae⟩ :=
    hs.exists_contDiffOn_ae_eq_inter_setOf_im_nonneg (by norm_num)
  exact (hv.mono hV).congr (Measure.eqOn_of_ae_eq hae h.continuousOn
    (hv.continuousOn.mono hV) (subset_closure_interior_inter_setOf_im_nonneg Ω.isOpen))

end Regularity

end JainFirst.Native.StripAnalysis

