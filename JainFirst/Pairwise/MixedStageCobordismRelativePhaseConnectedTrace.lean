module

public import JainFirst.Pairwise.CobordismFixedBoundaryRetraction
public import JainFirst.Floer.CompactStripShift
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-! Compact-local connected trace neighborhoods for the actual fixed
boundary embeddings. No global compactness of the cylindrical branes is
presumed. A literal ambient segment is read by the true retraction. -/

public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

open Floer

variable {X N M B H W : Type} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace N] [Nonempty N] [TopologicalSpace M]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] [ChartedSpace H N]
  {J : ModelWithCorners ℝ B H} [J.Boundaryless] [IsManifold J ∞ N]

/-- Every sufficiently close actual brane point can be joined to the
reference point along an actual brane path staying within the prescribed
ambient radius. The allowed closeness is uniform over the compact family
of centres, even when the fixed brane is not globally compact. -/
theorem exists_mixedStageCobordismRelativePhase_connectedTraceNeighborhood
    (e : SmoothEmbedding J 𝓘(ℝ, W) ∞ N W) {i : M → W} (hi : Continuous i)
    {j : N → M} (hj : Continuous j) (he : ∀ x, e x = i (j x))
    (p : C(X,M)) (hp : ∀ q : X, p q ∈ range j)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε > (0 : ℝ), ∀ (q : X) (y : M), y ∈ range j → ‖i y - i (p q)‖ < ε →
      ∃ S : Set M, IsConnected S ∧ S ⊆ range j ∧ p q ∈ S ∧ y ∈ S ∧
        ∀ z ∈ S, ‖i z - i (p q)‖ < ρ := by
  let c : C(X,W) := ⟨i ∘ p,hi.comp p.continuous⟩
  let K := range c
  have hK : IsCompact K := isCompact_range c.continuous
  have hKe : K ⊆ range e := by
    rintro _ ⟨q,rfl⟩
    obtain ⟨x,hx⟩ := hp q
    exact ⟨x,(he x).trans (congrArg i hx)⟩
  obtain ⟨U,r,R,hU,hKU,hr,hid,hR,hRet⟩ :=
    exists_cobordismFixedBoundary_ambientRetraction_readout e hK hKe
  let O : Set (W × W) := {w | w.1 + w.2 ∈ U ∧ ‖R (w.1 + w.2) - w.1‖ < ρ}
  have hadd : Continuous (fun w : W × W ↦ w.1 + w.2) := continuous_fst.add continuous_snd
  have hO : IsOpen O := (hU.preimage hadd).inter
    (isOpen_lt ((hR.continuous.comp hadd).sub continuous_fst).norm continuous_const)
  have hKO : K ×ˢ ({0} : Set W) ⊆ O := by
    rintro ⟨x,d⟩ ⟨hx,hd⟩
    change d = (0 : W) at hd
    subst d
    change x ∈ K at hx
    obtain ⟨b,hb⟩ := hKe hx
    refine ⟨by simpa using hKU hx,?_⟩
    have hFix : R x = x := by
      rw [hRet (hKU hx),Function.comp_apply,← hb,hid]
    change ‖R (x + 0) - x‖ < ρ
    rw [add_zero,hFix,sub_self,norm_zero]
    exact hρ
  have hK₀ : IsCompact (K ×ˢ ({0} : Set W)) := hK.prod isCompact_singleton
  obtain ⟨ε,hε,hεO⟩ := hK₀.exists_thickening_subset_open hO hKO
  have hInto (q : X) (d : W) (hd : ‖d‖ < ε) : (c q,d) ∈ O := by
    apply hεO
    refine mem_thickening_iff.mpr ⟨(c q,0),⟨mem_range_self q,mem_singleton _⟩,?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg,dist_zero_right]
    exact hd
  refine ⟨ε,hε,?_⟩
  intro q y hy hyNear
  let d : W := i y - c q
  let ℓ (t : ChordInterval) : W := c q + (t : ℝ) • d
  have hℓ : Continuous ℓ := continuous_const.add (continuous_subtype_val.smul continuous_const)
  have hIn (t : ChordInterval) : (c q,(t : ℝ) • d) ∈ O := by
    apply hInto
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt hyNear
  have hℓU (t : ChordInterval) : ℓ t ∈ U := (hIn t).1
  let γ (t : ChordInterval) : M := j (r (ℓ t))
  have hγ : Continuous γ := hj.comp (hr.continuousOn.comp_continuous hℓ hℓU)
  let : ConnectedSpace ChordInterval := isConnected_iff_connectedSpace.mp
    (isConnected_Icc (show (0 : ℝ) ≤ 1 from zero_le_one))
  obtain ⟨x,hx⟩ := hp q
  obtain ⟨x',hx'⟩ := hy
  have hStart : ℓ chordStart = e x := by
    change i (p q) + (0 : ℝ) • d = _
    rw [zero_smul,add_zero,he,hx]
  have hFinish : ℓ chordFinish = e x' := by
    change c q + (1 : ℝ) • d = _
    rw [one_smul,he,hx']
    dsimp only [d]
    abel
  have hStart' : γ chordStart = p q := by
    change j (r (ℓ chordStart)) = _
    rw [hStart,hid,hx]
  have hFinish' : γ chordFinish = y := by
    change j (r (ℓ chordFinish)) = _
    rw [hFinish,hid,hx']
  refine ⟨range γ,isConnected_range hγ,?_,⟨chordStart,hStart'⟩,⟨chordFinish,hFinish'⟩,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨r (ℓ t),rfl⟩
  · rintro _ ⟨t,rfl⟩
    have h := (hIn t).2
    change ‖R (ℓ t) - c q‖ < ρ at h
    rw [hRet (hℓU t),Function.comp_apply,he] at h
    exact h

end JainFirst.Pairwise
