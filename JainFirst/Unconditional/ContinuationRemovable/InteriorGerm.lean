module

public import JainFirst.Unconditional.ContinuationRemovable.InteriorNative
public import JainFirst.Unconditional.ContinuationRemovable.RemovalOutcome

/-! One true interior removal germ for an arbitrary actual native packet.
The finite concentration set only chooses an isolated source disc. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "L" => Complex.equivRealProdCLM

variable {E H M Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M}

/-- Actual interior removal on an isolated true Euclidean disc. The
removable value comes from the original graph and the same compact target.
Both original boundary-trace implications are vacuous at this interior point. -/
theorem native_interior_puncture_germ
    (hω : form.IsSymplectic) {D : ContinuationData form}
    {e : R2 × M → Y} (he : IsEmbedding e)
    (heS : ContMDiff (ModelWithCorners.prod IR I) 𝓘(ℝ,Y) ∞ e)
    {lo hi : ℝ → Set M} {K : Set M} {Z : Finset R2} {v : R2 → M}
    (hInput : NativePunctureRemovalInput D lo hi K Z v) {p : R2} (hp : p ∈ openStrip) :
    NativePunctureRemovalGerm D lo hi K v p := by
  classical
  let z₀ : ℂ := Complex.equivRealProdCLM.symm p
  have hc : L z₀ = p := ContinuousLinearEquiv.apply_symm_apply Complex.equivRealProdCLM p
  let V := openStrip \ ((Z : Set R2) \ {p})
  have hV : IsOpen V :=
    (isOpen_Ioo.preimage continuous_snd).sdiff (Z.finite_toSet.sdiff (t := {p})).isClosed
  have hz₀ : z₀ ∈ L ⁻¹' V := by
    change L z₀ ∈ V
    rw [hc]
    exact ⟨hp,fun h ↦ h.2 (mem_singleton p)⟩
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.1 (hV.preimage Complex.equivRealProdCLM.continuous) z₀ hz₀
  have hOpen : IsOpen (L '' ball z₀ r) := Complex.equivRealProdCLM.toHomeomorph.isOpenMap _ isOpen_ball
  have hCenter : p ∈ L '' ball z₀ r := ⟨z₀,mem_ball_self hr,hc⟩
  have hSub : L '' (ball z₀ r \ {z₀}) ⊆ openStrip \ (Z : Set R2) := by
    rintro _ ⟨z,hz,rfl⟩
    have hx : L z ∈ V := hBall hz.1
    refine ⟨hx.1,fun h ↦ hx.2 ⟨h,?_⟩⟩
    intro heq
    exact hz.2 (mem_singleton_iff.2 (Complex.equivRealProdCLM.injective
      ((mem_singleton_iff.1 heq).trans hc.symm)))
  have hClosed : L '' (ball z₀ r \ {z₀}) ⊆ closedStrip \ (Z : Set R2) :=
    fun _ hq ↦ ⟨Ioo_subset_Icc_self (hSub hq).1,(hSub hq).2⟩
  obtain ⟨x,hx,_,hs,heq⟩ :=
    exists_interior_continuation_filling hω D he heS hInput.target_compact hr
      ((hInput.smooth_off.of_le (by norm_num)).mono hClosed)
      (fun q hq ↦ hInput.equation_off q (hSub hq))
      (fun _ hq ↦ hInput.confined_off (hClosed hq))
      (hInput.finite_energy.mono_set fun _ hq ↦ (hClosed hq).1)
  rw [hc] at hs heq
  refine ⟨L '' ball z₀ r,Function.update v p x,hOpen,hCenter,hs.mono inter_subset_right,
    ?_,fun _ ↦ heq p hCenter,?_,?_,?_⟩
  · intro q hq
    exact Function.update_of_ne (fun heq' ↦ hq.2 (mem_singleton_iff.2 heq')) _ _
  · intro hp₀
    exact (hp.1.ne' hp₀).elim
  · intro hp₁
    exact (hp.2.ne hp₁).elim
  · simpa only [Function.update_self] using hx

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.native_interior_puncture_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.native_interior_puncture_germ
