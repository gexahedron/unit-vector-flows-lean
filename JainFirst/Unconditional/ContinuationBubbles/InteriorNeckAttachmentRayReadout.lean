module

public import JainFirst.HigherConvergenceBasic
public import JainFirst.StableExtraction3PlaneRescaling

/-! 
The parent samples used on an annular neck follow the *true* drifting child
centre. These lemmas read their values directly from the actual two affine
rescaling limits rather than assuming convergence on an unrelated fixed ray.
-/

@[expose] public noncomputable section

open Complex Filter Function Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open StableExtraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Exact conversion from a ray based at the true child centre to the
coordinates of the genuinely chosen parent rescaling. -/
theorem planeRescale_at_drifting_center (d c : ℂ) {ρ : ℝ} (hρ : ρ ≠ 0) (t : ℝ) :
    planeRescale d ρ ((c-d)/(ρ : ℂ) + (t : ℂ)) = c + ((ρ*t : ℝ) : ℂ) := by
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  rw [planeRescale, real_smul, mul_add, mul_comm (ρ : ℂ) ((c - d) / (ρ : ℂ)),
    div_mul_cancel₀ _ hρc, ofReal_mul]
  ring

/-- Locally uniform convergence in the punctured parent chart gives
convergence at each fixed neck ray point based at the drifting actual child
centre. No uniformity as that parent ray point approaches the puncture is
used. -/
theorem tendsto_parent_affine_neck_ray
    {M : Type*} [PseudoMetricSpace M] {u : ℕ → ℂ → M} {parent : ℂ → M}
    {d c : ℕ → ℂ} {ρ : ℕ → ℝ} {a : ℂ} {V : Set ℂ}
    (hV : IsOpen V) (hρ : ∀ n, ρ n ≠ 0)
    (hCenters : Tendsto (fun n ↦ (c n-d n)/(ρ n : ℂ)) atTop (𝓝 a))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ u n ∘ planeRescale (d n) (ρ n)) parent atTop V)
    (hPar : ContinuousOn parent V) {t : ℝ} (ht : a+(t : ℂ) ∈ V) :
    Tendsto (fun n ↦ u n (c n + ((ρ n*t : ℝ) : ℂ))) atTop (𝓝 (parent (a+(t : ℂ)))) := by
  let x : ℕ → ℂ := fun n ↦ (c n-d n)/(ρ n : ℂ)+(t : ℂ)
  have hx : Tendsto x atTop (𝓝 (a+(t : ℂ))) := hCenters.add_const (t : ℂ)
  have hxV : Tendsto x atTop (𝓝[V] (a+(t : ℂ))) :=
    tendsto_nhdsWithin_iff.2 ⟨hx,hx.eventually (hV.mem_nhds ht)⟩
  have hj := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn ht hval (hPar _ ht)
  simpa only [Function.comp_def, id_eq, x, planeRescale_at_drifting_center _ _ (hρ _) _] using
    hj.comp (tendsto_id.prodMk hxV)

/-- Locally uniform convergence in the child chart gives convergence at
each actual inner neck ray point, with no uniform convergence to infinity
required of the sequence. -/
theorem tendsto_child_affine_neck_ray
    {M : Type*} [PseudoMetricSpace M] {u : ℕ → ℂ → M} {child : ℂ → M}
    {c : ℕ → ℂ} {ε : ℕ → ℝ} {V : Set ℂ}
    (hval : TendstoLocallyUniformlyOn (fun n ↦ u n ∘ planeRescale (c n) (ε n)) child atTop V)
    {R : ℝ} (hR : (R : ℂ) ∈ V) :
    Tendsto (fun n ↦ u n (c n + ((ε n*R : ℝ) : ℂ))) atTop (𝓝 (child (R : ℂ))) := by
  simpa only [Function.comp_def, planeRescale, real_smul, ofReal_mul] using
    hval.tendsto_at hR

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.tendsto_parent_affine_neck_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.tendsto_parent_affine_neck_ray

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.tendsto_child_affine_neck_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.tendsto_child_affine_neck_ray
