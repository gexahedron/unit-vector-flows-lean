module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentBoundary
public import JainFirst.Unconditional.ContinuationBubbles.RescalingReadback

/-! Raw graph convergence reads back the actual compact approximating
maps on both affine rays. The real ray reaches the genuine sphere/disc
infinity mark; no convergence to infinity of the approximants is assumed. -/

@[expose] public noncomputable section

open Bornology Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralEquationPassage
  StableExtraction StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5700000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Y" => (Dart E → Vec3)
local notation "ι" => sphereProductInclusion (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- Project the actual original embedded graph; no new rescaled maps
and no convergence assertion at the deleted parent puncture. -/
theorem compact_affine_values_physical_readback
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (A : ℕ → ℂ → ℂ) {Γ : ℂ → R2 × X}
    {U : Set ℂ}
    (h : let e : R2 × X → R2 × Y := Prod.map id ι
      TendstoLocallyUniformlyOn
        (fun n ↦ e ∘ compactSelectedPhysicalGraph u σ s n ∘ A n) (e ∘ Γ) atTop U) :
    TendstoLocallyUniformlyOn
      (fun n ↦ selectedBubbleWindowMap u σ s n ∘ L ∘ A n) (Prod.snd ∘ Γ) atTop U := by
  apply Metric.tendstoLocallyUniformlyOn_iff.2
  intro ε hε z hz
  obtain ⟨Q,hQ,hD⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 h ε hε z hz
  refine ⟨Q,hQ,hD.mono fun n hn y hy ↦ ?_⟩
  have hY := hn y hy
  rw [dist_comm] at hY ⊢
  let x₁ := selectedBubbleWindowMap u σ s n (L (A n y))
  let x₂ := (Γ y).2
  change dist x₁ x₂ < ε
  have hι := (sphereProductInclusion_isometry (Dart E)).dist_eq x₁ x₂
  rw [← hι]
  have hd : dist (ι x₁) (ι x₂) ≤
      dist ((L (A n y),ι x₁) : R2 × Y) ((Γ y).1,ι x₂) := by
    rw [Prod.dist_eq]
    exact le_max_right _ _
  exact hd.trans_lt hY

/-- Raw signed boundary chart coordinates at the fixed real edge point. -/
def compactSignedNeckCenter (top : Bool) (p : R2) (c : ℂ) : ℂ :=
  (((if top then p.1 - c.re else c.re - p.1) : ℝ) : ℂ)

theorem compactSignedNeckCenter_real (top : Bool) (p : R2) (c : ℂ) :
    (compactSignedNeckCenter top p c).im = 0 := Complex.ofReal_im _

theorem compactSignedNeckCenter_tendsto (top : Bool) {p : R2} {c : ℕ → ℂ}
    (hc : Tendsto c atTop (𝓝 (LInv p))) :
    Tendsto (fun n ↦ compactSignedNeckCenter top p (c n)) atTop (𝓝 0) := by
  have hre : (LInv p).re = p.1 :=
    congrArg Prod.fst (Complex.equivRealProdCLM.apply_symm_apply p)
  have h := (Complex.continuous_re.tendsto _).comp hc
  rw [hre] at h
  cases top <;> simp only [compactSignedNeckCenter,Bool.false_eq_true,ite_false,ite_true]
  · have h' := h.sub (tendsto_const_nhds (x := p.1))
    rw [sub_self] at h'
    simpa only [Complex.ofReal_zero,Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp h'
  · have h' := (tendsto_const_nhds (x := p.1)).sub h
    rw [sub_self] at h'
    simpa only [Complex.ofReal_zero,Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp h'

/-- A signed neck ray is literally the corresponding original compact
half-plane chart, also for the upper edge. -/
theorem compactSignedNeck_boundaryAffine
    (top : Bool) {p : R2} (hp : p.2 = if top then 1 else 0)
    (c : ℂ) (ε : ℝ) (z : ℂ) :
    boundarySourceAffine top p (planeRescale (compactSignedNeckCenter top p c) ε z) =
      L (boundaryAffine top c.re ε z) := by
  rw [boundarySourceAffine,boundarySourceLinear_apply]
  cases top <;> apply Prod.ext
  all_goals
    simp only [compactSignedNeckCenter,planeRescale,boundaryAffine,Complex.real_smul,
      Bool.false_eq_true,ite_true,ite_false,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im,Prod.fst_add,Prod.snd_add,
      Complex.equivRealProdCLM_apply, hp]
    ring

/-- The moving parent coordinate can remain on the actual real boundary.
Convergence within that closed half-plane is enough; openness is used
only for the puncture-free relative neighborhood. -/
theorem tendsto_parent_affine_neck_ray_of_relative
    {f : ℕ → ℂ → X} {v : ℂ → X} {d c : ℕ → ℂ} {ρ : ℕ → ℝ}
    {q : ℂ} {U : Set ℂ} (hρ : ∀ n, ρ n ≠ 0)
    (hd : Tendsto (fun n ↦ (c n-d n)/(ρ n : ℂ)) atTop (𝓝 q))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ f n ∘ planeRescale (d n) (ρ n)) v atTop U)
    (hCont : ContinuousOn v U) {t : ℝ} (ht : q+(t : ℂ) ∈ U)
    (hU : ∀ᶠ n in atTop, (c n-d n)/(ρ n : ℂ) + (t : ℂ) ∈ U) :
    Tendsto (fun n ↦ f n (c n + ((ρ n*t : ℝ) : ℂ))) atTop (𝓝 (v (q+(t : ℂ)))) := by
  let r (n : ℕ) := (c n-d n)/(ρ n : ℂ) + (t : ℂ)
  have hr : Tendsto r atTop (𝓝[U] (q+(t : ℂ))) :=
    tendsto_nhdsWithin_iff.2 ⟨hd.add_const _,hU⟩
  have h := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn ht hval (hCont _ ht)
  simpa only [Function.comp_def,id_eq,r,planeRescale_at_drifting_center _ _ (hρ _) _] using
    h.comp (tendsto_id.prodMk hr)

/-- A real ray goes to the affine point at infinity, and stays on the
true real boundary when the source is a half-plane. -/
theorem compact_neck_real_ray_cobounded :
    Tendsto (fun r : ℝ ↦ (r : ℂ)) atTop (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  exact tendsto_atTop_mono (fun r ↦ (le_abs_self r).trans_eq (Complex.norm_real r).symm) tendsto_id

theorem compact_neck_real_ray_cocompact :
    Tendsto (fun r : ℝ ↦ (r : ℂ)) atTop (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact]
  exact compact_neck_real_ray_cobounded

theorem compact_neck_real_ray_halfPlane :
    Tendsto (fun r : ℝ ↦ (r : ℂ)) atTop (cobounded ℂ ⊓ 𝓟 HP) := by
  refine tendsto_inf.2 ⟨compact_neck_real_ray_cobounded,?_⟩
  exact tendsto_principal.2 (Eventually.of_forall fun r ↦ by
    change 0 ≤ (r : ℂ).im
    rw [Complex.ofReal_im])

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_affine_values_physical_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_affine_values_physical_readback

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compactSignedNeckCenter_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compactSignedNeckCenter_real

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compactSignedNeckCenter_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compactSignedNeckCenter_tendsto

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compactSignedNeck_boundaryAffine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compactSignedNeck_boundaryAffine

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.tendsto_parent_affine_neck_ray_of_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.tendsto_parent_affine_neck_ray_of_relative

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_neck_real_ray_cobounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_neck_real_ray_cobounded

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_neck_real_ray_cocompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_neck_real_ray_cocompact

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_neck_real_ray_halfPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_neck_real_ray_halfPlane

