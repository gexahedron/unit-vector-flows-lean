module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleExtractionPaper
public import JainFirst.Unconditional.ContinuationBubbles.DescendantWindowsBranches
public import JainFirst.Unconditional.ContinuationBubbles.RescalingRefinementsNative
public import JainFirst.Unconditional.ContinuationBubbles.MaximalPhysicalPacking

/-! Root charts of the genuine retained compact concentration sites, in
the actual original affine coordinates. Distinct points on the same level,
and all points on different ordered levels, are physically disjoint at
their larger scale. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open ContinuationCentralEquationPassage StableExtraction StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

/-- The plane uses the Hofer centre; either boundary chart uses its literal
real-axis anchor on the corresponding original strip edge. -/
def compactRootLocalAnchor (edge : Option Bool) (c : ℂ) : ℂ :=
  match edge with
  | none => c
  | some upper => descendantBoundaryAnchor upper c

def compactRootPhysicalCenter (edge : Option Bool) (a : ℝ) (c : ℂ) : ℂ :=
  (a : ℂ) + compactRootLocalAnchor edge c

def compactRootSignedScale (edge : Option Bool) (ε : ℝ) : ℝ :=
  if edge = some true then -ε else ε

theorem compactRootSignedScale_abs (edge : Option Bool) (ε : ℝ) :
    |compactRootSignedScale edge ε| = |ε| := by
  by_cases h : edge = some true <;> simp [compactRootSignedScale,h]

theorem compactRootPhysicalAffine_eq (edge : Option Bool) (a : ℝ) (c : ℂ) (ε : ℝ) (z : ℂ) :
    originalSelectedBubbleAffine edge a c ε z =
      planeRescale (compactRootPhysicalCenter edge a c) (compactRootSignedScale edge ε) z := by
  cases edge with
  | none => exact originalSelectedBubbleAffine_plane a c ε z
  | some top =>
    change (a : ℂ) + boundaryAffine top c.re ε z = _
    rw [boundaryAffine_eq_descendant_signed_plane]
    cases top <;> simp [compactRootPhysicalCenter,compactRootLocalAnchor,compactRootSignedScale,
      planeRescale,add_assoc]

/-- The selected anchor converges to the literal prescribed point even
when the Hofer centre itself approaches that edge through the interior. -/
theorem compactRootLocalAnchor_tendsto
    (edge : Option Bool) {c : ℕ → ℂ} {p : R2}
    (hc : Tendsto c atTop (𝓝 (LInv p)))
    (hp : ∀ top, edge = some top → p.2 = if top then 1 else 0) :
    Tendsto (fun n ↦ compactRootLocalAnchor edge (c n)) atTop (𝓝 (LInv p)) := by
  cases edge with
  | none => exact hc
  | some upper =>
    have hp' : (LInv p).im = (if upper then 1 else 0) :=
      (congrArg Prod.snd (Complex.equivRealProdCLM.apply_symm_apply p)).trans (hp upper rfl)
    have ht : Tendsto (fun n ↦ ((c n).re : ℂ)) atTop (𝓝 (((LInv p).re : ℝ) : ℂ)) :=
      ((Complex.continuous_ofReal.comp Complex.continuous_re).tendsto _).comp hc
    cases upper with
    | false =>
      have he : (((LInv p).re : ℝ) : ℂ) = LInv p := by
        apply Complex.ext <;> simp_all
      simpa only [compactRootLocalAnchor,descendantBoundaryAnchor,Bool.false_eq_true,ite_false,he] using ht
    | true =>
      have he : (((LInv p).re : ℝ) : ℂ) + Complex.I = LInv p := by
        apply Complex.ext <;> simp_all
      simpa only [compactRootLocalAnchor,descendantBoundaryAnchor,ite_true,he] using ht.add_const Complex.I

/-- A positive absolute physical separation dominates two vanishing signed
scales. This auxiliary argument uses no trace or descendant premise. -/
private theorem root_quotient_tendsto_atTop
    {c d : ℕ → ℂ} {r s : ℕ → ℝ} {D : ℝ}
    (hD : 0 < D) (hd : ∀ᶠ n in atTop, D ≤ dist (c n) (d n))
    (hR : Tendsto (fun n ↦ |r n|) atTop (𝓝 0)) (hS : Tendsto (fun n ↦ |s n|) atTop (𝓝 0))
    (hr : ∀ᶠ n in atTop, r n ≠ 0) :
    Tendsto (fun n ↦ dist (c n) (d n) / max |r n| |s n|) atTop atTop := by
  have hMax : Tendsto (fun n ↦ max |r n| |s n|) atTop (𝓝 0) := by
    simpa only [max_self] using hR.max hS
  apply Filter.tendsto_atTop.2
  intro B
  let M := max B 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [hd,hr,hMax.eventually (Iio_mem_nhds (div_pos hD hM))] with n hn hrn hs
  have ht : 0 < max |r n| |s n| := (abs_pos.2 hrn).trans_le (le_max_left _ _)
  apply (le_max_left B 1).trans ((le_div_iff₀ ht).2 ?_)
  exact (mul_comm M _).trans_le (((lt_div_iff₀ hM).1 hs).le.trans hn)

private theorem root_physical_dist_of_escaping_different
    {a b : ℕ → ℝ} {c d : ℕ → ℂ} {p q : ℂ}
    (hc : Tendsto c atTop (𝓝 p)) (hd : Tendsto d atTop (𝓝 q))
    (hgap : Tendsto (fun n ↦ |a n - b n|) atTop atTop) :
    Tendsto (fun n ↦ dist ((a n : ℂ) + c n) ((b n : ℂ) + d n)) atTop atTop := by
  have hconv : Tendsto (fun n ↦ |(c n).re - (d n).re|) atTop (𝓝 |p.re - q.re|) :=
    (((Complex.continuous_re.tendsto p).comp hc).sub ((Complex.continuous_re.tendsto q).comp hd)).abs
  let B := |p.re - q.re| + 1
  have hB : ∀ᶠ n in atTop, |(c n).re - (d n).re| < B := hconv.eventually (Iio_mem_nhds (by dsimp [B]; linarith))
  apply Filter.tendsto_atTop.2
  intro t
  filter_upwards [hgap.eventually_ge_atTop (t+B),hB] with n hn hn'
  have htri : |a n - b n| ≤
      |a n - b n + ((c n).re - (d n).re)| + |(c n).re - (d n).re| := by
    let W := (c n).re - (d n).re
    have h := abs_add_le (a n - b n + W) (-W)
    rwa [add_neg_cancel_right,abs_neg] at h
  have hRe := Complex.abs_re_le_norm (((a n : ℂ) + c n) - ((b n : ℂ) + d n))
  rw [Complex.sub_re,Complex.add_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re] at hRe
  have hE : a n - b n + ((c n).re - (d n).re) = a n + (c n).re - (b n + (d n).re) := by ring
  rw [hE] at htri
  rw [dist_eq_norm]
  linarith

/-- Root separation directly on the ordered full physical shifts in one
common sequence. There is no inference about descendants or equality of
a root's value at infinity with a filled level. -/
theorem compact_ordered_root_charts_distant
    {N : ℕ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {F : ContinuationCentreFamily Pred N}
    (S : OrderedCentreRefinement F)
    {i j : Fin (N+1)} {p q : R2}
    (hDifferent : i ≠ j ∨ p ≠ q)
    (edge₀ edge₁ : Option Bool)
    (hEdge₀ : ∀ top, edge₀ = some top → p.2 = if top then 1 else 0)
    (hEdge₁ : ∀ top, edge₁ = some top → q.2 = if top then 1 else 0)
    {c d : ℕ → ℂ} {ε η : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 (LInv p))) (hd : Tendsto d atTop (𝓝 (LInv q)))
    (hε : ∀ n, 0 < ε n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hη₀ : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n ↦
      dist (compactRootPhysicalCenter edge₀ (S.centre i n) (c n))
        (compactRootPhysicalCenter edge₁ (S.centre j n) (d n)) /
      max |compactRootSignedScale edge₀ (ε n)| |compactRootSignedScale edge₁ (η n)|)
      atTop atTop := by
  have hcp := compactRootLocalAnchor_tendsto edge₀ hc hEdge₀
  have hdq := compactRootLocalAnchor_tendsto edge₁ hd hEdge₁
  have he : Tendsto (fun n ↦ |compactRootSignedScale edge₀ (ε n)|) atTop (𝓝 0) := by
    simpa only [compactRootSignedScale_abs,abs_zero] using hε₀.abs
  have hf : Tendsto (fun n ↦ |compactRootSignedScale edge₁ (η n)|) atTop (𝓝 0) := by
    simpa only [compactRootSignedScale_abs,abs_zero] using hη₀.abs
  have hr : ∀ᶠ n in atTop, compactRootSignedScale edge₀ (ε n) ≠ 0 := Eventually.of_forall fun n ↦ by
    apply abs_pos.1
    rw [compactRootSignedScale_abs]
    exact abs_pos.2 (hε n).ne'
  by_cases hij : i = j
  · subst j
    have hpq : p ≠ q := hDifferent.resolve_left (fun h ↦ h rfl)
    have hD : 0 < dist (LInv p) (LInv q) := dist_pos.2 (fun h ↦ hpq (Complex.equivRealProdCLM.symm.injective h))
    have hlim := hcp.dist hdq
    have hHalf : ∀ᶠ n in atTop,
        dist (LInv p) (LInv q) / 2 ≤
          dist (compactRootPhysicalCenter edge₀ (S.centre i n) (c n))
            (compactRootPhysicalCenter edge₁ (S.centre i n) (d n)) := by
      filter_upwards [hlim.eventually (Ioi_mem_nhds (half_lt_self hD))] with n hn
      simpa only [compactRootPhysicalCenter,dist_add_left] using hn.le
    exact root_quotient_tendsto_atTop (half_pos hD) hHalf he hf hr
  · have hsep : Tendsto (fun n ↦ |S.centre i n - S.centre j n|) atTop atTop := by
      rcases lt_or_gt_of_ne hij with h | h
      · apply tendsto_atTop_mono (fun n ↦ ?_) (S.divergence i j h)
        change S.centre j n - S.centre i n ≤ |S.centre i n - S.centre j n|
        simpa only [neg_sub] using neg_le_abs (S.centre i n - S.centre j n)
      · exact tendsto_atTop_mono (fun _ ↦ le_abs_self _) (S.divergence j i h)
    have hFar := root_physical_dist_of_escaping_different hcp hdq hsep
    exact root_quotient_tendsto_atTop one_pos (hFar.eventually_ge_atTop 1) he hf hr

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compactRootSignedScale_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compactRootSignedScale_abs

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compactRootPhysicalAffine_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compactRootPhysicalAffine_eq

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compactRootLocalAnchor_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compactRootLocalAnchor_tendsto

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_ordered_root_charts_distant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_ordered_root_charts_distant
