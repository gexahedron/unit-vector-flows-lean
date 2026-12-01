module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

@[expose] public section

open Set Filter
open scoped Topology

namespace JainFirst.Pairwise

/-- The nonpositive second derivative test, obtained from Mathlib's
positive second derivative test and the germ of a local extremum. -/
theorem localMax_second_deriv_nonpos {f : ℝ → ℝ} {a : ℝ}
    (hm : IsLocalMax f a) (hc : ContinuousAt f a) :
    deriv (deriv f) a ≤ 0 := by
  by_contra hn
  have hp : 0 < deriv (deriv f) a := lt_of_not_ge hn
  have hmin := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 a] fun _ => f a := by
    filter_upwards [hm, hmin] with x hx hy
    exact le_antisymm hx hy
  have hz : deriv (deriv f) a = 0 := by
    simpa only [deriv_const'] using heq.deriv.deriv_eq
  linarith

/-- A positive local maximum is incompatible with a strictly negative
zeroth-order term. Derivatives are ordinary one-variable derivatives of slices. -/
theorem no_positive_local_max
    {q : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {weight driftS driftT zeroOrder : ℝ}
    (hm : IsLocalMax q p) (hc : ContinuousAt q p)
    (hw : 0 < weight) (hz : zeroOrder < 0) (hq : 0 < q p)
    (hop : weight * (deriv (deriv (fun s => q (s, p.2))) p.1 +
                    deriv (deriv (fun t => q (p.1, t))) p.2) +
      driftS * deriv (fun s => q (s, p.2)) p.1 +
      driftT * deriv (fun t => q (p.1, t)) p.2 + zeroOrder * q p = 0) : False := by
  have hs : IsLocalMax (fun s => q (s, p.2)) p.1 :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hm
  have ht : IsLocalMax (fun t => q (p.1, t)) p.2 :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hm
  have hcs : ContinuousAt (fun s => q (s, p.2)) p.1 :=
    hc.comp (continuousAt_id.prodMk continuousAt_const)
  have hct : ContinuousAt (fun t => q (p.1, t)) p.2 :=
    hc.comp (continuousAt_const.prodMk continuousAt_id)
  have hss := localMax_second_deriv_nonpos hs hcs
  have htt := localMax_second_deriv_nonpos ht hct
  rw [hs.deriv_eq_zero, ht.deriv_eq_zero, mul_zero, mul_zero, add_zero, add_zero] at hop
  have ha := mul_nonpos_of_nonneg_of_nonpos hw.le (add_nonpos hss htt)
  have hb := mul_neg_of_neg_of_pos hz hq
  linarith

def closedStrip : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc 0 1

/-- Compactness turns any positive value into a positive interior maximum.
Only continuity and a uniform upper bound tending to zero at the ends are used. -/
theorem strip_nonpos_of_local_max
    {q : ℝ × ℝ → ℝ}
    (hc : ContinuousOn q closedStrip)
    (hbottom : ∀ s, q (s, 0) ≤ 0) (htop : ∀ s, q (s, 1) ≤ 0)
    (htail : ∀ ε > 0, ∃ R : ℝ, ∀ s t : ℝ,
      R ≤ |s| → t ∈ Icc 0 1 → q (s, t) ≤ ε)
    (hm : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 →
      IsLocalMax q p → q p ≤ 0) :
    ∀ p ∈ closedStrip, q p ≤ 0 := by
  intro z hz
  by_contra hn
  have hzpos : 0 < q z := lt_of_not_ge hn
  obtain ⟨R₀, hR₀⟩ := htail (q z / 2) (by linarith)
  let R := max R₀ |z.1| + 1
  have hR₀R : R₀ ≤ R := by dsimp [R]; linarith [le_max_left R₀ |z.1|]
  have hzR : |z.1| < R := by dsimp [R]; linarith [le_max_right R₀ |z.1|]
  let box : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 1
  let inside : Set (ℝ × ℝ) := Ioo (-R) R ×ˢ Ioo 0 1
  have hbox : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hbsub : box ⊆ closedStrip := by
    intro p hp
    exact ⟨mem_univ _, hp.2⟩
  have hzbox : z ∈ box := ⟨⟨(abs_lt.mp hzR).1.le, (abs_lt.mp hzR).2.le⟩, hz.2⟩
  have hboundary : ∀ p ∈ box \ inside, q p < q z := by
    intro p hp
    by_cases hps : R ≤ |p.1|
    · have hsmall := hR₀ p.1 p.2 (hR₀R.trans hps) hp.1.2
      linarith
    · have hps' : p.1 ∈ Ioo (-R) R := abs_lt.mp (lt_of_not_ge hps)
      have hpt : p.2 = 0 ∨ p.2 = 1 := by
        by_contra hn
        push Not at hn
        have h0 : 0 < p.2 := lt_of_le_of_ne hp.1.2.1 (Ne.symm hn.1)
        have h1 : p.2 < 1 := lt_of_le_of_ne hp.1.2.2 hn.2
        exact hp.2 ⟨hps', h0, h1⟩
      rcases hpt with h0 | h1
      · have hsmall := hbottom p.1
        have he : p = (p.1, 0) := Prod.ext rfl h0
        rw [he]
        exact lt_of_le_of_lt hsmall hzpos
      · have hsmall := htop p.1
        have he : p = (p.1, 1) := Prod.ext rfl h1
        rw [he]
        exact lt_of_le_of_lt hsmall hzpos
  obtain ⟨p, hp, hmax⟩ :=
    hbox.exists_isMaxOn_mem_subset (hc.mono hbsub) hzbox hboundary
  have hnhds : box ∈ 𝓝 p :=
    prod_mem_nhds (Icc_mem_nhds hp.1.1 hp.1.2) (Icc_mem_nhds hp.2.1 hp.2.2)
  have hnonpos := hm p hp.2.1 hp.2.2 (hmax.isLocalMax hnhds)
  have hlarge : q z ≤ q p := hmax hzbox
  linarith

/-- A strict scalar maximum principle on the infinite strip. It is the
equation satisfied by `b / φ` for a positive strictly concave barrier `φ`. -/
theorem strip_nonpos_of_strict_operator
    {q : ℝ × ℝ → ℝ} {weight driftS driftT zeroOrder : ℝ × ℝ → ℝ}
    (hc : ContinuousOn q closedStrip)
    (hbottom : ∀ s, q (s, 0) ≤ 0) (htop : ∀ s, q (s, 1) ≤ 0)
    (htail : ∀ ε > 0, ∃ R : ℝ, ∀ s t : ℝ,
      R ≤ |s| → t ∈ Icc 0 1 → q (s, t) ≤ ε)
    (hw : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 → 0 < weight p)
    (hz : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 → zeroOrder p < 0)
    (hop : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 →
      weight p * (deriv (deriv (fun s => q (s, p.2))) p.1 +
                  deriv (deriv (fun t => q (p.1, t))) p.2) +
        driftS p * deriv (fun s => q (s, p.2)) p.1 +
        driftT p * deriv (fun t => q (p.1, t)) p.2 + zeroOrder p * q p = 0) :
    ∀ p ∈ closedStrip, q p ≤ 0 := by
  apply strip_nonpos_of_local_max hc hbottom htop htail
  intro p h0 h1 hm
  by_contra hn
  have hqc : ContinuousAt q p := hc.continuousAt
    (prod_mem_nhds univ_mem (Icc_mem_nhds h0 h1))
  exact no_positive_local_max hm hqc (hw p h0 h1) (hz p h0 h1)
    (lt_of_not_ge hn) (hop p h0 h1)

/-- At the left endpoint of an interval, the inward derivative at a maximum
is nonpositive. This uses Mathlib's tangent-cone form of Fermat's theorem. -/
theorem interval_left_derivative_nonpos {f : ℝ → ℝ} {d : ℝ}
    (hm : IsMaxOn f (Icc 0 1) 0)
    (hd : HasDerivWithinAt f d (Icc 0 1) 0) : d ≤ 0 := by
  have hseg : segment ℝ (0 : ℝ) 1 ⊆ Icc 0 1 :=
    segment_subset_Icc (by norm_num)
  have hdir : (1 : ℝ) ∈ posTangentConeAt (Icc 0 1) 0 := by
    simpa using sub_mem_posTangentConeAt_of_segment_subset hseg
  simpa using hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt hdir

/-- At the right endpoint, the derivative pointing to the right is nonnegative
at a maximum over the interval. -/
theorem interval_right_derivative_nonneg {f : ℝ → ℝ} {d : ℝ}
    (hm : IsMaxOn f (Icc 0 1) 1)
    (hd : HasDerivWithinAt f d (Icc 0 1) 1) : 0 ≤ d := by
  have hseg : segment ℝ (1 : ℝ) 0 ⊆ Icc 0 1 := by
    rw [segment_symm]
    exact segment_subset_Icc (by norm_num)
  have hdir : (-1 : ℝ) ∈ posTangentConeAt (Icc 0 1) 1 := by
    simpa using sub_mem_posTangentConeAt_of_segment_subset hseg
  have h := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt hdir
  simpa using h

/-- The compact-rectangle argument with inward derivative exclusions at
horizontal edges. Dirichlet conditions make these exclusions vacuous;
the two mixed conditions follow from the barrier's derivative signs. -/
theorem strip_nonpos_of_inward_boundary
    {q : ℝ × ℝ → ℝ}
    (hc : ContinuousOn q closedStrip)
    (hbottom : ∀ s, 0 < q (s, 0) → ∃ d : ℝ,
      HasDerivWithinAt (fun t => q (s, t)) d (Icc 0 1) 0 ∧ 0 < d)
    (htop : ∀ s, 0 < q (s, 1) → ∃ d : ℝ,
      HasDerivWithinAt (fun t => q (s, t)) d (Icc 0 1) 1 ∧ d < 0)
    (htail : ∀ ε > 0, ∃ R : ℝ, ∀ s t : ℝ,
      R ≤ |s| → t ∈ Icc 0 1 → q (s, t) ≤ ε)
    (hm : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 →
      IsLocalMax q p → q p ≤ 0) :
    ∀ p ∈ closedStrip, q p ≤ 0 := by
  intro z hz
  by_contra hn
  have hzpos : 0 < q z := lt_of_not_ge hn
  obtain ⟨R₀, hR₀⟩ := htail (q z / 2) (by linarith)
  let R := max R₀ |z.1| + 1
  have hR₀R : R₀ ≤ R := by dsimp [R]; linarith [le_max_left R₀ |z.1|]
  have hzR : |z.1| < R := by dsimp [R]; linarith [le_max_right R₀ |z.1|]
  let box : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 1
  have hbox : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hbsub : box ⊆ closedStrip := by
    intro p hp
    exact ⟨mem_univ _, hp.2⟩
  have hzbox : z ∈ box := ⟨⟨(abs_lt.mp hzR).1.le, (abs_lt.mp hzR).2.le⟩, hz.2⟩
  obtain ⟨p, hp, hmax⟩ := hbox.exists_isMaxOn ⟨z, hzbox⟩ (hc.mono hbsub)
  have hlarge : q z ≤ q p := hmax hzbox
  have hpos : 0 < q p := hzpos.trans_le hlarge
  have hps : p.1 ∈ Ioo (-R) R := by
    apply abs_lt.mp
    by_contra hn
    have hsmall := hR₀ p.1 p.2 (hR₀R.trans (le_of_not_gt hn)) hp.2
    linarith
  have hslice : IsMaxOn (fun t => q (p.1, t)) (Icc 0 1) p.2 := by
    intro t ht
    exact hmax ⟨hp.1, ht⟩
  have h0 : 0 < p.2 := by
    by_contra hn
    have he : p.2 = 0 := le_antisymm (le_of_not_gt hn) hp.2.1
    have hp0 : 0 < q (p.1, 0) := by
      change 0 < q (p.1, p.2) at hpos
      simpa only [he] using hpos
    obtain ⟨d, hd, hdp⟩ := hbottom p.1 hp0
    have hm0 : IsMaxOn (fun t => q (p.1, t)) (Icc 0 1) 0 := by simpa [he] using hslice
    exact (interval_left_derivative_nonpos hm0 hd).not_gt hdp
  have h1 : p.2 < 1 := by
    by_contra hn
    have he : p.2 = 1 := le_antisymm hp.2.2 (le_of_not_gt hn)
    have hp1 : 0 < q (p.1, 1) := by
      change 0 < q (p.1, p.2) at hpos
      simpa only [he] using hpos
    obtain ⟨d, hd, hdn⟩ := htop p.1 hp1
    have hm1 : IsMaxOn (fun t => q (p.1, t)) (Icc 0 1) 1 := by simpa [he] using hslice
    exact (interval_right_derivative_nonneg hm1 hd).not_gt hdn
  have hnhds : box ∈ 𝓝 p :=
    prod_mem_nhds (Icc_mem_nhds hps.1 hps.2) (Icc_mem_nhds h0 h1)
  exact (hm p h0 h1 (hmax.isLocalMax hnhds)).not_gt hpos

def quadraticBarrier (a b t : ℝ) : ℝ := a + b * t - t ^ 2

theorem quadraticBarrier_hasDerivAt (a b t : ℝ) :
    HasDerivAt (quadraticBarrier a b) (b - 2 * t) t := by
  convert ((hasDerivAt_const t a).add ((hasDerivAt_const t b).mul
    (hasDerivAt_id t))).sub ((hasDerivAt_id t).mul (hasDerivAt_id t)) using 1
  · funext x
    dsimp [quadraticBarrier]
    ring
  · dsimp
    ring

theorem quadraticBarrier_deriv (a b : ℝ) :
    deriv (quadraticBarrier a b) = fun t => b - 2 * t :=
  funext fun t => (quadraticBarrier_hasDerivAt a b t).deriv

theorem quadraticBarrier_second_deriv (a b t : ℝ) :
    deriv (deriv (quadraticBarrier a b)) t = -2 := by
  rw [quadraticBarrier_deriv]
  have h : HasDerivAt (fun x : ℝ => b - 2 * x) (-2) t := by
    convert (hasDerivAt_const t b).sub ((hasDerivAt_const t 2).mul
      (hasDerivAt_id t)) using 1
    · rfl
    · norm_num
  exact h.deriv

theorem quadraticBarriers_positive {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 < quadraticBarrier 1 1 t ∧ 0 < quadraticBarrier 3 (-1) t ∧
    0 < quadraticBarrier 1 3 t := by
  have h := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  dsimp [quadraticBarrier]
  constructor
  · nlinarith
  constructor <;> nlinarith [sq_nonneg t]

/-- The strict operator principle also covers mixed boundary conditions
through the inward derivative exclusions of the preceding theorem. -/
theorem strip_nonpos_of_strict_operator_mixed
    {q : ℝ × ℝ → ℝ} {weight driftS driftT zeroOrder : ℝ × ℝ → ℝ}
    (hc : ContinuousOn q closedStrip)
    (hbottom : ∀ s, 0 < q (s, 0) → ∃ d : ℝ,
      HasDerivWithinAt (fun t => q (s, t)) d (Icc 0 1) 0 ∧ 0 < d)
    (htop : ∀ s, 0 < q (s, 1) → ∃ d : ℝ,
      HasDerivWithinAt (fun t => q (s, t)) d (Icc 0 1) 1 ∧ d < 0)
    (htail : ∀ ε > 0, ∃ R : ℝ, ∀ s t : ℝ,
      R ≤ |s| → t ∈ Icc 0 1 → q (s, t) ≤ ε)
    (hw : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 → 0 < weight p)
    (hz : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 → zeroOrder p < 0)
    (hop : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 →
      weight p * (deriv (deriv (fun s => q (s, p.2))) p.1 +
                  deriv (deriv (fun t => q (p.1, t))) p.2) +
        driftS p * deriv (fun s => q (s, p.2)) p.1 +
        driftT p * deriv (fun t => q (p.1, t)) p.2 + zeroOrder p * q p = 0) :
    ∀ p ∈ closedStrip, q p ≤ 0 := by
  apply strip_nonpos_of_inward_boundary hc hbottom htop htail
  intro p h0 h1 hm
  by_contra hn
  have hqc : ContinuousAt q p := hc.continuousAt
    (prod_mem_nhds univ_mem (Icc_mem_nhds h0 h1))
  exact no_positive_local_max hm hqc (hw p h0 h1) (hz p h0 h1)
    (lt_of_not_ge hn) (hop p h0 h1)

theorem quadraticBarriers_one_le {t : ℝ} (ht : t ∈ Icc 0 1) :
    1 ≤ quadraticBarrier 1 1 t ∧ 1 ≤ quadraticBarrier 3 (-1) t ∧
    1 ≤ quadraticBarrier 1 3 t := by
  have h := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  dsimp [quadraticBarrier]
  constructor
  · nlinarith
  constructor <;> nlinarith [sq_nonneg t]

/-- The ND quotient has a strictly positive inward derivative at the
Neumann edge whenever its numerator is positive there. -/
theorem neumann_left_barrier_derivative {f : ℝ → ℝ}
    (hd : HasDerivWithinAt f 0 (Icc 0 1) 0) (hp : 0 < f 0) :
    HasDerivWithinAt (fun t => f t / quadraticBarrier 3 (-1) t)
      (f 0 / 9) (Icc 0 1) 0 ∧ 0 < f 0 / 9 := by
  constructor
  · have hφ := (quadraticBarrier_hasDerivAt 3 (-1) 0).hasDerivWithinAt
      (s := Icc 0 1)
    convert hd.div hφ (by norm_num [quadraticBarrier]) using 1
    norm_num [quadraticBarrier]
  · positivity

/-- The DN quotient has a strictly negative derivative at its right
Neumann edge whenever its numerator is positive there. -/
theorem neumann_right_barrier_derivative {f : ℝ → ℝ}
    (hd : HasDerivWithinAt f 0 (Icc 0 1) 1) (hp : 0 < f 1) :
    HasDerivWithinAt (fun t => f t / quadraticBarrier 1 3 t)
      (-f 1 / 9) (Icc 0 1) 1 ∧ -f 1 / 9 < 0 := by
  constructor
  · have hφ := (quadraticBarrier_hasDerivAt 1 3 1).hasDerivWithinAt
      (s := Icc 0 1)
    convert hd.div hφ (by norm_num [quadraticBarrier]) using 1
    norm_num [quadraticBarrier]
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos hp) (by norm_num)

end JainFirst.Pairwise
