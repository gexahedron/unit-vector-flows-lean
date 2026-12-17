module

public import JainFirst.Unconditional.Gluing.CollarAssembly
public import JainFirst.Unconditional.Gluing.StripBrokenConvergence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import all JainFirst.Floer.StripTopologyCore
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Attach just the indicated actual broken cylindrical pair using the
native unbroken quotient topology and its verified long-neck image.
The forward and reverse contracts are at the same curve. Both
directions of sequential convergence must be supplied by the actual
strip geometry, rather than defined by an arbitrary topology. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.Gluing

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

/-- Positive collar parameter is the same neck length reparametrized
by exponential decay, with no change of the analytic strip weight. -/
def cylindricalNeckParameter (L : ℝ) : Ioo (0 : ℝ) (Real.exp (-L)) ≃ₜ Ioi L where
  toFun a := ⟨-Real.log a.val, by
    change L < -Real.log a.val
    have h := Real.log_lt_log a.property.1 a.property.2
    rw [Real.log_exp] at h
    linarith⟩
  invFun l := ⟨Real.exp (-l.val),Real.exp_pos _,Real.exp_lt_exp.2
    (neg_lt_neg (show L < l.val from l.property))⟩
  left_inv a := Subtype.ext (by simp [Real.exp_log a.property.1])
  right_inv l := Subtype.ext (by simp)
  continuous_toFun := (Continuous.neg (continuous_subtype_val.log
    (fun a ↦ ne_of_gt a.property.1))).subtype_mk _
  continuous_invFun := (Real.continuous_exp.comp continuous_subtype_val.neg).subtype_mk _

variable {Y : Type} [TopologicalSpace Y] {L : ℝ} {O : Set Y}

/-- The endpoint topology at one actual pair is the checked-in collar
topology. Its interior remains the original unbroken quotient. -/
def cylindricalOnePairFaceCollars (e : Ioi L ≃ₜ O) (ho : IsOpen O) : FaceCollars Y Unit where
  radius := fun _ ↦ Real.exp (-L)
  radius_pos := fun _ ↦ Real.exp_pos _
  image := fun _ ↦ O
  isOpen_image := fun _ ↦ ho
  chart := fun _ ↦ (cylindricalNeckParameter L).trans e

/-- Exactly the exponential parameter tending to zero is equivalent
to eventually being represented by a neck longer than every real
threshold, on the very same open embedded family. This also covers
an interior sequence with finitely many terms outside the image. -/
theorem tendsto_cylindricalOnePairFaceCollars_iff_long
    (e : Ioi L ≃ₜ O) (ho : IsOpen O) (q : ℕ → Y) :
    let κ := cylindricalOnePairFaceCollars e ho
    Tendsto (κ.inl ∘ q) atTop (𝓝 (κ.inr ())) ↔
      ∀ R : ℝ, ∀ᶠ n in atTop, ∃ l : Ioi L, R < l.val ∧ (e l).val = q n := by
  intro κ
  rw [κ.tendsto_inl_nhds_inr_iff]
  constructor
  · intro h R
    filter_upwards [h (Real.exp (-R)) (Real.exp_pos _)] with n hn
    obtain ⟨t,ht,he⟩ := κ.mem_tail.mp hn
    let l := cylindricalNeckParameter L t
    have hread : Real.exp (-l.val) = t.val := by simp [l,cylindricalNeckParameter,Real.exp_log t.property.1]
    have hlt : R < l.val := by
      change t.val < Real.exp (-R) at ht
      rw [← hread,Real.exp_lt_exp] at ht
      linarith
    exact ⟨l,hlt,he⟩
  · intro h ε hε
    filter_upwards [h (-Real.log ε)] with n hn
    obtain ⟨l,hl,he⟩ := hn
    let t := (cylindricalNeckParameter L).symm l
    have hread : t.val = Real.exp (-l.val) := rfl
    have ht : t.val < ε := by
      rw [hread,← Real.exp_log hε,Real.exp_lt_exp]
      linarith
    refine κ.mem_tail.mpr ⟨t,ht,?_⟩
    change (e (cylindricalNeckParameter L t)).val = q n
    simpa only [t,Homeomorph.apply_symm_apply] using he

/-- In particular the actual positive curve with its endpoint is an
open embedded closed collar. Its inverse is genuinely continuous at
zero in this collar topology, not just at positive parameters. -/
theorem isOpenEmbedding_cylindricalOnePair_closedCollar
    (e : Ioi L ≃ₜ O) (ho : IsOpen O) :
    let κ := cylindricalOnePairFaceCollars e ho
    IsOpenEmbedding (κ.closedCollar ()) := by
  intro κ
  exact κ.isOpenEmbedding_closedCollar ()

section Native

local notation "Point" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input middle output : HamiltonianChord A L₀ L₁}

/-- The geometric broken limit on actual translation orbits, using
the full physical strip convergence and retained energies. It is not
defined by membership in a gluing image. -/
def CylindricalNativeBrokenLimit
    (q : ℕ → Floer.StripModuli input output)
    (u : Strip A middle output) (v : Strip A input middle) : Prop :=
  ∃ w : ℕ → {w : Strip A input output // w.Nonstationary},
    (∀ n, JainFirst.NativeInterface.V2.stripPoint (I := I) A input output (w n) = q n) ∧
    StripBrokenConverges A (fun n ↦ (w n).val) u v

/-- The selected forward physical plateau estimates imply genuine
broken convergence for any cofinal series of real lengths. This uses
the original energy conservation of those same selected solutions. -/
theorem stripBrokenConverges_cylindrical_of_forwardPhysical
    {L : ℝ} (g : Ioi L → Strip A input output)
    (u : Strip A middle output) (v : Strip A input middle)
    (ell : ℕ → Ioi L) (hLong : Tendsto (fun n ↦ (ell n).val) atTop atTop)
    (hPhysical : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      (∀ s ≤ -1, ∀ t : ChordInterval,
        dist ((g (ell n)).map (stripParameter s,t))
          (u.map (stripParameter (s+(ell n).val),t)) < ε) ∧
      (∀ s ≥ 1, ∀ t : ChordInterval,
        dist ((g (ell n)).map (stripParameter s,t))
          (v.map (stripParameter (s-(ell n).val),t)) < ε))
    (hEnergy : ∀ p, (g p).energy = u.energy+v.energy) :
    StripBrokenConverges A (fun n ↦ g (ell n)) u v := by
  refine ⟨fun _ ↦ 0,fun n ↦ (ell n).val,hLong,?_,?_⟩
  · intro K hK _
    obtain ⟨B,hB⟩ := (hK.image continuous_fst.abs).bddAbove
    have hz (z : Point) (hz : z ∈ K) : |z.1| ≤ B :=
      hB (mem_image_of_mem _ hz)
    constructor
    · refine Metric.tendstoUniformlyOn_iff.2 (fun ε hε ↦ ?_)
      filter_upwards [hLong.eventually_ge_atTop (B+1),hPhysical ε hε] with n hn hP z hZ
      have h := hP.1 (z.1-(ell n).val)
        (by linarith [(abs_le.mp (hz z hZ)).2]) (chordParameter z.2)
      rw [dist_comm] at h
      simpa only [stripMap,Prod.fst_add,Prod.snd_add,add_zero,zero_sub,sub_eq_add_neg,
        neg_add_cancel_right,zero_add] using h
    · refine Metric.tendstoUniformlyOn_iff.2 (fun ε hε ↦ ?_)
      filter_upwards [hLong.eventually_ge_atTop (B+1),hPhysical ε hε] with n hn hP z hZ
      have h := hP.2 (z.1+(ell n).val)
        (by linarith [(abs_le.mp (hz z hZ)).1]) (chordParameter z.2)
      rw [dist_comm] at h
      simpa only [stripMap,Prod.fst_add,Prod.snd_add,add_zero,zero_add,add_sub_cancel_right] using h
  · simp only [hEnergy]
    exact tendsto_const_nhds

/-- Finite initial quotient terms do not matter: eventual membership
in every long tail picks eventually the literal selected representative
of each quotient point. The physical convergence itself comes from
the same forward strips, not the topological definition. -/
theorem cylindrical_nativeBrokenLimit_of_longTails
    {L : ℝ} {O : Set (Floer.StripModuli input output)} (e : Ioi L ≃ₜ O)
    (u : Strip A middle output) (v : Strip A input middle)
    (g : Ioi L → Strip A input output) (hNS : ∀ l, (g l).Nonstationary)
    (he : ∀ l, (e l).val = JainFirst.NativeInterface.V2.stripPoint (I := I) A input output ⟨g l,hNS l⟩)
    (hF : ∀ ell : ℕ → Ioi L, Tendsto (fun n ↦ (ell n).val) atTop atTop →
      StripBrokenConverges A (fun n ↦ g (ell n)) u v)
    (q : ℕ → Floer.StripModuli input output)
    (hLong : ∀ R : ℝ, ∀ᶠ n in atTop, ∃ l : Ioi L, R < l.val ∧ (e l).val = q n) :
    CylindricalNativeBrokenLimit q u v := by
  classical
  let l₀ : Ioi L := ⟨L+1,lt_add_of_pos_right _ one_pos⟩
  let ell (n : ℕ) : Ioi L := if h : q n ∈ O then e.symm ⟨q n,h⟩ else l₀
  let w (n : ℕ) : {w : Strip A input output // w.Nonstationary} :=
    if h : q n ∈ O then ⟨g (ell n),hNS (ell n)⟩ else Quotient.out (q n)
  have heq (n : ℕ) (h : q n ∈ O) : (e (ell n)).val = q n := by
    simp only [ell,dite_eq_left h,Homeomorph.apply_symm_apply]
  have hrep (n : ℕ) : JainFirst.NativeInterface.V2.stripPoint (I := I) A input output (w n) = q n := by
    by_cases h : q n ∈ O
    · simp only [w,dite_eq_left h,← he (ell n),heq n h]
    · simpa only [w,dite_eq_right h,JainFirst.NativeInterface.V2.stripPoint] using Quotient.out_eq (q n)
  have hEll : Tendsto (fun n ↦ (ell n).val) atTop atTop := by
    refine tendsto_atTop.2 (fun R ↦ ?_)
    filter_upwards [hLong R] with n hn
    obtain ⟨l,hl,hlq⟩ := hn
    have h : q n ∈ O := hlq ▸ (e l).property
    have hident : ell n = l := e.injective (Subtype.ext ((heq n h).trans hlq.symm))
    rw [hident]
    exact hl.le
  have hw : (fun n ↦ (w n).val) =ᶠ[atTop] (fun n ↦ g (ell n)) := by
    filter_upwards [hLong L] with n hn
    obtain ⟨l,_,hlq⟩ := hn
    have h : q n ∈ O := hlq ▸ (e l).property
    simp only [w,dite_eq_left h]
  obtain ⟨c,σ,hσ,hWin,hE⟩ := hF ell hEll
  refine ⟨w,hrep,c,σ,hσ,?_,?_⟩
  · intro K hK hKs
    obtain ⟨hu,hv⟩ := hWin K hK hKs
    constructor
    · refine Metric.tendstoUniformlyOn_iff.2 (fun ε hε ↦ ?_)
      filter_upwards [hw,Metric.tendstoUniformlyOn_iff.1 hu ε hε] with n h hn z hz
      rw [h]
      exact hn z hz
    · refine Metric.tendstoUniformlyOn_iff.2 (fun ε hε ↦ ?_)
      filter_upwards [hw,Metric.tendstoUniformlyOn_iff.1 hv ε hε] with n h hn z hz
      rw [h]
      exact hn z hz
  · exact hE.congr' (hw.mono (fun _ h ↦ congrArg Strip.energy h.symm))

/-- The original quotient broken relation is preserved under taking
any cofinal subsequence. -/
theorem cylindrical_nativeBrokenLimit_comp_atTop
    {q : ℕ → Floer.StripModuli input output} {u : Strip A middle output} {v : Strip A input middle}
    (h : CylindricalNativeBrokenLimit q u v) (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) :
    CylindricalNativeBrokenLimit (q ∘ σ) u v := by
  obtain ⟨w,hw,c,ℓ,hℓ,hWin,hE⟩ := h
  refine ⟨w ∘ σ,fun n ↦ hw (σ n),c ∘ σ,ℓ ∘ σ,hℓ.comp hσ,?_,hE.comp hσ⟩
  intro K hK hKs
  obtain ⟨hl,hr⟩ := hWin K hK hKs
  exact ⟨Metric.tendstoUniformlyOn_iff.2 (fun ε hε ↦ hσ.eventually
    (Metric.tendstoUniformlyOn_iff.1 hl ε hε)),
    Metric.tendstoUniformlyOn_iff.2 (fun ε hε ↦ hσ.eventually
      (Metric.tendstoUniformlyOn_iff.1 hr ε hε))⟩

/-- Subsequence reverse readback of every geometrically broken
sequence suffices for eventual *whole sequence* occurrence in each
arbitrarily long tail of the same selected collar. This is the exact
logical bridge required when physical profile recovery first extracts
a diagonal subsequence. -/
theorem cylindrical_longTails_of_nativeBroken_subsequenceRecovery
    {L : ℝ} {O : Set (Floer.StripModuli input output)} (e : Ioi L ≃ₜ O)
    (u : Strip A middle output) (v : Strip A input middle)
    (hRecover : ∀ q : ℕ → Floer.StripModuli input output, CylindricalNativeBrokenLimit q u v →
      ∃ (σ : ℕ → ℕ) (ell : ℕ → Ioi L), Tendsto σ atTop atTop ∧
        Tendsto (fun n ↦ (ell n).val) atTop atTop ∧
        ∀ᶠ n in atTop, (e (ell n)).val = q (σ n))
    (q : ℕ → Floer.StripModuli input output) (hq : CylindricalNativeBrokenLimit q u v) (R : ℝ) :
    ∀ᶠ n in atTop, ∃ l : Ioi L, R < l.val ∧ (e l).val = q n := by
  by_contra hn
  have hFreq : ∃ᶠ n in atTop, ¬ ∃ l : Ioi L, R < l.val ∧ (e l).val = q n := Filter.not_eventually.mp hn
  obtain ⟨σ,hσ,hBad⟩ := subseq_forall_of_frequently
    (x := fun n : ℕ ↦ n) (l := atTop) tendsto_id hFreq
  obtain ⟨τ,ell,_,hLong,hMatch⟩ :=
    hRecover (q ∘ σ) (cylindrical_nativeBrokenLimit_comp_atTop hq σ hσ)
  have hImpossible : ∀ᶠ _ : ℕ in atTop, False := by
    filter_upwards [hLong.eventually_gt_atTop R,hMatch] with n hn he
    exact hBad (τ n) ⟨ell n,hn,he⟩
  exact eventually_const.mp hImpossible

/-- The selected real collar topology has exactly the literal geometric
broken convergence whenever the actual forward sequence and reverse
adoption on that same curve have been established. This simultaneously
retains the native unbroken topology and the inverse at the broken end. -/
theorem tendsto_cylindrical_originalCollar_iff_nativeBroken
    {L : ℝ} {O : Set (Floer.StripModuli input output)}
    (e : Ioi L ≃ₜ O) (ho : IsOpen O)
    (u : Strip A middle output) (v : Strip A input middle)
    (hForward : ∀ q : ℕ → Floer.StripModuli input output,
      (∀ R : ℝ, ∀ᶠ n in atTop, ∃ l : Ioi L, R < l.val ∧ (e l).val = q n) →
      CylindricalNativeBrokenLimit q u v)
    (hReverse : ∀ q : ℕ → Floer.StripModuli input output, CylindricalNativeBrokenLimit q u v →
      ∀ R : ℝ, ∀ᶠ n in atTop, ∃ l : Ioi L, R < l.val ∧ (e l).val = q n)
    (q : ℕ → Floer.StripModuli input output) :
    let κ := cylindricalOnePairFaceCollars e ho
    Tendsto (κ.inl ∘ q) atTop (𝓝 (κ.inr ())) ↔ CylindricalNativeBrokenLimit q u v := by
  exact (tendsto_cylindricalOnePairFaceCollars_iff_long e ho q).trans ⟨hForward q,hReverse q⟩

end Native

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.tendsto_cylindricalOnePairFaceCollars_iff_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.tendsto_cylindricalOnePairFaceCollars_iff_long

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.isOpenEmbedding_cylindricalOnePair_closedCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.isOpenEmbedding_cylindricalOnePair_closedCollar

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.stripBrokenConverges_cylindrical_of_forwardPhysical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.stripBrokenConverges_cylindrical_of_forwardPhysical

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_nativeBrokenLimit_of_longTails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_nativeBrokenLimit_of_longTails

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_nativeBrokenLimit_comp_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_nativeBrokenLimit_comp_atTop

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_longTails_of_nativeBroken_subsequenceRecovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_longTails_of_nativeBroken_subsequenceRecovery

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.tendsto_cylindrical_originalCollar_iff_nativeBroken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.tendsto_cylindrical_originalCollar_iff_nativeBroken
