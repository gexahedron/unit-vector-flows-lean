module

public import JainFirst.Pairwise.NativeRelativeContinuationCompact
public import JainFirst.Pairwise.NativeRelativeContinuationScale
public import JainFirst.Pairwise.HamiltonianImageContinuationVariation
public import JainFirst.Floer.ContinuationEnergy
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation
import all JainFirst.Pairwise.HamiltonianImageContinuationData
import all JainFirst.Pairwise.NativeRelativeContinuationCompactCore

/-!
# Small curvature for the ordinary compact round trip

The two one-way perturbations are independent. Their translated transition
intervals and the central interval have total area at most three, even at
a short neck. We bound the derivative of the switch on their union before
taking the maximum on the target. No strip or regular parameter is selected
in the estimate.
-/

@[expose] public noncomputable section

open Filter Set TauCeti MeasureTheory
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuation

open JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "R2" => ℝ × ℝ
local notation "χ" => Real.smoothTransition

private theorem cutoff_flat {s : ℝ} (hs : s ∉ Icc (0 : ℝ) 1) :
    deriv χ s = 0 := by
  rcases not_and_or.mp hs with h | h
  · have he : χ =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds (lt_of_not_ge h)] with r hr
      exact Real.smoothTransition.zero_of_nonpos hr.le
    rw [he.deriv_eq, deriv_const]
  · have he : χ =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
      filter_upwards [eventually_gt_nhds (lt_of_not_ge h)] with r hr
      exact Real.smoothTransition.one_of_one_le hr.le
    rw [he.deriv_eq, deriv_const]

private theorem cutoff_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ s, |deriv χ s| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    (Real.smoothTransition.contDiff.continuous_deriv (n := 1) le_rfl).abs.continuousOn
  refine ⟨max C 1, le_max_right _ _, fun s ↦ ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · exact (hC (mem_image_of_mem _ hs)).trans (le_max_left _ _)
  · rw [cutoff_flat hs, abs_zero]
    exact zero_le_one.trans (le_max_right _ _)

private theorem shrink_abs {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (b : ℝ) :
    |a * b| ≤ |b| := by
  rw [abs_mul, abs_of_nonneg ha.1]
  exact mul_le_of_le_one_left (abs_nonneg _) ha.2

private theorem cutoff_mem (s : ℝ) : χ s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩

private def leg (a b : ℝ) (P : ℝ → ℝ) (s : ℝ) : ℝ :=
  a + χ s * (b - a) - P s

private def Small (P : ℝ → ℝ) (δ : ℝ) : Prop :=
  Differentiable ℝ P ∧ ∀ s, |P s| ≤ δ ∧ |deriv P s| ≤ δ ∧
    (s ∉ Icc (0 : ℝ) 1 → deriv P s = 0)

private theorem leg_bound {a b C δ : ℝ} {P : ℝ → ℝ}
    (hC : 1 ≤ C) (hχ : ∀ s, |deriv χ s| ≤ C)
    (ha : |a| ≤ δ) (hb : |b| ≤ δ) (hP : Small P δ) (s : ℝ) :
    |leg a b P s| ≤ 4 * δ ∧
    HasDerivAt (leg a b P) (deriv (leg a b P) s) s ∧
    |deriv (leg a b P) s| ≤ 3 * (C * δ) ∧
    (s ∉ Icc (0 : ℝ) 1 → deriv (leg a b P) s = 0) := by
  have hd := ((hasDerivAt_const s a).add
    (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) s).hasDerivAt.mul_const
      (b - a))).sub (hP.1 s).hasDerivAt
  have he : deriv (leg a b P) s = 0 + deriv χ s * (b - a) - deriv P s := hd.deriv
  have hba := (abs_sub b a).trans (add_le_add hb ha)
  obtain ⟨hp, hdp, hz⟩ := hP.2 s
  refine ⟨?_, hd.differentiableAt.hasDerivAt, ?_, ?_⟩
  · unfold leg
    exact (abs_sub _ _).trans <| (add_le_add
      ((abs_add_le _ _).trans (add_le_add ha ((shrink_abs (cutoff_mem s) _).trans hba)))
      hp).trans (by linarith)
  · rw [he, zero_add]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have hd0 := (abs_nonneg a).trans ha
    exact (add_le_add (mul_le_mul (hχ s) hba (abs_nonneg _) (zero_le_one.trans hC))
      hdp).trans (by nlinarith)
  · intro hs
    rw [he, cutoff_flat hs, hz hs, zero_mul, zero_add, sub_zero]

private def paste (a : ℝ) (f g P : ℝ → ℝ) (T s : ℝ) : ℝ :=
  a + χ T * (f (s + T) + χ s * (g (s + -T) - f (s + T)) - a) - relativeScale T * P s

private theorem paste_bound {a C δ T s : ℝ} {f g P : ℝ → ℝ}
    (hC : 1 ≤ C) (hχ : ∀ u, |deriv χ u| ≤ C) (hδ : 0 ≤ δ)
    (hT : 0 ≤ T) (hP : Small P δ)
    (hf : |f (s + T)| ≤ 4 * δ ∧ HasDerivAt f (deriv f (s + T)) (s + T) ∧
      |deriv f (s + T)| ≤ 3 * (C * δ) ∧ (s + T ∉ Icc (0 : ℝ) 1 → deriv f (s + T) = 0))
    (hg : |g (s + -T)| ≤ 4 * δ ∧ HasDerivAt g (deriv g (s + -T)) (s + -T) ∧
      |deriv g (s + -T)| ≤ 3 * (C * δ) ∧
      (s + -T ∉ Icc (0 : ℝ) 1 → deriv g (s + -T) = 0)) :
    |deriv (paste a f g P T) s| ≤ 18 * (C * δ) ∧
    (s + T ∉ Icc (0 : ℝ) 1 → s + -T ∉ Icc (0 : ℝ) 1 → s ∉ Icc (0 : ℝ) 1 →
      deriv (paste a f g P T) s = 0) := by
  obtain ⟨hfv, hfd, hfb, hfz⟩ := hf
  obtain ⟨hgv, hgd, hgb, hgz⟩ := hg
  have hF : HasDerivAt (fun r ↦ f (r + T)) (deriv f (s + T)) s := by
    simpa only [Function.comp_def, mul_one] using hfd.comp s ((hasDerivAt_id' s).add_const T)
  have hG : HasDerivAt (fun r ↦ g (r + -T)) (deriv g (s + -T)) s := by
    simpa only [Function.comp_def, mul_one] using hgd.comp s ((hasDerivAt_id' s).add_const (-T))
  have hdχ := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) s).hasDerivAt
  have hd := ((hasDerivAt_const s a).add (((hF.add (hdχ.mul (hG.sub hF))).sub_const a).const_mul
    (χ T))).sub ((hP.1 s).hasDerivAt.const_mul (relativeScale T))
  have hD : HasDerivAt (paste a f g P T) _ s := hd
  rw [hD.deriv, zero_add]
  simp only [Pi.sub_apply]
  constructor
  · refine (abs_sub _ _).trans <| (add_le_add (shrink_abs (cutoff_mem T) _)
      ((shrink_abs ⟨relativeScale_nonneg T, relativeScale_le_one hT⟩ _).trans
        (hP.2 s).2.1)).trans ?_
    have h1 : |deriv χ s * (g (s + -T) - f (s + T))| ≤ C * (4 * δ + 4 * δ) := by
      rw [abs_mul]
      exact mul_le_mul (hχ s) ((abs_sub _ _).trans (add_le_add hgv hfv))
        (abs_nonneg _) (zero_le_one.trans hC)
    have h2 := (shrink_abs (cutoff_mem s) _).trans
      ((abs_sub _ _).trans (add_le_add hgb hfb))
    exact (add_le_add ((abs_add_le _ _).trans
      (add_le_add hfb ((abs_add_le _ _).trans (add_le_add h1 h2)))) le_rfl).trans
        (by nlinarith)
  · intro h₁ h₂ h₃
    simp only [hfz h₁, hgz h₂, cutoff_flat h₃, (hP.2 s).2.2 h₃,
      zero_mul, mul_zero, sub_zero, add_zero]

private def band (u : ℝ) : Set R2 := Icc u (u + 1) ×ˢ Ioo (0 : ℝ) 1

private def windows (T : ℝ) : Set R2 := band (-T) ∪ band T ∪ band 0

private theorem windows_area (T : ℝ) : volume.real (windows T) ≤ 3 := by
  have one (u : ℝ) : volume.real (band u) = 1 := by
    unfold band
    rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Icc_of_le
      (by linarith), Real.volume_real_Ioo_of_le zero_le_one]
    ring
  exact (measureReal_union_le _ _).trans ((add_le_add (measureReal_union_le _ _) le_rfl).trans
    (by rw [one, one, one]; norm_num))

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

private theorem length_formula (D : ContinuationData form) (s t : ℝ) (x : M) :
    D.curvature (s, t) x = deriv (fun r : ℝ ↦ D.hamiltonian ((r, t), x)) s := by
  unfold ContinuationData.curvature
  have hd : DifferentiableAt ℝ (fun w : R2 ↦ D.hamiltonian (w, x)) (s, t) :=
    ((D.hamiltonian.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable
      (by simp)).differentiableAt
  exact TauCeti.fderiv_apply_mk_one_zero hd

private theorem integrate_windows [CompactSpace M] (D : ContinuationData form)
    {T b : ℝ} (hb : 0 ≤ b)
    (h : ∀ z ∈ openStrip, ∀ x, |D.curvature z x| ≤ b ∧
      (z ∉ windows T → D.curvature z x = 0)) :
    IntegrableOn (fun z ↦ ⨆ x, |D.curvature z x|) openStrip ∧
    (∫ z in openStrip, ⨆ x, |D.curvature z x|) ≤ 3 * b := by
  let F : C(R2, C(M, ℝ)) := (⟨_, D.continuous_curvature⟩ : C(R2 × M, ℝ)).curry
  have key (z : R2) : (⨆ x, |D.curvature z x|) = ‖F z‖ := by
    rw [ContinuousMap.norm_eq_iSup_norm]
    simp only [Real.norm_eq_abs]
    rfl
  have eq : (fun z ↦ ⨆ x, |D.curvature z x|) = fun z ↦ ‖F z‖ := funext key
  rw [eq]
  have sub : windows T ⊆ openStrip := by
    rintro z ((h₁ | h₂) | h₃)
    · exact h₁.2
    · exact h₂.2
    · exact h₃.2
  have out (z : R2) (hz : z ∈ openStrip \ windows T) : ‖F z‖ = 0 := by
    apply norm_eq_zero.mpr
    ext x
    exact (h z hz.1 x).2 hz.2
  have inside (z : R2) (hz : z ∈ windows T) : ‖F z‖ ≤ b := by
    refine (ContinuousMap.norm_le _ hb).mpr fun x ↦ ?_
    rw [Real.norm_eq_abs]
    exact (h z (sub hz) x).1
  have hpart (u : ℝ) : IntegrableOn (fun z ↦ ‖F z‖) (band u) :=
    (F.continuous.norm.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono subset_rfl Ioo_subset_Icc_self)
  have hopen : MeasurableSet openStrip := (isOpen_Ioo.preimage continuous_snd).measurableSet
  have hm (u : ℝ) : MeasurableSet (band u) := measurableSet_Icc.prod measurableSet_Ioo
  have hz : IntegrableOn (fun z ↦ ‖F z‖) (openStrip \ windows T) :=
    integrableOn_zero.congr_fun (fun z hmem ↦ (out z hmem).symm)
      (hopen.diff (((hm _).union (hm _)).union (hm _)))
  constructor
  · exact ((((hpart (-T)).union (hpart T)).union (hpart 0)).union hz).mono_set
      (by intro z hz'; by_cases hwin : z ∈ windows T
          · exact Or.inl hwin
          · exact Or.inr ⟨hz', hwin⟩)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hopen sub out]
  have hfin (u : ℝ) : volume (band u) < ⊤ :=
    (measure_mono (prod_mono subset_rfl Ioo_subset_Icc_self)).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hf : volume (windows T) < ⊤ :=
    measure_union_lt_top (measure_union_lt_top (hfin _) (hfin _)) (hfin _)
  have he := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure R2))
    (f := fun z ↦ ‖F z‖) hf (C := b)
    (fun z hz' ↦ by rw [norm_norm]; exact inside z hz')
  rw [Real.norm_eq_abs] at he
  exact (le_abs_self _).trans (he.trans (by
    rw [mul_comm b]; exact mul_le_mul_of_nonneg_right (windows_area T) hb))

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- These are the joint smoothness, zero parameter and support properties
of the perturbation. No uniform operator norm is assumed. -/
def SmoothWindow (P : Λ → ContinuationHamiltonian I M) : Prop :=
  ContMDiff ((𝓘(ℝ, Λ).prod 𝓘(ℝ, R2)).prod I) 𝓘(ℝ) ∞
      (fun q : (Λ × R2) × M ↦ P q.1.1 (q.1.2, q.2)) ∧
  (∀ p, P 0 p = 0) ∧
  ∀ (b : Λ) (z : R2) (x : M), z.1 ∉ Icc (0 : ℝ) 1 → P b (z, x) = 0

private theorem continuous_slope {P : Λ → ContinuationHamiltonian I M}
    (hp : SmoothWindow P) :
    Continuous (fun q : Λ × R2 × M ↦
      deriv (fun s : ℝ ↦ P q.1 ((s, q.2.1.2), q.2.2)) q.2.1.1) := by
  have hj : ContMDiff ((𝓘(ℝ, Λ).prod I).prod 𝓘(ℝ, R2)) 𝓘(ℝ) (0 + 1)
      (Function.uncurry fun (q : Λ × M) (z : R2) ↦ P q.1 (z, q.2)) :=
    (hp.1.comp (((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).prodMk
      (contMDiff_snd.comp contMDiff_fst))).of_le (by simp)
  have hd : ContMDiff ((𝓘(ℝ, Λ).prod I).prod 𝓘(ℝ, R2)) 𝓘(ℝ, R2 →L[ℝ] ℝ) 0
      (fun q : (Λ × M) × R2 ↦ fderiv ℝ (fun z ↦ P q.1.1 (z, q.1.2)) q.2) :=
    fun _ ↦ hj.contMDiffAt.fderiv_right le_rfl
  have hc : Continuous (fun q : Λ × R2 × M ↦
      fderiv ℝ (fun z ↦ P q.1 (z, q.2.2)) q.2.1 ((1 : ℝ), (0 : ℝ))) :=
    (hd.clm_apply (contMDiff_const (c := ((1 : ℝ), (0 : ℝ))))).continuous.comp
      ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
        (continuous_fst.comp continuous_snd))
  refine hc.congr fun q ↦ TauCeti.fderiv_apply_mk_one_zero ?_
  exact (((P q.1).contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable
    (by simp)).differentiableAt

private theorem shrink_window [CompactSpace M] {P : Λ → ContinuationHamiltonian I M}
    (hp : SmoothWindow P) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ b : Λ, ‖b‖ < r → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      Small (fun s ↦ P b ((s, t), x)) δ := by
  let W : Set (Λ × R2 × M) := {q | |P q.1 q.2| < δ ∧
    |deriv (fun s : ℝ ↦ P q.1 ((s, q.2.1.2), q.2.2)) q.2.1.1| < δ}
  have hv : Continuous (fun q : Λ × R2 × M ↦ P q.1 q.2) :=
    hp.1.continuous.comp ((continuous_fst.prodMk
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))
  have ho : IsOpen W := (isOpen_lt hv.abs continuous_const).inter
    (isOpen_lt (continuous_slope hp).abs continuous_const)
  let K : Set (R2 × M) := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ univ
  have hk : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_univ
  have h0 : {(0 : Λ)} ×ˢ K ⊆ W := by
    rintro ⟨b, z, x⟩ ⟨hb, _⟩
    change b = 0 at hb
    subst b
    simp only [W, mem_ofPred_eq, hp.2.1, deriv_const, abs_zero, hd, and_self]
  obtain ⟨U, V, hU, _, hu, hkv, hw⟩ := generalized_tube_lemma isCompact_singleton hk ho h0
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hU.mem_nhds (hu (mem_singleton (0 : Λ))))
  refine ⟨r, hr, ?_⟩
  intro b hbr t ht x
  have hbu := hball (show b ∈ Metric.ball (0 : Λ) r by simpa using hbr)
  have hdiff : ContDiff ℝ ∞ (fun r : ℝ ↦ P b ((r, t), x)) :=
    ((P b).contMDiff.comp
      ((contDiff_id.prodMk contDiff_const).contMDiff.prodMk contMDiff_const)).contDiff
  refine ⟨hdiff.differentiable (by simp), ?_⟩
  intro s
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · have hm : (b, (s,t), x) ∈ W := hw ⟨hbu, hkv ⟨⟨hs, Ioo_subset_Icc_self ht⟩, mem_univ x⟩⟩
    exact ⟨hm.1.le, hm.2.le, fun hn ↦ (hn hs).elim⟩
  · have he : (fun r ↦ P b ((r, t), x)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs] with r hr
      exact hp.2.2 b (r, t) x hr
    rw [he.deriv_eq, deriv_const]
    simp only [hp.2.2 b (s, t) x hs, abs_zero, hd.le, implies_true, and_self]

variable [FiniteDimensional ℝ E] [CompactSpace M]

/-- The selected relative family in the original coordinates, with
the same two one-way members at every neck. -/
def relativeRoundTrip (A : StripData form) (Kf Kr : ContinuationData form)
    (P : ContinuationHamiltonian I M) (T : ℝ) : ContinuationData form :=
  ((compactRoundTrip A Kf Kr).data T).perturbHamiltonian P (relativeScale T)

omit [CompactSpace M] in
private theorem splice_value (A B : StripData form) (Kf Kr : ContinuationData form)
    (P Q R : ContinuationHamiltonian I M)
    (hF : Kf = (cylindricalContinuationBetween A B).perturbHamiltonian P 1)
    (hR : Kr = (cylindricalContinuationBetween B A).perturbHamiltonian Q 1)
    (T t : ℝ) (x : M) :
    (fun s ↦ (relativeRoundTrip A Kf Kr R T).hamiltonian ((s, t), x)) =
    paste (A.hamiltonian (t, x))
      (leg (A.hamiltonian (t, x)) (B.hamiltonian (t, x)) (fun s ↦ P ((s, t), x)))
      (leg (B.hamiltonian (t, x)) (A.hamiltonian (t, x)) (fun s ↦ Q ((s, t), x)))
      (fun s ↦ R ((s, t), x)) T := by
  subst Kf Kr
  funext s
  change A.hamiltonian (t, x) + χ T *
    ((leg (A.hamiltonian (t, x)) (B.hamiltonian (t, x))
        (fun r ↦ 1 * P ((r, t), x)) (s + 1 * T)) +
    χ s * (leg (B.hamiltonian (t, x)) (A.hamiltonian (t, x))
        (fun r ↦ 1 * Q ((r, t), x)) (s + (-1) * T) -
      leg (A.hamiltonian (t, x)) (B.hamiltonian (t, x))
        (fun r ↦ 1 * P ((r, t), x)) (s + 1 * T)) - A.hamiltonian (t, x)) -
      relativeScale T * R ((s, t), x) = _
  simp only [one_mul, neg_one_mul, paste]

/-- A common positive endpoint threshold precedes the choice of families.
The parameter radius then precedes the selection of the two regular members
and the central perturbation. The estimate takes a target supremum *inside*
the integral and the neck supremum *outside* it. -/
theorem small_round_trip (form : SmoothTwoForm I M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A B : StripData form,
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, |A.hamiltonian (t, x)| ≤ δ) →
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, |B.hamiltonian (t, x)| ≤ δ) →
      ∀ P Q : Λ → ContinuationHamiltonian I M, SmoothWindow P → SmoothWindow Q →
      ∃ r : ℝ, 0 < r ∧ ∀ bf br c : Λ, ‖bf‖ < r → ‖br‖ < r → ‖c‖ < r →
      ∀ Kf Kr : ContinuationData form,
        Kf = (cylindricalContinuationBetween A B).perturbHamiltonian (P bf) 1 →
        Kr = (cylindricalContinuationBetween B A).perturbHamiltonian (Q br) 1 →
        (∀ T : Ici (0 : ℝ), IntegrableOn
          (fun z ↦ ⨆ x, |(relativeRoundTrip A Kf Kr (P c) T).curvature z x|) openStrip) ∧
        BddAbove (Set.range (fun T : Ici (0 : ℝ) ↦ ∫ z in openStrip,
          ⨆ x, |(relativeRoundTrip A Kf Kr (P c) T).curvature z x|)) ∧
        (⨆ T : Ici (0 : ℝ), ∫ z in openStrip,
          ⨆ x, |(relativeRoundTrip A Kf Kr (P c) T).curvature z x|) < Real.pi := by
  obtain ⟨C, hC, hχ⟩ := cutoff_bound
  have hC0 := zero_lt_one.trans_le hC
  let δ := Real.pi / (100 * C)
  have hd : 0 < δ := div_pos Real.pi_pos (by positivity)
  have hscale : C * δ = Real.pi / 100 := by
    dsimp [δ]
    field_simp
  refine ⟨δ, hd, ?_⟩
  intro A B ha hb P Q hP hQ
  obtain ⟨rf, hrf, hp⟩ := shrink_window hP hd
  obtain ⟨rr, hrr, hq⟩ := shrink_window hQ hd
  refine ⟨min rf rr, lt_min hrf hrr, ?_⟩
  intro bf br c hf hr hc Kf Kr hF hR
  have hf' := hp bf (lt_min_iff.mp hf).1
  have hr' := hq br (lt_min_iff.mp hr).2
  have hc' := hp c (lt_min_iff.mp hc).1
  have bound (T : Ici (0 : ℝ)) :
      IntegrableOn (fun z ↦ ⨆ x, |(relativeRoundTrip A Kf Kr (P c) T).curvature z x|) openStrip ∧
      (∫ z in openStrip, ⨆ x, |(relativeRoundTrip A Kf Kr (P c) T).curvature z x|) ≤
        3 * (18 * (C * δ)) := by
    refine integrate_windows _ (T := T.val) (by positivity) ?_
    rintro ⟨s,t⟩ ht x
    change t ∈ Ioo (0 : ℝ) 1 at ht
    rw [length_formula, splice_value A B Kf Kr (P bf) (Q br) (P c) hF hR]
    obtain ⟨hu, hz⟩ := paste_bound (a := A.hamiltonian (t, x)) (s := s)
      hC hχ hd.le T.property (hc' t ht x)
      (leg_bound hC hχ (ha t ht x) (hb t ht x) (hf' t ht x) _)
      (leg_bound hC hχ (hb t ht x) (ha t ht x) (hr' t ht x) _)
    refine ⟨hu, fun ho ↦ hz ?_ ?_ ?_⟩
    · rintro ⟨hl, hh⟩
      exact ho (Or.inl (Or.inl ⟨⟨by linarith, by linarith⟩, ht⟩))
    · rintro ⟨hl, hh⟩
      exact ho (Or.inl (Or.inr ⟨⟨by linarith, by linarith⟩, ht⟩))
    · rintro ⟨hl, hh⟩
      exact ho (Or.inr ⟨⟨hl, by linarith⟩, ht⟩)
  let : Nonempty (Ici (0 : ℝ)) := ⟨⟨0, le_rfl⟩⟩
  refine ⟨fun T ↦ (bound T).1, ?_, (ciSup_le fun T ↦ (bound T).2).trans_lt ?_⟩
  · refine ⟨3 * (18 * (C * δ)), ?_⟩
    rintro _ ⟨T, rfl⟩
    exact (bound T).2
  rw [hscale]
  linarith [Real.pi_pos]

end JainFirst.Pairwise.NativeRelativeContinuation
