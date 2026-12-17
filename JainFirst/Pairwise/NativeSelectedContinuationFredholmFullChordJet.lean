module

public import JainFirst.Native.StripAnalysis.TailC1Composition
import all JainFirst.Native.StripAnalysis.TailC1Composition
public import JainFirst.Unconditional.ContinuationEndJets.Interfaces
public import JainFirst.Pairwise.CobordismFixedBoundaryFrameMatrixProfile
import all JainFirst.Floer.StripDomain
import Mathlib.Analysis.Calculus.MeanValue

/-! A continuation end need not be a constant path. These estimates compare
pointwise with the full chord and retain the transverse derivative of the
end profile, which is essential in a physical Hamiltonian chart. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)
open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Floer.closedStrip
local notation "Collar" o => ite (o = true) (atBot : Filter ℝ) atTop

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Comparison with an actual reference profile, not a frozen midpoint.
Both derivatives use the closed-strip spatial jet in operator norm. -/
def FullChordJet (f a : Point → V) (l : Filter ℝ) (ρ : ℝ → ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ s in l, ∀ t ∈ Width,
    ‖f (s,t) - a (s,t)‖ +
      ‖fderivWithin ℝ f S (s,t) - fderivWithin ℝ a S (s,t)‖ ≤ C * ρ s

/-- Smooth readout preserves a full chord jet at the already given rate.
Unlike the constant-end estimate, both derivative terms are necessary. -/
theorem FullChordJet.comp [ProperSpace V] {f a : Point → V} {l : Filter ℝ} {ρ : ℝ → ℝ}
    (h : FullChordJet f a l ρ)
    (hf : DifferentiableOn ℝ f S) (ha : DifferentiableOn ℝ a S)
    (g : V → W) (hg : ContDiff ℝ ∞ g)
    {R A : ℝ} (hA : 0 ≤ A)
    (hfB : ∀ z ∈ S, f z ∈ closedBall (0 : V) R)
    (haB : ∀ z ∈ S, a z ∈ closedBall (0 : V) R)
    (hdB : ∀ z ∈ S, ‖fderivWithin ℝ a S z‖ ≤ A) :
    FullChordJet (g ∘ f) (g ∘ a) l ρ := by
  let B := closedBall (0 : V) R
  let D := fderiv ℝ g
  have hc : IsCompact B := isCompact_closedBall _ _
  have hD : ContDiff ℝ ∞ D := (contDiff_infty_iff_fderiv.1 hg).2
  obtain ⟨B₀, hB₀⟩ := hc.exists_bound_of_continuousOn hD.continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ := hc.exists_bound_of_continuousOn
    (hD.continuous_fderiv (by simp)).continuousOn
  let C₀ := max (1 : ℝ) B₀
  let C₁ := max (1 : ℝ) B₁
  have hC₀ : 0 < C₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hC₁ : 0 < C₁ := zero_lt_one.trans_le (le_max_left _ _)
  have hB₀' : ∀ x ∈ B, ‖D x‖ ≤ C₀ := fun x hx ↦ (hB₀ x hx).trans (le_max_right _ _)
  have hB₁' : ∀ x ∈ B, ‖fderiv ℝ D x‖ ≤ C₁ := fun x hx ↦ (hB₁ x hx).trans (le_max_right _ _)
  have hconv : Convex ℝ B := convex_closedBall _ _
  obtain ⟨C, hC, hTail⟩ := h
  refine ⟨(C₀ + C₁ * A) * C, mul_pos (add_pos_of_pos_of_nonneg hC₀
    (mul_nonneg hC₁.le hA)) hC, ?_⟩
  filter_upwards [hTail] with s hs
  intro t ht
  let z : Point := (s,t)
  have hz : z ∈ S := ht
  let U := fderivWithin ℝ f S z
  let U' := fderivWithin ℝ a S z
  have h0 := hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun p _ ↦ hg.differentiable (by simp) p) hB₀' (haB z hz) (hfB z hz)
  have h1 := hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun p _ ↦ hD.differentiable (by simp) p) hB₁' (haB z hz) (hfB z hz)
  have hf' : fderivWithin ℝ (g ∘ f) S z = (D (f z)).comp U :=
    (((hg.differentiable (by simp) (f z)).hasFDerivAt).comp_hasFDerivWithinAt z
      (hf z hz).hasFDerivWithinAt).fderivWithin (uniqueDiffOn_closedStrip z hz)
  have ha' : fderivWithin ℝ (g ∘ a) S z = (D (a z)).comp U' :=
    (((hg.differentiable (by simp) (a z)).hasFDerivAt).comp_hasFDerivWithinAt z
      (ha z hz).hasFDerivWithinAt).fderivWithin (uniqueDiffOn_closedStrip z hz)
  have hsplit : (D (f z)).comp U - (D (a z)).comp U' =
      (D (f z)).comp (U - U') + (D (f z) - D (a z)).comp U' := by
    apply ContinuousLinearMap.ext
    intro v
    simp
  have hDf : ‖(D (f z)).comp (U - U')‖ ≤ C₀ * ‖U - U'‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hB₀' _ (hfB z hz)) (norm_nonneg _))
  have hDa : ‖(D (f z) - D (a z)).comp U'‖ ≤ (C₁ * ‖f z - a z‖) * A :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul h1 (hdB z hz) (norm_nonneg _) (mul_nonneg hC₁.le (norm_nonneg _)))
  change ‖g (f z) - g (a z)‖ + ‖fderivWithin ℝ (g ∘ f) S z - fderivWithin ℝ (g ∘ a) S z‖ ≤ _
  rw [hf', ha', hsplit]
  calc
    _ ≤ C₀ * ‖f z - a z‖ + (C₀ * ‖U - U'‖ + (C₁ * ‖f z - a z‖) * A) :=
      add_le_add h0 ((norm_add_le _ _).trans (add_le_add hDf hDa))
    _ ≤ (C₀ + C₁ * A) * (‖f z - a z‖ + ‖U - U'‖) := by
      have hN := mul_nonneg (mul_nonneg hC₁.le hA) (norm_nonneg (U - U'))
      nlinarith only [hN]
    _ ≤ (C₀ + C₁ * A) * (C * ρ s) :=
      mul_le_mul_of_nonneg_left (hs t ht) (add_nonneg hC₀.le (mul_nonneg hC₁.le hA))
    _ = _ := (mul_assoc _ _ _).symm


/-- Affine sampling in the transverse coordinate preserves both full
longitudinal and transverse differences at the original rate. -/
theorem FullChordJet.affineSamples {ι : Type} [Fintype ι]
    {f a : Point → V} {l : Filter ℝ} {ρ : ℝ → ℝ}
    (h : FullChordJet f a l ρ)
    (hf : DifferentiableOn ℝ f S) (ha : DifferentiableOn ℝ a S)
    (u : ι → ℝ) (hu : ∀ i, u i ∈ Width) :
    FullChordJet (fun z i ↦ f (stripAffineSample (u i) z))
      (fun z i ↦ a (stripAffineSample (u i) z)) l ρ := by
  let L (i : ι) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (u i • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL (i : ι) : ‖L i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change max ‖z.1‖ ‖u i * z.2‖ ≤ 1 * max ‖z.1‖ ‖z.2‖
    rw [one_mul, norm_mul, Real.norm_of_nonneg (hu i).1]
    exact max_le (le_max_left _ _) ((mul_le_of_le_one_left (norm_nonneg _) (hu i).2).trans (le_max_right _ _))
  obtain ⟨C, hC, hTail⟩ := h
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hTail] with s hs
  intro t ht
  let z : Point := (s,t)
  have hz : z ∈ S := ht
  let q (i : ι) := stripAffineSample (u i) z
  have hq (i : ι) : q i ∈ S := stripAffineSample_mapsTo (hu i) hz
  have hd (g : Point → V) (hg : DifferentiableOn ℝ g S) :
      fderivWithin ℝ (fun w i ↦ g (stripAffineSample (u i) w)) S z =
        ContinuousLinearMap.pi (fun i ↦ (fderivWithin ℝ g S (q i)).comp (L i)) := by
    apply HasFDerivWithinAt.fderivWithin _ (uniqueDiffOn_closedStrip z hz)
    apply hasFDerivWithinAt_pi.2
    intro i
    exact (hg _ (hq i)).hasFDerivWithinAt.comp z
      (hasFDerivAt_stripAffineSample (u i) z).hasFDerivWithinAt (stripAffineSample_mapsTo (hu i))
  have hdEq : fderivWithin ℝ (fun w i ↦ f (stripAffineSample (u i) w)) S z -
      fderivWithin ℝ (fun w i ↦ a (stripAffineSample (u i) w)) S z =
      ContinuousLinearMap.pi (fun i ↦ (fderivWithin ℝ f S (q i) - fderivWithin ℝ a S (q i)).comp (L i)) := by
    rw [hd f hf, hd a ha]
    apply ContinuousLinearMap.ext
    intro v
    funext i
    rfl
  have hN : 0 ≤ C * ρ s := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hs t ht)
  have hBound (i : ι) :
      ‖f (q i) - a (q i)‖ +
      ‖fderivWithin ℝ f S (q i) - fderivWithin ℝ a S (q i)‖ ≤ C * ρ s := hs (q i).2 (hq i)
  have hval : ‖(fun i ↦ f (q i)) - (fun i ↦ a (q i))‖ ≤ C * ρ s :=
    (pi_norm_le_iff_of_nonneg hN).2 (fun i ↦
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hBound i))
  have hder : ‖ContinuousLinearMap.pi
      (fun i ↦ (fderivWithin ℝ f S (q i) - fderivWithin ℝ a S (q i)).comp (L i))‖ ≤ C * ρ s := by
    apply ContinuousLinearMap.opNorm_le_bound _ hN
    intro v
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hN (norm_nonneg v))).2
    intro i
    change ‖((fderivWithin ℝ f S (q i) - fderivWithin ℝ a S (q i)).comp (L i)) v‖ ≤ _
    apply ContinuousLinearMap.le_of_opNorm_le
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hL i)).trans
        ((le_add_of_nonneg_left (norm_nonneg _)).trans (hBound i)))
  rw [hdEq]
  exact (add_le_add hval hder).trans_eq (by ring)




/-- Simultaneous relative first jets for finitely many factor frames. -/
theorem FullChordJet.pi {ι : Type} [Fintype ι]
    {f a : Point → ι → V} {l : Filter ℝ} {ρ : ℝ → ℝ}
    (hρ : ∀ s, 0 ≤ ρ s)
    (h : ∀ i, FullChordJet (fun z ↦ f z i) (fun z ↦ a z i) l ρ)
    (hf : DifferentiableOn ℝ f S) (ha : DifferentiableOn ℝ a S) :
    FullChordJet f a l ρ := by
  classical
  choose C hC hTail using h
  let B : ℝ := 1 + ∑ i, C i
  have hB : 0 < B := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ ↦ (hC i).le)
  have hcB (i : ι) : C i ≤ B := (Finset.single_le_sum (f := C)
    (fun j _ ↦ (hC j).le) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have hEvery := Filter.eventually_all.2 hTail
  refine ⟨2 * B, by positivity, ?_⟩
  filter_upwards [hEvery] with s hEvery
  intro t ht
  let z : Point := (s,t)
  have hz : z ∈ S := ht
  have hd (g : Point → ι → V) (hg : DifferentiableOn ℝ g S) :
      fderivWithin ℝ g S z = ContinuousLinearMap.pi (fun i ↦
        fderivWithin ℝ (fun w ↦ g w i) S z) := by
    apply HasFDerivWithinAt.fderivWithin _ (uniqueDiffOn_closedStrip z hz)
    apply hasFDerivWithinAt_pi.2
    exact fun i ↦ (differentiableWithinAt_pi.1 (hg z hz) i).hasFDerivWithinAt
  have hCast : fderivWithin ℝ f S z - fderivWithin ℝ a S z = ContinuousLinearMap.pi
      (fun i ↦ fderivWithin ℝ (fun w ↦ f w i) S z - fderivWithin ℝ (fun w ↦ a w i) S z) := by
    rw [hd f hf, hd a ha]
    apply ContinuousLinearMap.ext
    intro v
    funext i
    rfl
  have hB' (i : ι) := (hEvery i t ht).trans (mul_le_mul_of_nonneg_right (hcB i) (hρ s))
  have hBound : 0 ≤ B * ρ s := mul_nonneg hB.le (hρ s)
  have hv : ‖f z - a z‖ ≤ B * ρ s := (pi_norm_le_iff_of_nonneg hBound).2
    (fun i ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hB' i))
  have hD : ‖fderivWithin ℝ f S z - fderivWithin ℝ a S z‖ ≤ B * ρ s := by
    rw [hCast]
    apply ContinuousLinearMap.opNorm_le_bound _ hBound
    intro v
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hBound (norm_nonneg _))).2
    intro i
    exact ((fderivWithin ℝ (fun w ↦ f w i) S z -
      fderivWithin ℝ (fun w ↦ a w i) S z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (norm_nonneg _)).trans (hB' i)) (norm_nonneg _))
  exact (add_le_add hv hD).trans_eq (by ring)

/-- Combine two actual relative first jets in their literal product norm. -/
theorem FullChordJet.prodMk {f a : Point → V} {g b : Point → W}
    {l : Filter ℝ} {ρ : ℝ → ℝ} (h₀ : FullChordJet f a l ρ)
    (h₁ : FullChordJet g b l ρ)
    (hf : DifferentiableOn ℝ f S) (ha : DifferentiableOn ℝ a S)
    (hg : DifferentiableOn ℝ g S) (hb : DifferentiableOn ℝ b S) :
    FullChordJet (fun z ↦ (f z, g z)) (fun z ↦ (a z, b z)) l ρ := by
  obtain ⟨C₀, hC₀, hTail₀⟩ := h₀
  obtain ⟨C₁, hC₁, hTail₁⟩ := h₁
  refine ⟨C₀ + C₁, add_pos hC₀ hC₁, ?_⟩
  filter_upwards [hTail₀, hTail₁] with s hT₀ hT₁ t ht
  let z : Point := (s,t)
  have hz : z ∈ S := ht
  let F := fderivWithin ℝ f S z - fderivWithin ℝ a S z
  let G := fderivWithin ℝ g S z - fderivWithin ℝ b S z
  have hdf := ((hf z hz).hasFDerivWithinAt.prodMk (hg z hz).hasFDerivWithinAt).fderivWithin
    (uniqueDiffOn_closedStrip z hz)
  have hda := ((ha z hz).hasFDerivWithinAt.prodMk (hb z hz).hasFDerivWithinAt).fderivWithin
    (uniqueDiffOn_closedStrip z hz)
  have he : fderivWithin ℝ (fun w ↦ (f w, g w)) S z -
      fderivWithin ℝ (fun w ↦ (a w, b w)) S z = F.prod G := by
    rw [hdf, hda]
    apply ContinuousLinearMap.ext
    intro w
    rfl
  have hNorm : ‖F.prod G‖ ≤ ‖F‖ + ‖G‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    change max ‖F w‖ ‖G w‖ ≤ (‖F‖ + ‖G‖) * ‖w‖
    exact max_le ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)))
      ((G.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)))
  rw [he]
  change max ‖f z - a z‖ ‖g z - b z‖ + ‖F.prod G‖ ≤ (C₀+C₁) * ρ s
  have he' : max ‖f z - a z‖ ‖g z - b z‖ ≤ ‖f z - a z‖ + ‖g z - b z‖ :=
    max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hT₀' : ‖f z - a z‖ + ‖F‖ ≤ C₀ * ρ s := hT₀ t ht
  have hT₁' : ‖g z - b z‖ + ‖G‖ ≤ C₁ * ρ s := hT₁ t ht
  rw [add_mul]
  linarith only [he', hNorm, hT₀', hT₁']

/-- Replacing a profile by an equal germ on the genuine end collar
preserves the full jet, including the derivative at the strip boundary. -/
theorem FullChordJet.congr {f a g b : Point → V} {l : Filter ℝ} {ρ : ℝ → ℝ}
    (h : FullChordJet f a l ρ)
    (hf : ∀ᶠ s in l, ∀ t ∈ Width, f (s,t) = g (s,t) ∧ f =ᶠ[𝓝[S] (s,t)] g)
    (ha : ∀ᶠ s in l, ∀ t ∈ Width, a (s,t) = b (s,t) ∧ a =ᶠ[𝓝[S] (s,t)] b) :
    FullChordJet g b l ρ := by
  obtain ⟨C, hC, hT⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hT, hf, ha] with s hT hf ha t ht
  obtain ⟨hfv, hfe⟩ := hf t ht
  obtain ⟨hav, hae⟩ := ha t ht
  rw [← hfv, ← hav, ← hfe.fderivWithin_eq_of_mem ht, ← hae.fderivWithin_eq_of_mem ht]
  exact hT t ht

/-- Equal germs have zero relative first jet, at any nonnegative profile. -/
theorem FullChordJet.refl (f : Point → V) (l : Filter ℝ) (ρ : ℝ → ℝ) (hρ : ∀ s, 0 ≤ ρ s) :
    FullChordJet f f l ρ := by
  refine ⟨1, one_pos, Eventually.of_forall fun s t _ ↦ ?_⟩
  simpa only [sub_self, norm_zero, zero_add, one_mul] using hρ s

/-- A smooth finite readout on a neighbourhood of a compact end range can
be chosen globally smooth without changing any of its germs there. -/
theorem exists_smoothReadout_eq_near_compact [FiniteDimensional ℝ V]
    {K U : Set V} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (g : V → W) (hg : ContDiffOn ℝ ∞ g U) :
    ∃ G : V → W, ContDiff ℝ ∞ G ∧
      ∃ V₀ : Set V, IsOpen V₀ ∧ K ⊆ V₀ ∧ EqOn G g V₀ := by
  obtain ⟨χ, hχ, _, hPlateau, _, hSupport⟩ := hK.exists_contDiff_cutoff hU hKU
  let G (x : V) := χ x • g x
  have hG : ContDiff ℝ ∞ G := hg.contDiff_smul_of_tsupport_subset hU hχ.contDiffOn hSupport
  refine ⟨G, hG, interior {x | χ x = 1}, isOpen_interior, hPlateau, ?_⟩
  intro x hx
  have hx' : χ x = 1 := interior_subset hx
  simp [G, hx']

variable [FiniteDimensional ℝ V]

/-- The published full physical end jets supply the comparison rate at
both signs for the exact ambient inclusion. Here `out = true` is the
negative longitudinal end; no relabelling of input and output is allowed. -/
theorem fullChordJet_of_endJets
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : ContinuationData form}
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip D lower upper input output)
    (out : Bool) (g : C(ChordInterval, M)) {r : ℝ}
    (hEnd : ContinuationEndJetsAt u out g r)
    (i : M → V) (hi : ContMDiff I 𝓘(ℝ, V) ∞ i)
    (hg : ContDiffOn ℝ ∞ (fun z : Point ↦ i (g (chordParameter z.2))) S) :
    FullChordJet (i ∘ stripMap u.map) (fun z ↦ i (g (chordParameter z.2)))
      (Collar out) (fun s ↦ Real.exp (-r * |s|)) := by
  obtain ⟨C₀, R₀, hC₀, _, h₀⟩ := hEnd.1 i hi 0
  obtain ⟨C₁, R₁, hC₁, _, h₁⟩ := hEnd.1 i hi 1
  let f := i ∘ stripMap u.map
  let a := fun z : Point ↦ i (g (chordParameter z.2))
  have hf : ContDiffOn ℝ ∞ f S := (hi.comp_contMDiffOn u.smooth).contDiffOn
  have h₀' : ∀ s t : ℝ, t ∈ Width → (if out then s ≤ -R₀ else R₀ ≤ s) →
      ‖f (s,t) - a (s,t)‖ ≤ C₀ * Real.exp (-r * |s|) := by
    intro s t ht hs
    simpa [f, a] using h₀ s t ht hs
  have h₁' : ∀ s t : ℝ, t ∈ Width → (if out then s ≤ -R₁ else R₁ ≤ s) →
      ‖fderivWithin ℝ f S (s,t) - fderivWithin ℝ a S (s,t)‖ ≤ C₁ * Real.exp (-r * |s|) := by
    intro s t ht hs
    have hu := uniqueDiffOn_closedStrip (s,t) ht
    have hdf := hf.differentiableOn (by simp) (s,t) ht
    have hda := hg.differentiableOn (by simp) (s,t) ht
    have h := h₁ s t ht hs
    rw [norm_iteratedFDerivWithin_one _ hu] at h
    change ‖fderivWithin ℝ (fun z ↦ f z - a z) S (s,t)‖ ≤ C₁ * Real.exp (-r * |s|) at h
    rw [fderivWithin_fun_sub hu hdf hda] at h
    exact h
  have hs₀ : ∀ᶠ s in Collar out, if out then s ≤ -R₀ else R₀ ≤ s := by
    cases out
    · exact eventually_ge_atTop R₀
    · exact eventually_le_atBot (-R₀)
  have hs₁ : ∀ᶠ s in Collar out, if out then s ≤ -R₁ else R₁ ≤ s := by
    cases out
    · exact eventually_ge_atTop R₁
    · exact eventually_le_atBot (-R₁)
  refine ⟨1 + C₀ + C₁, by positivity, ?_⟩
  filter_upwards [hs₀, hs₁] with s hR₀ hR₁ t ht
  have hex : 0 ≤ Real.exp (-r * |s|) := Real.exp_nonneg _
  nlinarith only [h₀' s t ht hR₀, h₁' s t ht hR₁, hex]

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
