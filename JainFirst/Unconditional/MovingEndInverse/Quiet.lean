module

import all JainFirst.StripCompactnessRescaling

public import JainFirst.Unconditional.MovingEndInverse.Seen

/-! A fixed offset from a centre escaping the entire selected family
has vanishing mass. Such a centre has no concentration points. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology TauCeti

namespace JainFirst.Unconditional.MovingEndInverse

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy
  ContinuationChordEnds MovingHomotopyLevels ContinuationRemovable ContinuationChordMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {low : ℕ → ChordInterval → Set M} {U : Set M} {x y : ℕ → C(ChordInterval, M)}

variable {u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (x n) (y n)}
  {σ : ℕ → ℕ} {a : ℕ → ℝ}

def Quiet (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (x n) (y n))
    (σ : ℕ → ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ r : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, mass u (σ n) (a n + r) < ε

theorem Quiet.keep (h : Quiet u σ a) {τ : ℕ → ℕ} (ht : StrictMono τ) :
    Quiet u (σ ∘ τ) (a ∘ τ) :=
  fun r ε hε ↦ ht.tendsto_atTop.eventually (h r ε hε)

private theorem clipped {W : Set R2} (hw : W ⊆ closedStrip) {r : ℝ}
    (hr : ∀ z ∈ W, |z.1-r| ≤ 1) (c : ℝ) :
    shiftedContinuationWindow c W ⊆ shiftedContinuationWindow (c+r) disc := by
  rintro _ ⟨z,hz,rfl⟩
  let L := Complex.equivRealProdCLM
  let w : R2 := (z.1-r,z.2)
  refine ⟨w,⟨L.symm w,⟨?_,?_⟩,L.apply_symm_apply w⟩,?_⟩
  · exact hw hz
  · rw [Metric.mem_closedBall,dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |z.1-r| + |z.2| ≤ 2
    have H : z.2 ∈ Icc (0:ℝ) 1 := hw hz
    rw [abs_of_nonneg H.1]
    linarith [hr _ hz,H.2]
  ext <;> simp only [w,Prod.fst_add,Prod.snd_add]
  ring

theorem density_positive {A : ContinuationData form}
    {l h : ChordInterval → Set M} {i o : C(ChordInterval,M)}
    (w : ContinuationStrip A l h i o) {W : Set R2} (hm : MeasurableSet W)
    (hw : W ⊆ closedStrip) :
    0 ≤ᵐ[volume.restrict W] continuationDensity A w.map := by
  rw [EventuallyLE, ae_restrict_iff' hm]
  filter_upwards [closedStrip_ae_le_openStrip hw] with q hq h
  exact w.density_nonneg (hq h)

theorem Quiet.small (h : Quiet u σ a) {W : Set R2} (hw : W ⊆ closedStrip)
    {r : ℝ} (hr : ∀ z ∈ W, |z.1-r| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∫ q in shiftedContinuationWindow (a n) W,
      continuationDensity (D (σ n)) (u (σ n)).map q) < ε := by
  filter_upwards [h r ε hε] with n hn
  rw [mass,shiftedContinuationWindow_integral] at hn
  refine lt_of_le_of_lt ?_ hn
  have hs := shiftedContinuationWindow_subset_closedStrip (a n+r) disc_strip
  exact setIntegral_mono_set ((continuationDensity_integrable_closed (u (σ n))).mono_set hs)
    (density_positive (u (σ n))
      (shiftedContinuationWindow_measurable _ disc_compact.measurableSet) hs)
    (Eventually.of_forall (clipped hw hr (a n)))

theorem Quiet.empty (h : Quiet u σ a)
    {K : Set M} {δ B : ℝ} {D' : ContinuationData form} {l : ℝ → Set M}
    {Z : Finset R2} {v : R2 → M} (hδ : 0 < δ)
    (hp : Profile u K δ B σ a D' l Z v) : Z = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.2
  intro z hz
  have hr (q : R2) (hq : q ∈ relativeBall z 1) : |q.1-z.1| ≤ 1 := by
    have hd := mem_ball.1 hq.1
    rw [Prod.dist_eq,Real.dist_eq,max_lt_iff] at hd
    exact hd.1.le
  obtain ⟨n,hs,hb⟩ := ((h.small inter_subset_right hr hδ).and (hp.1.2.2.1 z hz 1 zero_lt_one)).exists
  rw [← shiftedContinuationWindow_integral] at hs
  exact hs.not_ge hb

end JainFirst.Unconditional.MovingEndInverse
