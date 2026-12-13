module

public import JainFirst.Unconditional.FixedContinuationFiniteness.MassVanish

public import JainFirst.Unconditional.MovingEndInverse.Recorded

/-! When the principal member uses the full energy, all charges on sets escaping almost every point vanish, including for varying data. -/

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

open JainFirst.Unconditional.FixedContinuationFiniteness
variable {i o : C(ChordInterval,M)}
  (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) i o)
  {σ : ℕ → ℕ} {a : ℕ → ℝ} {Z : Finset R2} {X : Layer form}

local notation "saw" => Seen (x := fun _ ↦ i) (y := fun _ ↦ o)
local notation "paid" => Pays (high := fun _ _ ↦ U) (x := fun _ ↦ i) (y := fun _ ↦ o)

theorem principal_density_ae (ha : ∀ n, a n = 0) (h : (saw) u σ a Z X.strip) :
    ∀ᵐ q ∂volume.restrict closedStrip,
      Tendsto (fun n ↦ continuationDensity (D (σ n)) (u (σ n)).map q)
        atTop (𝓝 (continuationDensity X.data X.strip.map q)) := by
  have hz : ∀ᵐ q : R2 ∂volume, q ∉ (Z : Set R2) :=
    measure_eq_zero_iff_ae_notMem.1 (Z.finite_toSet.measure_zero volume)
  apply (ae_restrict_iff' (isClosed_Icc.preimage continuous_snd).measurableSet).2
  filter_upwards [hz,closedStrip_ae_le_openStrip (S := closedStrip) Subset.rfl] with q hq h' hc
  simpa only [ha,Prod.mk_zero_zero,add_zero] using h.2 q ⟨h' hc,hq⟩

theorem principal_vanishing (ha : ∀ n, a n = 0) (h : (saw) u σ a Z X.strip)
    (hE : Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 X.strip.energy))
    (W : ℕ → Set R2) (hm : ∀ n, MeasurableSet (W n))
    (hw : ∀ n, W n ⊆ closedStrip)
    (hoff : ∀ᵐ q ∂volume, ∀ᶠ n in atTop, q ∉ W n) :
    Tendsto (fun n ↦ ∫ q in W n, continuationDensity (D (σ n)) (u (σ n)).map q)
      atTop (𝓝 0) := by
  have hn (n) : 0 ≤ᵐ[volume.restrict closedStrip]
      continuationDensity (D (σ n)) (u (σ n)).map := by
    apply (ae_restrict_iff' (isClosed_Icc.preimage continuous_snd).measurableSet).2
    filter_upwards [closedStrip_ae_le_openStrip (S := closedStrip) Subset.rfl] with z hz hzW
    exact (u _).density_nonneg (hz hzW)
  have hc := moving_mass_vanishes
    (fun n ↦ continuationDensity (D (σ n)) (u (σ n)).map)
    (continuationDensity X.data X.strip.map)
    (fun n ↦ continuationDensity_integrable_closed (u _))
    (continuationDensity_integrable_closed X.strip) hn (principal_density_ae u (X := X) ha h)
    (by simpa only [continuation_integral_closed_eq_energy] using hE) W hm (ae_restrict_of_ae hoff)
  refine hc.congr' (Eventually.of_forall fun n ↦ ?_)
  rw [Measure.restrict_restrict (hm n),inter_eq_left.mpr (hw n)]


end JainFirst.Unconditional.MovingEndInverse
