module

public import JainFirst.Unconditional.FixedContinuationFiniteness.MassVanish
public import JainFirst.Unconditional.FixedContinuationFiniteness.EnergySum
import all JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingGraphCore
import all JainFirst.Floer.ContinuationCore

/-! If the central level has all the energy then every moving window that escapes almost every point loses its mass. The completed central strip may initially have a finite puncture set. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationFiniteness

open JainFirst.Floer
open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width


open JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.EquationPassage
  JainFirst.Unconditional.ContinuationRemovable JainFirst.Unconditional.ContinuationChordMatching

set_option linter.unusedSectionVars false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

  {ends : Bool → StripData form} {lo hi target : Bool → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ} {F : ContinuationCentreFamily Pred N}
  {S : OrderedCentreRefinement F} {δc δe B χ : ℝ} {Zc : Finset ℂ} {vc : Point → M}
  (C : MatchedLevelChain ends lo hi target u S δc δe B χ Zc vc)

theorem central_density_ae (hf : form.IsNondegenerate) :
    ∀ᵐ q ∂volume.restrict closedStrip,
      Tendsto (fun n ↦ continuationDensity D (u (S.subsequence n)).map q)
        atTop (𝓝 (continuationDensity D C.central.strip.map q)) := by
  let Z : Set Point := (physicalPunctures Zc : Set Point)
  have hz : Z.Finite := (physicalPunctures Zc).finite_toSet
  have hopen : IsOpen ((openStrip : Set Point) \ Z) :=
    (isOpen_Ioo.preimage continuous_snd).sdiff hz.isClosed
  have hzae : ∀ᵐ q : Point ∂volume, q ∉ Z :=
    measure_eq_zero_iff_ae_notMem.1 (hz.measure_zero volume)
  apply (ae_restrict_iff' (isClosed_Icc.preimage continuous_snd).measurableSet).2
  filter_upwards [hzae, closedStrip_ae_le_openStrip (S := closedStrip) Subset.rfl] with q hq h hc
  have ho : q ∈ openStrip \ Z := ⟨h hc,hq⟩
  have hev : stripMap C.central.strip.map =ᶠ[𝓝 q] vc :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds ho)
      fun y hy ↦ C.central.agrees y ⟨Ioo_subset_Icc_self hy.1,hy.2⟩
  have hq' := ordered_central_density_readout hf u C.central.level ho
  rw [continuationLimitDensity_eq_native] at hq'
  have eq : continuationDensity D C.central.strip.map q = localContinuationDensity D vc q := by
    rw [continuationDensity_eq_continuationRawDensity, continuationRawDensity_congr hev,
      continuationRawDensity_eq_local]
  rw [eq]
  exact hq'

theorem vanishing_charge (hf : form.IsNondegenerate)
    (hE : Tendsto (fun n ↦ (u (S.subsequence n)).energy) atTop (𝓝 C.central.strip.energy))
    (W : ℕ → Set Point) (hm : ∀ n, MeasurableSet (W n))
    (hw : ∀ n, W n ⊆ closedStrip)
    (hoff : ∀ᵐ q ∂volume, ∀ᶠ n in atTop, q ∉ W n) :
    Tendsto (fun n ↦ ∫ q in W n, continuationDensity D (u (S.subsequence n)).map q)
      atTop (𝓝 0) := by
  have hn (n) : 0 ≤ᵐ[volume.restrict closedStrip]
      continuationDensity D (u (S.subsequence n)).map := by
    apply (ae_restrict_iff' (isClosed_Icc.preimage continuous_snd).measurableSet).2
    filter_upwards [closedStrip_ae_le_openStrip (S := closedStrip) Subset.rfl] with z hz hzW
    exact (u _).density_nonneg (hz hzW)
  have h := moving_mass_vanishes (fun n ↦ continuationDensity D (u (S.subsequence n)).map)
    (continuationDensity D C.central.strip.map)
    (fun n ↦ continuationDensity_integrable_closed (u _))
    (continuationDensity_integrable_closed C.central.strip) hn (central_density_ae C hf)
    (by simpa only [continuation_integral_closed_eq_energy] using hE) W hm (ae_restrict_of_ae hoff)
  refine h.congr' (Eventually.of_forall fun n ↦ ?_)
  rw [Measure.restrict_restrict (hm n),inter_eq_left.mpr (hw n)]

end JainFirst.Unconditional.FixedContinuationFiniteness
