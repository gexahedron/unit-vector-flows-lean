module

public import JainFirst.Pairwise.NativeOrdinarySliceClosenessBodyMass
public import JainFirst.Floer.StripBreakMassBudget
public import JainFirst.NativeStripProfileCore
import all JainFirst.NativeStripProfileCore
public import JainFirst.NativeStripShiftMass
import all JainFirst.StripCompactnessRescaling
import all JainFirst.StripBubble2Separation
import all JainFirst.Floer.StripBreakMassBudget

/-!
The accounting windows are centred at the two *given* profile shifts.
One step of padding makes the closed bodies disjoint from all radius-two
windows on the complementary real necks. No lost physical energy is
assumed in reading the body limits.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinarySliceCoverage

open Floer Floer.V4 NativeInterface.V2 StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 180000

local notation "Point" => (ℝ × ℝ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {D : StripData (sphereProductForm (Dart E))} {stage : Finset E}
  {input middle output : HamiltonianChord D G.vertexConstraint (edgeStage stage)}

/-- A buffered compact body in the original complex source. -/
@[expose] def ordinarySliceAccountingBody (R : ℝ) : Set ℂ := stripProfileCore ∅ (R-3) 0

theorem isCompact_ordinarySliceAccountingBody (R : ℝ) :
    IsCompact (ordinarySliceAccountingBody R) := isCompact_stripProfileCore _ _ _

theorem ordinarySliceAccountingBody_subset_strip (R : ℝ) :
    ordinarySliceAccountingBody R ⊆ complexStrip := fun _ hz ↦ hz.1.1

include φ in
/-- Translated physical C0 comparison implies exact convergence of the
mass on any fixed compact accounting window at those nominal centres. -/
theorem tendsto_ordinary_shifted_bodyMass
    (w : ℕ → Strip D input output)
    {i o : HamiltonianChord D G.vertexConstraint (edgeStage stage)} (u : Strip D i o) (a : ℕ → ℝ)
    (h : ∀ K : Set Point, IsCompact K → K ⊆ Floer.closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z + (a n,0))) (stripMap u.map) atTop K)
    (K : Set ℂ) (hK : IsCompact K) (hKS : K ⊆ complexStrip) :
    Tendsto (fun n ↦ ∫ z in affineFootprint (a n : ℂ) 1 K, (w n).complexDensity z) atTop
      (𝓝 (∫ z in K, u.complexDensity z)) := by
  let e := Complex.equivRealProdCLM
  have hWin : TendstoLocallyUniformlyOn
      (fun n ↦ ((w n).longitudinalShift (a n)).complexMap) u.complexMap atTop complexStrip := by
    apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
    intro z _
    let B := complexStrip ∩ closedBall z 1
    have hc : IsCompact B := (isCompact_closedBall z 1).inter_left isClosed_complexStrip
    have hs : B ⊆ complexStrip := inter_subset_left
    have he : e '' B ⊆ Floer.closedStrip := by
      rintro _ ⟨x,hx,rfl⟩
      change x.im ∈ Icc (0:ℝ) 1
      simpa only [complexStrip,mem_ofPred_eq] using hs hx
    refine ⟨B,inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (closedBall_mem_nhds _ one_pos)),?_⟩
    have hh := h (e '' B) (hc.image e.continuous) he
    rw [Metric.tendstoUniformlyOn_iff] at hh ⊢
    intro ε hε
    filter_upwards [hh ε hε] with n hn x hx
    have h₀ := hn (e x) (mem_image_of_mem e hx)
    rw [Strip.longitudinalShift_complexMap]
    change dist (stripMap u.map (e x)) (stripMap (w n).map (e (x + (a n : ℂ)))) < ε
    have ha : e (a n : ℂ) = (a n,0) := rfl
    simpa only [map_add,ha] using h₀
  have hMass := tendsto_ordinary_compactBodyMass_of_values G φ
    (fun n ↦ (w n).longitudinalShift (a n)) u hWin K hK hKS
  simpa only [Strip.longitudinalShift_mass _ _ hK.measurableSet] using hMass

/-- Each compact accounting body fits strictly inside the already proved
open buffered body, so the exact existing geometric containment applies. -/
theorem ordinarySliceAccountingBody_shift_subset (a R : ℝ) :
    affineFootprint (a : ℂ) 1 (ordinarySliceAccountingBody R) ⊆ twoLevelAccountingBody a R := by
  rintro _ ⟨z,hz,rfl⟩
  have hzR : |z.re| ≤ R-3 := by simpa only [mem_ofPred_eq] using hz.1.2
  have h := abs_le.mp hzR
  change ((a : ℂ) + (1 : ℝ) • z).re ∈ Ioo (a - R + 2) (a + R - 2)
  rw [one_smul,Complex.add_re,Complex.ofReal_re]
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

omit [Fintype V] [DecidableEq E] in
/-- The buffered closed bodies still exhaust each original total energy. -/
theorem tendsto_ordinarySliceAccountingBody_energy (u : Strip D input output) :
    Tendsto (fun R : ℝ ↦ ∫ z in ordinarySliceAccountingBody R, u.complexDensity z) atTop (𝓝 u.energy) := by
  have hK (R : ℝ) : MeasurableSet (ordinarySliceAccountingBody R) :=
    (isCompact_ordinarySliceAccountingBody R).measurableSet
  have hlim : ∀ᵐ z, Tendsto (fun R : ℝ ↦ (ordinarySliceAccountingBody R).indicator u.complexDensity z)
      atTop (𝓝 (u.complexDensity z)) := by
    filter_upwards with z
    by_cases hz : z ∈ complexStrip
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (|z.re| + 3)] with R hR
      have hzR : |z.re| ≤ R - 3 := le_sub_iff_add_le.mpr hR
      have hm : z ∈ ordinarySliceAccountingBody R :=
        ⟨⟨hz, (by simpa only [mem_ofPred_eq] using hzR)⟩, by simp⟩
      rw [indicator_of_mem hm]
    · have hzero : u.complexDensity z = 0 := by
        unfold Strip.complexDensity
        apply indicator_of_notMem
        intro h
        apply hz
        exact Ioo_subset_Icc_self h
      rw [hzero]
      exact tendsto_const_nhds.congr fun R ↦
        (indicator_of_notMem (fun hn ↦ hz (ordinarySliceAccountingBody_subset_strip R hn)) _).symm
  have hnorm (R : ℝ) : ∀ᵐ z, ‖(ordinarySliceAccountingBody R).indicator u.complexDensity z‖ ≤
      ‖u.complexDensity z‖ := Eventually.of_forall fun z ↦ by
    by_cases hz : z ∈ ordinarySliceAccountingBody R <;> simp [hz]
  have ht := tendsto_integral_filter_of_dominated_convergence (fun z : ℂ ↦ ‖u.complexDensity z‖)
    (Eventually.of_forall fun R ↦ (u.integrable_complexDensity.indicator (hK R)).aestronglyMeasurable)
    (Eventually.of_forall hnorm) u.integrable_complexDensity.norm hlim
  simpa only [integral_indicator (hK _), Strip.integral_complexDensity] using ht

end JainFirst.Pairwise.NativeOrdinarySliceCoverage

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceCoverage.tendsto_ordinary_shifted_bodyMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceCoverage.tendsto_ordinary_shifted_bodyMass

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceCoverage.tendsto_ordinarySliceAccountingBody_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceCoverage.tendsto_ordinarySliceAccountingBody_energy
