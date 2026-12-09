module

public import JainFirst.Pairwise.ContinuationNativeLabelledClass
public import JainFirst.Pairwise.ContinuationChartCaps
public import JainFirst.StripEnergyClassFinalHomotopy
public import JainFirst.StripEnergyClassFinalArea
import all JainFirst.Floer.StripCore
import all JainFirst.StripCapsChart
import all JainFirst.StripCapsSquare
import all JainFirst.StripRelativeClass

/-!
# Actual capped representatives of continuation classes

Finite energy and the continuous native compactification give cuts with small
radial cap area. After discarding finitely many cuts, both complete tails lie
in the prescribed centred charts. The literal cap-window joins are then smooth
labelled squares representing the native integral class. Their areas differ
from the full strip-window areas by a quantity tending to zero.

The cap and window use the same flattened transverse parameter. No decay rate,
Hamiltonian pullback, or transversality of the boundary planes is required.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

variable {E H M V F H' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'}
  {form : SmoothTwoForm I M} {D : ContinuationData form} {L₀ L₁ : Set M}
  [∀ j, ChartedSpace H' (nativeTwoLabels L₀ L₁ j)]
  {input output : C(ChordInterval, M)}

/-- Native finite-energy continuation strips with cylindrical data and constant
ends have actual smooth capped
representatives of their labelled polygon class, with vanishing area error.
The chart assumptions are centred Darboux coordinates that carry each
boundary label to a linear subspace. -/
theorem ContinuationStrip.exists_capped_representatives
    (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hω : form.IsNondegenerate) (DMinus DPlus : StripData form)
    (hdataMinus : ∀ᶠ s in atBot, D.AgreesOnSlice DMinus s)
    (hdataPlus : ∀ᶠ s in atTop, D.AgreesOnSlice DPlus s)
    (hL : ∀ j, IsSmoothEmbedding I' I ∞ (Subtype.val : nativeTwoLabels L₀ L₁ j → M))
    {σMinus σPlus : SymplecticForm V}
    (ψMinus ψPlus : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {xMinus xPlus : M}
    (hxMinus : xMinus ∈ ψMinus.source) (hxPlus : xPlus ∈ ψPlus.source)
    (hcentreMinus : ψMinus xMinus = 0) (hcentrePlus : ψPlus xPlus = 0)
    (hendMinus : ∀ t, output t = xMinus) (hendPlus : ∀ t, input t = xPlus)
    {QMinus₀ QMinus₁ QPlus₀ QPlus₁ : Submodule ℝ V}
    (hMinus₀ : ψMinus.toOpenPartialHomeomorph.IsImage L₀ QMinus₀)
    (hMinus₁ : ψMinus.toOpenPartialHomeomorph.IsImage L₁ QMinus₁)
    (hPlus₀ : ψPlus.toOpenPartialHomeomorph.IsImage L₀ QPlus₀)
    (hPlus₁ : ψPlus.toOpenPartialHomeomorph.IsImage L₁ QPlus₁)
    (hformMinus : ∀ y ∈ ψMinus.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σMinus (mfderiv I 𝓘(ℝ, V) ψMinus y v) (mfderiv I 𝓘(ℝ, V) ψMinus y w))
    (hformPlus : ∀ y ∈ ψPlus.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σPlus (mfderiv I 𝓘(ℝ, V) ψPlus y v) (mfderiv I 𝓘(ℝ, V) ψPlus y w)) :
    ∃ (a b : ℕ → ℝ)
      (W : ℕ → SmoothLabelledSquare I I' (nativeTwoLabels L₀ L₁) xMinus xPlus),
      Tendsto a atTop atBot ∧ Tendsto b atTop atTop ∧ (∀ n, a n < b n) ∧
      (∀ n, (W n).map = stripCapsJoin (stripMap u.map)
        (stripChartCap ψMinus (stripMap u.map) (a n))
        (stripChartCap ψPlus (stripMap u.map) (b n)) (a n) (b n)) ∧
      (∀ n, (W n).toLabelledSquare.polygonClass = nativeClassUnrelabel L₀ L₁ u.polygonClass) ∧
      Tendsto (fun n ↦ (∫ z in unitSquare, planeAreaDensity form.val (W n).map z) -
        ∫ z in Icc (a n) (b n) ×ˢ T, stripSymplecticAreaDensity form (stripMap u.map) z)
          atTop (𝓝 0) := by
  obtain ⟨rm, hrm, hballm⟩ := Metric.mem_nhds_iff.mp
    (ψMinus.open_target.mem_nhds (by simpa only [hcentreMinus] using ψMinus.map_source hxMinus))
  obtain ⟨rp, hrp, hballp⟩ := Metric.mem_nhds_iff.mp
    (ψPlus.open_target.mem_nhds (by simpa only [hcentrePlus] using ψPlus.map_source hxPlus))
  obtain ⟨A, hA⟩ := eventually_atBot.mp
    (u.eventually_chart_small_atOutput ψMinus hxMinus hcentreMinus hendMinus (half_pos hrm))
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (u.eventually_chart_small_atInput ψPlus hxPlus hcentrePlus hendPlus (half_pos hrp))
  have hum : ∀ s ≤ A, ∀ t ∈ T,
      stripMap u.map (s, t) ∈ ψMinus.source ∧ ‖ψMinus (stripMap u.map (s, t))‖ < rm := by
    intro s hs t ht
    exact ⟨(hA s hs t ht).1, (hA s hs t ht).2.trans_lt (half_lt_self hrm)⟩
  have hup : ∀ s, B ≤ s → ∀ t ∈ T,
      stripMap u.map (s, t) ∈ ψPlus.source ∧ ‖ψPlus (stripMap u.map (s, t))‖ < rp := by
    intro s hs t ht
    exact ⟨(hB s hs t ht).1, (hB s hs t ht).2.trans_lt (half_lt_self hrp)⟩
  obtain ⟨a₀, b₀, ha₀, hb₀, _, hcapm, hcapp⟩ :=
    u.exists_vanishing_end_chartCaps hω DMinus DPlus hdataMinus hdataPlus ψMinus ψPlus hxMinus hxPlus
      hcentreMinus hcentrePlus hendMinus hendPlus hformMinus hformPlus
  have hregion : ∀ᶠ n in atTop, a₀ n ≤ min A (-1) ∧ max B 1 ≤ b₀ n :=
    (ha₀.eventually (eventually_le_atBot (min A (-1)))).and
      (hb₀.eventually (eventually_ge_atTop (max B 1)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hregion
  let a : ℕ → ℝ := fun n ↦ a₀ (n + N)
  let b : ℕ → ℝ := fun n ↦ b₀ (n + N)
  have haA (n : ℕ) : a n ≤ A :=
    (hN (n + N) (Nat.le_add_left N n)).1.trans (min_le_left _ _)
  have hbB (n : ℕ) : B ≤ b n :=
    (le_max_left _ _).trans (hN (n + N) (Nat.le_add_left N n)).2
  have hab (n : ℕ) : a n < b n := by
    have hm := (hN (n + N) (Nat.le_add_left N n)).1.trans (min_le_right _ _)
    have hp := (le_max_right _ _).trans (hN (n + N) (Nat.le_add_left N n)).2
    change a₀ (n + N) < b₀ (n + N)
    linarith
  have ha : Tendsto a atTop atBot := ha₀.comp (tendsto_add_atTop_nat N)
  have hb : Tendsto b atTop atTop := hb₀.comp (tendsto_add_atTop_nat N)
  have hu : ContMDiffOn P I ∞ (stripMap u.map) S := u.smooth.mono (fun _ hz ↦ hz.2)
  have hb₀ (s : ℝ) : stripMap u.map (s, 0) ∈ nativeTwoLabels L₀ L₁ 0 := by
    change stripMap u.map (s, 0) ∈ L₀
    simpa only [stripMap, chordParameter, projIcc_left, chordStart] using u.atLower (stripParameter s)
  have hb₁ (s : ℝ) : stripMap u.map (s, 1) ∈ nativeTwoLabels L₀ L₁ 1 := by
    change stripMap u.map (s, 1) ∈ L₁
    simpa only [stripMap, chordParameter, projIcc_right, chordFinish] using u.atUpper (stripParameter s)
  have hmψ (n : ℕ) : ∀ t ∈ T, stripMap u.map (a n, t) ∈ ψMinus.source :=
    fun t ht ↦ (hum _ (haA n) t ht).1
  have hpψ (n : ℕ) : ∀ t ∈ T, stripMap u.map (b n, t) ∈ ψPlus.source :=
    fun t ht ↦ (hup _ (hbB n) t ht).1
  have hmsmall (n : ℕ) : ∀ t ∈ T, ‖stripCapSlice ψMinus (stripMap u.map) (a n) t‖ < rm :=
    fun t ht ↦ (hum _ (haA n) t ht).2
  have hpsmall (n : ℕ) : ∀ t ∈ T, ‖stripCapSlice ψPlus (stripMap u.map) (b n) t‖ < rp :=
    fun t ht ↦ (hup _ (hbB n) t ht).2
  have hm (n : ℕ) := contMDiff_stripChartCap ψMinus hu (hmψ n) hballm (hmsmall n)
  have hp (n : ℕ) := contMDiff_stripChartCap ψPlus hu (hpψ n) hballp (hpsmall n)
  have hm₁ (n : ℕ) := fun r hr t ↦ stripChartCap_of_one_le ψMinus (hmψ n) (r := r) hr t
  have hp₁ (n : ℕ) := fun r hr t ↦ stripChartCap_of_one_le ψPlus (hpψ n) (r := r) hr t
  let W : ℕ → SmoothLabelledSquare I I' (nativeTwoLabels L₀ L₁) xMinus xPlus := fun n ↦
    smoothLabelledSquare_of_stripCaps hL hu (hm n) (hp n) hb₀ hb₁
      (stripChartCap_zero ψMinus hxMinus hcentreMinus _ (a n))
      (stripChartCap_zero ψPlus hxPlus hcentrePlus _ (b n)) (hm₁ n) (hp₁ n)
      (stripChartCap_bottom_mem ψMinus hMinus₀ (hmψ n) (hb₀ (a n)) hballm (hmsmall n))
      (stripChartCap_top_mem ψMinus hMinus₁ (hmψ n) (hb₁ (a n)) hballm (hmsmall n))
      (stripChartCap_bottom_mem ψPlus hPlus₀ (hpψ n) (hb₀ (b n)) hballp (hpsmall n))
      (stripChartCap_top_mem ψPlus hPlus₁ (hpψ n) (hb₁ (b n)) hballp (hpsmall n))
  refine ⟨a, b, W, ha, hb, hab, fun _ ↦ rfl, ?_, ?_⟩
  · intro n
    have hhom := labelledHomotopic_stripCapsJoin_compactStripSquare
      ψMinus ψPlus hrm hrp hxMinus hcentreMinus hxPlus hcentrePlus hballm hballp
      hMinus₀ hMinus₁ hPlus₀ hPlus₁
      (fun s hs t ht ↦ hum s (hs.trans (haA n)) t ht)
      (fun s hs t ht ↦ hup s ((hbB n).trans hs) t ht)
      u.extendedCompactification u.extendedCompactification_coe
      (u.extendedCompactification_bot hendMinus) (u.extendedCompactification_top hendPlus)
      u.extendedCompactification_lower u.extendedCompactification_upper (W n) rfl
    exact hhom.polygonClass_eq.trans (u.compactStripClass_eq_nativeClass hendMinus hendPlus)
  · have hlim := (hcapm.comp (tendsto_add_atTop_nat N)).sub
      (hcapp.comp (tendsto_add_atTop_nat N))
    simp only [sub_self] at hlim
    apply hlim.congr
    intro n
    change _ = (∫ z in unitSquare, planeAreaDensity form.val
      (stripCapsJoin (stripMap u.map) (stripChartCap ψMinus (stripMap u.map) (a n))
        (stripChartCap ψPlus (stripMap u.map) (b n)) (a n) (b n)) z) - _
    rw [integral_planeAreaDensity_stripCapsJoin (hab n) hu (hm n) (hp n) (hm₁ n) (hp₁ n)]
    dsimp [a, b]
    ring

end JainFirst.Floer
