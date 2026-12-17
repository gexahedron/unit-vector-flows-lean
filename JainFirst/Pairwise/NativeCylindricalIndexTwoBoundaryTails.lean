module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryResidual
public import JainFirst.Unconditional.CrossBlock.Interface
public import JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndProfiles
public import Mathlib.Geometry.Manifold.BumpFunction
import JainFirst.Native.GluingConstantStrip
import JainFirst.Pairwise.CobordismFixedBoundaryActualTailJets
import JainFirst.Pairwise.NativeLiftedEdgeCollar
import JainFirst.Floer.V4.PairExistence.StripSphereTransport
import TauCeti.Geometry.Symplectic.Floer.Pregluing

/-!
# The retained original rate in the chosen common cylindrical chart

The selected readout profile already controls every globally smooth
readout at its original rate. A genuine local smooth cutoff reads the
SAME chosen Darboux chart near the original middle chord. No rate or
positive weight is selected again. This discharges the coordinate-tail
input of the direct noncompact fixed-neck source estimate.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti TauCeti.Floer Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 DirectResidual
  JainFirst.Unconditional.CrossBlock

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "endFilter" out => ite (out = true) (atBot : Filter ℝ) atTop

section ChartTail
variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

/-- Read the selected original rate in ANY supplied true chart centered
at the same full chord. The chart is not replaced; the global cutoff
exists only in the proof and agrees on an actual neighbourhood. -/
theorem originalReadoutJets_chartFirstJet
    (u : Strip A input output) (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    (out : Bool) {rate : ℝ}
    (hRead : CobordismFixedBoundaryEndReadoutJets I (stripMap u.map)
      ((if out then output else input).val chordStart) out rate)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞)
    (hx : (if out then output else input).val chordStart ∈ ψ.source)
    (hZeroψ : ψ ((if out then output else input).val chordStart) = 0) :
    ∃ B > (0 : ℝ), ∀ᶠ s in endFilter out, ∀ t ∈ Width,
      stripMap u.map (s,t) ∈ ψ.source ∧
      ‖ψ (stripMap u.map (s,t))‖ +
        ‖fderivWithin ℝ (ψ ∘ stripMap u.map) closedStrip (s,t)‖ ≤
          B * Real.exp (-rate * |s|) := by
  let x := (if out then output else input).val chordStart
  let v := stripMap u.map
  obtain ⟨b,_,hb⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 (ψ.open_source.mem_nhds hx)
  let re (y : M) := b y • ψ y
  have hre : ContMDiff I 𝓘(ℝ,V) ∞ re := by
    apply contMDiff_of_tsupport
    intro y hy
    have hsrc : y ∈ ψ.source := hb (tsupport_smul_subset_left _ _ hy)
    exact b.contMDiffAt.smul (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hsrc))
  have heq : re =ᶠ[𝓝 x] ψ := b.eventuallyEq_one.mono fun y hy ↦ by
    change b y • ψ y = ψ y
    rw [show b y = (1 : ℝ) from hy,one_smul]
  have hreZero : re x = 0 := heq.eq_of_nhds.trans hZeroψ
  obtain ⟨B,hB,hFirst⟩ := hRead.firstJet re hre u.smooth
  have hN : {y | re y = ψ y} ∩ ψ.source ∈ 𝓝 x :=
    heq.and (ψ.open_source.mem_nhds hx)
  obtain ⟨U,hSub,hU,hxU⟩ := _root_.mem_nhds_iff.1 hN
  have hLim := cobordismFixedBoundary_tendsto_actualEnd u hZero out
  have hNear : ∀ᶠ s in endFilter out, ∀ t ∈ Width, v (s,t) ∈ U :=
    eventually_prod_principal_iff.mp (hLim.eventually (hU.mem_nhds hxU))
  refine ⟨B,hB,?_⟩
  filter_upwards [hFirst,hNear] with s hFirst hs t ht
  have hz : (s,t) ∈ closedStrip := ht
  have hloc : re ∘ v =ᶠ[𝓝[closedStrip] (s,t)] ψ ∘ v :=
    ((u.smooth.continuousOn (s,t) hz).tendsto.eventually
      (hU.mem_nhds (hs t ht))).mono (fun y hy ↦ (hSub hy).1)
  have hd := hloc.fderivWithin_eq_of_mem (𝕜 := ℝ) hz
  refine ⟨(hSub (hs t ht)).2,?_⟩
  have h := (hFirst t ht).2
  rw [hreZero,sub_zero,(hSub (hs t ht)).1,hd] at h
  exact h
end ChartTail

section SelectedRate
variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ,ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => GraphTrace.nativeLiftedCollarForm.prod (sphereProductForm D)
local instance originalRateExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)

include selection in
private theorem selectedOriginalEndReadoutJets
    {input output : HamiltonianChord A L₀ L₁} (v : Strip A input output) (b : Bool) :
    CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap v.map)
      (if b then output.val stripTransportMidpoint else input.val stripTransportMidpoint) b r := by
  let F := family D j₀ j₁ hRange₀ hRange₁ selection v
  cases b
  · simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, v.atInput, F.profile_rate]
      using F.profile.readout true
  · simpa only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, v.atOutput, F.profile_rate]
      using F.profile.readout false

/-- The selected original weight lies below the original rate. Its
selected same-rate readouts imply the direct δ-weighted source is small
on the fixed neck of every actual matching pair, in the chosen original
common chart. No tail estimate, rate replacement or model equation is
an extra hypothesis. This is not yet a completed weighted right inverse. -/
theorem selected_originalRate_weighted_source_small
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) (hηr : η ≤ r)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    {input middle output : HamiltonianChord A L₀ L₁}
    (u : Strip A middle output) (v : Strip A input middle)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ψ : PartialDiffeomorph (Iₘ D) 𝓘(ℝ,V) (Xₘ D) V ∞)
    (hx : middle.val chordStart ∈ ψ.source) (hZeroψ : ψ (middle.val chordStart) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    let q := fun R ↦ preglue (fun _ ↦ 0) (ψ ∘ stripMap u.map) (ψ ∘ stripMap v.map) R
    ∀ᶠ R in atTop, ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      Real.exp (δ*R) * ‖coordinateSource A ψ (q R) z‖ < ε := by
  have hMiddle : middle.val stripTransportMidpoint = middle.val chordStart :=
    Native.Gluing.chord_constant_of_zeroHamiltonian A hZero middle stripTransportMidpoint
  have hURead : CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap u.map)
      (middle.val chordStart) false r := by
    simpa only [Bool.false_eq_true,↓reduceIte,hMiddle] using
      selectedOriginalEndReadoutJets D j₀ j₁ hRange₀ hRange₁ selection u false
  have hVRead : CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap v.map)
      (middle.val chordStart) true r := by
    simpa only [↓reduceIte,hMiddle] using
      selectedOriginalEndReadoutJets D j₀ j₁ hRange₀ hRange₁ selection v true
  obtain ⟨B,hB,hUTail⟩ := originalReadoutJets_chartFirstJet u hZero false hURead ψ hx hZeroψ
  obtain ⟨C,hC,hVTail⟩ := originalReadoutJets_chartFirstJet v hZero true hVRead ψ hx hZeroψ
  have hU : ∀ᶠ s in atTop, ∀ t ∈ Width,
      stripMap u.map (s,t) ∈ ψ.source ∧
      ‖ψ (stripMap u.map (s,t))‖ + ‖fderivWithin ℝ (ψ ∘ stripMap u.map) closedStrip (s,t)‖ ≤
        (B+C) * Real.exp (-(r*s)) := by
    filter_upwards [hUTail,eventually_ge_atTop (0 : ℝ)] with s hs hS t ht
    refine ⟨(hs t ht).1,?_⟩
    have hb := (hs t ht).2
    rw [abs_of_nonneg hS,neg_mul] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by linarith : B ≤ B+C) (Real.exp_nonneg _))
  have hV : ∀ᶠ s in atBot, ∀ t ∈ Width,
      stripMap v.map (s,t) ∈ ψ.source ∧
      ‖ψ (stripMap v.map (s,t))‖ + ‖fderivWithin ℝ (ψ ∘ stripMap v.map) closedStrip (s,t)‖ ≤
        (B+C) * Real.exp (r*s) := by
    filter_upwards [hVTail,eventually_le_atBot (0 : ℝ)] with s hs hS t ht
    refine ⟨(hs t ht).1,?_⟩
    have hb := (hs t ht).2
    rw [abs_of_nonpos hS,neg_mul_neg] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by linarith : C ≤ B+C) (Real.exp_nonneg _))
  have hδr : δ < r := hReg.2.1.trans_le hηr
  exact eventually_weighted_source_small_of_original_tails A ψ u v
    (hReg.1.trans hδr) (add_pos hB hC) hδr (hZeroψ ▸ ψ.map_source hx) hU hV hε
end SelectedRate

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary
