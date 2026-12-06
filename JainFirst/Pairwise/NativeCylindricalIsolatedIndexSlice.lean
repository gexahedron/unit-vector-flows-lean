module

public import JainFirst.Pairwise.MixedStageCobordismRelativeActualPhase
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionDerivative
public import JainFirst.Native.StripForwardPhaseSlice
public import JainFirst.Floer.V4.PairExistence.SpatialStripMapTopology
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.NativeInterface.V2.Strips

/-!
# Isolated native orbits from the same cylindrical completed zeros

The original fixed-boundary physical section is held fixed.  If its zeros
on one genuine open neighbourhood of the centre are actual native strips
with the literal original compactified maps, their original quotient
contains a continuous injective forward phase slice.  An isolated orbit
then forces the same surjective Fredholm derivative to have full index one.

Only a forward realization of all local zeros is needed.  No inverse chart,
quotient atlas, compactness or choice of another weight is introduced.
The physical recovery premise is explicit in this intermediate analytic
lemma; its cylindrical geometric application is supplied separately.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCylindricalIsolated

open Floer NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {E W H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M}
  {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}
  (u : Strip A input output)
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)

local instance isolatedSliceExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance isolatedSliceFibreComplete : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

local notation "State" => StripW1p δ planes 4
local notation "Maps" => C(ChordInterval × ChordInterval, M)
local notation "Native" => {v : Strip A input output // Floer.Strip.Nonstationary v}
local notation "Point" => ℝ × ℝ
local notation "ν" => (MeasureTheory.volume.restrict openStrip : MeasureTheory.Measure Point)

/-- Every local completed zero is realized in the same original native
translation quotient after imposing its actual physical linear phase.
The neighbourhood may be smaller than the full tube, but contains zero
and no physical-representability condition is imposed on its zero set. -/
theorem exists_nativeForwardSlice_of_localRecovery
    (hδ : 0 ≤ δ) (hn : u.Nonstationary)
    (hzero : C.sectionMap 0 = 0)
    (orbit : State) (hNe : orbit ≠ 0)
    (hRaw : (orbit.val : Point → E × E × E) =ᵐ[ν]
      stripJet δ (fun z ↦ (F.frame (stripParameter z.1, chordParameter z.2)).symm
        (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z (1, 0))))
    (N : Set State) (hN : IsOpen N) (hN₀ : (0 : State) ∈ N)
    (hNregion : N ⊆ C.S.region)
    (hRecovery : ∀ b ∈ N, C.sectionMap b = 0 →
      ∃ v : Strip A input output, v.map = C.S.map b) :
    ∃ (Q : MixedStageCobordismRelativeActualPhase u C orbit) (N' : Set State),
      IsOpen N' ∧ (0 : State) ∈ N' ∧ N' ⊆ N ∧ N' ⊆ Q.window ∧
      ∃ q : {b : Q.slice.ker // b.val ∈ N' ∧ C.sectionMap b.val = 0} →
          Floer.StripModuli input output,
        Continuous q ∧ Injective q ∧
        ∀ hN'₀ : (0 : State) ∈ N',
          q ⟨⟨0, map_zero Q.slice⟩, hN'₀, hzero⟩ =
            stripPoint A input output ⟨u, hn⟩ := by
  obtain ⟨Q⟩ := exists_mixedStageCobordismRelativeActualPhase u C hδ orbit hNe hRaw
  have hnWitness := hn
  obtain ⟨s, s', t, ht⟩ := hnWitness
  let Ω : Set Maps := {m | m (stripParameter s, t) ≠ m (stripParameter s', t)}
  have hΩ : IsOpen Ω := isOpen_ne_fun (continuous_eval_const _) (continuous_eval_const _)
  let N₀ := (N ∩ Q.window) ∩ C.S.map ⁻¹' Ω
  have hBaseMap : ContinuousOn C.S.map (N ∩ Q.window) :=
    C.S.continuousOn_map.mono (fun _ hb ↦ hNregion hb.1)
  have hN₀open : IsOpen N₀ :=
    hBaseMap.isOpen_inter_preimage (hN.inter Q.window_open) hΩ
  have hN₀zero : (0 : State) ∈ N₀ := by
    refine ⟨⟨hN₀, Q.window_zero⟩, ?_⟩
    change C.S.map 0 ∈ Ω
    rw [C.centre]
    exact ht
  let Z := {b : State // b ∈ N₀ ∧ C.sectionMap b = 0}
  let recover (b : Z) : Strip A input output :=
    (hRecovery b.val b.property.1.1.1 b.property.2).choose
  have hRecoverMap (b : Z) : (recover b).map = C.S.map b.val :=
    (hRecovery b.val b.property.1.1.1 b.property.2).choose_spec
  let r (b : Z) : Native := by
    refine ⟨recover b, s, s', t, ?_⟩
    rw [hRecoverMap]
    exact b.property.1.2
  have hr : Continuous r := by
    apply Continuous.subtype_mk
    apply continuous_induced_rng.2
    change Continuous (fun b : Z ↦ (recover b).map)
    have hMap : Continuous (fun b : Z ↦ C.S.map b.val) :=
      C.S.continuousOn_map.comp_continuous continuous_subtype_val
        (fun b ↦ hNregion b.property.1.1.1)
    exact hMap.congr (fun b ↦ (hRecoverMap b).symm)
  have hrInj : Injective r := by
    intro b c h
    apply Subtype.ext
    apply C.S.injOn_map hδ (hNregion b.property.1.1.1) (hNregion c.property.1.1.1)
    exact (hRecoverMap b).symm.trans
      ((congrArg (fun v : Native ↦ v.val.map) h).trans (hRecoverMap c))
  have hrMap (b : Z) : (r b).val.map = C.S.map b.val := hRecoverMap b
  have hr₀ : ∃ b : Z, b.val = 0 ∧ r b = (⟨u, hn⟩ : Native) := by
    let b : Z := ⟨0, hN₀zero, hzero⟩
    refine ⟨b, rfl, Subtype.ext ?_⟩
    have hMap : (recover b).map = u.map := (hRecoverMap b).trans C.centre
    have hInjective : Injective (fun v : Strip A input output ↦ v.map) := by
      intro v w h
      cases v
      cases w
      cases h
      rfl
    exact hInjective hMap
  have hD₀ : 0 < deriv (fun a ↦ Q.phase a u.map) 0 := by
    rw [Q.phase_slope.deriv]
    exact zero_lt_one
  have hMapN : ContinuousOn C.S.map N₀ :=
    C.S.continuousOn_map.mono (fun _ hb ↦ hNregion hb.1.1)
  obtain ⟨N', hN', hN'₀, hSub, r', _, _, _, hr'₀, hq, hqInj⟩ :=
    exists_stripPhase_forwardSlice A input output ⟨u, hn⟩ C.S.map C.sectionMap
      N₀ hN₀open hN₀zero hMapN r hr hrInj hrMap hr₀ Q.slice Q.phase
      Q.phase_continuous Q.phase_deriv_continuous Q.phase_zero hD₀ Q.phase_shift
      Set.univ isOpen_univ (mem_univ _) (fun b hb _ ↦ Q.reads_slice b hb.1.2)
  let q (b : {b : Q.slice.ker // b.val ∈ N' ∧ C.sectionMap b.val = 0}) :=
    stripPoint A input output (r' ⟨b.val.val, b.property⟩)
  refine ⟨Q, N', hN', hN'₀, fun _ hb ↦ (hSub hb).1.1,
    fun _ hb ↦ (hSub hb).1.2, q, hq, hqInj, ?_⟩
  intro hzero'
  obtain ⟨b, hb, hrb⟩ := hr'₀
  have he : (⟨0, hzero', hzero⟩ :
      {b : State // b ∈ N' ∧ C.sectionMap b = 0}) = b := Subtype.ext hb.symm
  change stripPoint A input output (r' ⟨0, hzero', hzero⟩) = _
  rw [he, hrb]

/-- Native isolation determines the full index of this same original
weighted physical section once all its local zeros have been recovered. -/
theorem index_one_of_isolated_of_localRecovery
    (hδ : 0 ≤ δ) (hn : u.Nonstationary)
    (hzero : C.sectionMap 0 = 0)
    (hDerivative : HasFDerivAt C.sectionMap C.linearization 0)
    (hFredholm : C.linearization.IsFredholm) (hSurjective : Surjective C.linearization)
    (orbit : State) (hNe : orbit ≠ 0)
    (hRaw : (orbit.val : Point → E × E × E) =ᵐ[ν]
      stripJet δ (fun z ↦ (F.frame (stripParameter z.1, chordParameter z.2)).symm
        (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z (1, 0))))
    (hKernel : C.linearization orbit = 0)
    (N : Set State) (hN : IsOpen N) (hN₀ : (0 : State) ∈ N)
    (hNregion : N ⊆ C.S.region)
    (hRecovery : ∀ b ∈ N, C.sectionMap b = 0 →
      ∃ v : Strip A input output, v.map = C.S.map b)
    (hIsolated : IsOpen ({stripPoint A input output ⟨u, hn⟩} :
      Set (Floer.StripModuli input output))) :
    C.linearization.index = 1 := by
  let : CompleteSpace State := Submodule.topologicalClosure.completeSpace _
  obtain ⟨Q, N', hN', hN'₀, _, hN'Q, q, hq, hqInj, hq₀⟩ :=
    exists_nativeForwardSlice_of_localRecovery u C hδ hn hzero orbit hNe hRaw
      N hN hN₀ hNregion hRecovery
  have hSec : ContDiffOn ℝ 1 C.sectionMap N' :=
    (C.section_smooth.mono (hN'Q.trans Q.window_region)).of_le (by simp)
  have hIso : IsOpen ({q ⟨⟨0, map_zero Q.slice⟩, hN'₀, hzero⟩} :
      Set (Floer.StripModuli input output)) := by
    rw [hq₀ hN'₀]
    exact hIsolated
  exact JainFirst.Native.StripAnalysis.stripIndex_eq_one_of_forward_slice
    hN' hN'₀ hSec hzero Q.slice C.linearization hDerivative orbit Q.slice_normalized
    hKernel hFredholm hSurjective q hq hqInj hIso

end JainFirst.Pairwise.NativeCylindricalIsolated
