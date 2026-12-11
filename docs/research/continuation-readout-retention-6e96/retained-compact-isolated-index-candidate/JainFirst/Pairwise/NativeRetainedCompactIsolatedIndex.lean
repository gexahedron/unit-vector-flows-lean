module

public import JainFirst.Pairwise.NativeRetainedCompactAuxiliaryPhase
public import JainFirst.Pairwise.NativeRetainedCompactCompletedZeroRecovery
public import JainFirst.Floer.V4.PairExistence.SpatialStripRepresentationTopology
public import JainFirst.Floer.StripShiftSeparation
public import JainFirst.Native.StripShiftQuotientTopology
public import JainFirst.Native.StripAnalysis.SliceIndex
public import JainFirst.PolygonFredholmSlice
public import Mathlib.Analysis.Calculus.Deriv.Inverse
import all JainFirst.Floer.StripTopologyCore

/-!
# Index one for the same retained autonomous packet

Every regional completed zero is represented by its literal native map in
the original tube. Isolation in the original translation quotient makes
a nearby zero a translate of the original strip. The auxiliary physical
phase constructed from that same tube has derivative one on this orbit;
large-shift separation and this derivative force a phase-zero nearby
translate to have shift zero.

The resulting isolated completed slice has index zero. Its normalized
actual translation kernel vector then gives index one, and hence kernel
rank one, for the supplied P.linearization.

The source Fredholm and onto properties are retained predecessor inputs
for this exact P. No index, kernel rank, slice isolation, native recovery,
or inverse conclusion is an input. The auxiliary phase used here does
not change or identify the fixed phase of the eventual paper splice.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 NativeRelativeContinuation
  NativeSelectedContinuationSection JainFirst.Native.StripAnalysis
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
  JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationPhysicalPhase
  JainFirst.Unconditional.ContinuationPhaseNormalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)

private local instance retainedIsolatedIndexFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

private local instance retainedIsolatedIndexStateNormedSpace
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (weight : ℝ) (planes : Bool → ℝ → Submodule ℝ E) :
    NormedSpace ℝ (StripW1p weight planes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight planes 4)

/-- Only the derivative on the original orbit is needed: the zero value
is isolated along that orbit. No phase derivative on other strips is
assumed. -/
private theorem exists_phase_zero_shift_neighborhood
    (F : ℝ → ℝ) (hF : HasDerivAt F 1 0) :
    ∃ ε > (0 : ℝ), ∀ a : ℝ, |a| < ε → F a = 0 → a = 0 := by
  have hNE : ∀ᶠ a in 𝓝[≠] (0 : ℝ), F a ≠ 0 :=
    hF.eventually_ne (by norm_num)
  have hLocal : ∀ᶠ a in 𝓝 (0 : ℝ), F a = 0 → a = 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp hNE] with a ha hZero
    by_contra hne
    exact ha (by simpa only [mem_compl_iff, mem_singleton_iff] using hne) hZero
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hLocal
  refine ⟨ε, hε, fun a ha ↦ hBall ?_⟩
  simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using ha

section OriginalPacket

variable {Edge : Type} [Fintype Edge]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {A B H : StripData (sphereProductForm (Dart Edge))}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : HilbertParameters} {p₀ : ℝ × HilbertParameters}
  {L₀ L₁ : Set (Dart Edge → UnitSphere)}
  {input output : HamiltonianChord H L₀ L₁}
  {v : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val}
  {δ : ℝ}

local notation "Fibre" => Dart Edge → R²
local notation "Target" => Dart Edge → UnitSphere
local notation "hσ" => (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate

/-- Original quotient isolation and onto Fredholmness of the same retained
P imply index one and kernel rank one. The actual nonzero-Hamiltonian
translation kernel, native zero recovery and auxiliary slice isolation
are derived; none is supplied as a desired conclusion premise. -/
theorem RetainedCompactSectionConstruction.index_one_of_isolated_autonomous
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ v δ)
    (g : FixedSphereProductReadoutGeometry P.reference)
    (hData : selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2 =
      ContinuationData.ofStripData H)
    (hLag₀ : hσ.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : hσ.IsLagrangianEmbedding I₁ j₁)
    (hLower : range j₀ ⊆ L₀) (hUpper : range j₁ ⊆ L₁)
    (hδ : 0 < δ) (u : Strip H input output) (hPhysical : v.map = u.map)
    (hu : u.Nonstationary) (hEnd : ContinuationStripFullEndJets v δ)
    (hFred : P.linearization.IsFredholm) (hOnto : Surjective P.linearization)
    (hIso : IsOpen ({stripPoint H input output ⟨u, hu⟩} :
      Set (StripModuli input output))) :
    P.linearization.index = 1 ∧ Module.finrank ℝ P.linearization.ker = 1 := by
  let W := StripW1p δ P.reference.planes 4
  let sec : W → StripLp (E := Fibre) 4 := fun b ↦ P.sectionMap (b, p₀)
  have hCentre : P.reference.tube.map 0 = u.map :=
    P.reference.map_zero.trans hPhysical
  obtain ⟨_, hSmooth, hZero, hDerivative, _, _, _, _, _, _⟩ := P.nativeSection
  change sec 0 = 0 at hZero
  change HasFDerivAt sec P.linearization 0 at hDerivative
  have hSec : ContDiffOn ℝ ∞ sec P.reference.tube.region :=
    hSmooth.comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun b hb ↦ ⟨hb, mem_univ p₀⟩)
  have hRep : ∀ b ∈ P.reference.tube.region, sec b = 0 →
      ∃ w : Strip H input output, w.map = P.reference.tube.map b := by
    intro b hb hz
    exact P.exists_native_of_completedZero_at_autonomous g hData hLag₀ hLag₁
      hLower hUpper hδ u hPhysical b hb hz
  obtain ⟨U, hU, hU₀, hUsub, r, hr, _, hrMap, z₀, hz₀, hru⟩ :=
    P.reference.tube.exists_continuous_injective_nonstationary_representation
      hδ.le u hu hCentre sec hZero hRep
  obtain ⟨orbit, D, _, _, hNorm, hKernel, hPullback, hPhaseDerivative⟩ :=
    P.exists_actualKernel_auxiliaryPhysicalPhase g hData u hPhysical hu hEnd hδ.le
  let slice : W →L[ℝ] ℝ :=
    D.functional hδ.le 0 (LinearIsometryEquiv.refl ℝ Fibre)
  change slice orbit = 1 at hNorm
  obtain ⟨ε, hε, hSmall⟩ := exists_phase_zero_shift_neighborhood
    (fun a : ℝ ↦ D.phase (physicalTranslate (-a) (physicalReadback u.map)))
      hPhaseDerivative
  obtain ⟨d, hd, hSeparate⟩ := u.exists_translation_small_of_closeness hu hε
  let Z := {b : W // b ∈ U ∧ sec b = 0}
  let q : Z → StripModuli input output := fun b ↦ stripPoint H input output (r b)
  have hq : Continuous q :=
    (isQuotientMap_stripPoint H input output).continuous.comp hr
  have hq₀ : q z₀ = stripPoint H input output ⟨u, hu⟩ := by
    have he : r z₀ = (⟨u, hu⟩ : {w : Strip H input output // w.Nonstationary}) :=
      Subtype.ext hru
    change stripPoint H input output (r z₀) = _
    rw [he]
  have hSopen : IsOpen (q ⁻¹' {q z₀}) := by
    have hi : IsOpen ({q z₀} : Set (StripModuli input output)) := by
      rw [hq₀]
      exact hIso
    exact hi.preimage hq
  obtain ⟨Ω, hΩ, hΩeq⟩ := isOpen_induced_iff.mp hSopen
  have hzΩ : z₀.val ∈ Ω := by
    have : z₀ ∈ Subtype.val ⁻¹' Ω := by
      rw [hΩeq]
      exact mem_singleton _
    exact this
  have hΩ₀ : (0 : W) ∈ Ω := by simpa only [hz₀] using hzΩ
  have hRegion : P.reference.tube.region ∈ 𝓝 (0 : W) :=
    mem_of_superset (hU.mem_nhds hU₀) hUsub
  have hMapCont : ContinuousAt (fun b : W ↦ P.reference.tube.map b) 0 :=
    P.reference.tube.continuousOn_map.continuousAt hRegion
  have hClose : ∀ᶠ b in 𝓝 (0 : W), P.reference.tube.map b ∈ ball u.map d := by
    have hBall : ball u.map d ∈ 𝓝 (P.reference.tube.map 0) := by
      rw [hCentre]
      exact isOpen_ball.mem_nhds (mem_ball_self hd)
    exact hMapCont.tendsto.eventually hBall
  have hIsolated : ∀ᶠ b in 𝓝 (0 : W), sec b = 0 → slice b = 0 → b = 0 := by
    filter_upwards [hU.mem_nhds hU₀, hΩ.mem_nhds hΩ₀, hClose]
      with b hbU hbΩ hbClose hbZero hbSlice
    let zb : Z := ⟨b, hbU, hbZero⟩
    have hbq : q zb = q z₀ := by
      have : zb ∈ Subtype.val ⁻¹' Ω := hbΩ
      rwa [hΩeq] at this
    have hPoint : stripPoint H input output (r zb) =
        stripPoint H input output ⟨u, hu⟩ := hbq.trans hq₀
    have hRel : (Floer.stripTranslation input output).r (r zb) ⟨u, hu⟩ :=
      Quotient.exact hPoint
    obtain ⟨a, ha⟩ := hRel
    have hrClose : dist (r zb).val.map u.map < d := by
      rw [hrMap]
      exact hbClose
    have huClose : dist u.map u.map < d := by simpa only [dist_self] using hd
    have haSmall : |a| < ε := hSeparate (r zb).val.map u.map hrClose huClose a ha
    have hReadback : shiftedPhysicalMap 0 (P.reference.tube.map b) =
        physicalTranslate (-a) (physicalReadback u.map) := by
      apply ContinuousMap.ext
      intro z
      change P.reference.tube.map b
        (stripParameter ((z - ((0 : ℝ), 0)).1), chordParameter ((z - ((0 : ℝ), 0)).2)) =
        u.map (stripParameter ((z - (-a, 0)).1), chordParameter ((z - (-a, 0)).2))
      have he := (congrArg
        (fun m : C(Square, Target) ↦ m (stripParameter z.1, chordParameter z.2))
        (hrMap zb)).symm.trans (ha z.1 (chordParameter z.2))
      simpa only [sub_zero, Prod.fst_sub, Prod.snd_sub, sub_neg_eq_add] using he
    have hPhaseZero : D.phase (physicalTranslate (-a) (physicalReadback u.map)) = 0 := by
      rw [← hReadback]
      exact (hPullback b (hUsub hbU)).trans hbSlice
    have haZero : a = 0 := hSmall a haSmall hPhaseZero
    have hMapEqual : P.reference.tube.map b = u.map := by
      apply Floer.compactStripMap_ext
      intro s t
      have he := (congrArg (fun m : C(Square, Target) ↦ m (stripParameter s, t))
        (hrMap zb)).symm.trans (ha s t)
      simpa only [haZero, add_zero] using he
    exact P.reference.tube.injOn_map hδ.le (hUsub hbU)
      P.reference.tube.zero_mem_region (hMapEqual.trans hCentre.symm)
  obtain ⟨hReal, hSurj⟩ :=
    stripIndexRealization_of_normalized_kernel P.linearization slice orbit hNorm hKernel hFred
  obtain ⟨-, -, -, -, hSliceFred, hIndex, -⟩ := hReal
  have : CompleteSpace slice.ker := slice.isClosed_ker.completeSpace_coe
  have hStrict : HasStrictFDerivAt sec P.linearization 0 := by
    have hs := ((hSec.mono hUsub).contDiffAt (hU.mem_nhds hU₀)).hasStrictFDerivAt_fderiv
      (by simp)
    rwa [hDerivative.fderiv] at hs
  have hSliceStrict : HasStrictFDerivAt (fun b : slice.ker ↦ sec b.val)
      (P.linearization.comp slice.ker.subtypeL) 0 :=
    hStrict.comp 0 slice.ker.subtypeL.hasStrictFDerivAt
  have hLocal : ∀ᶠ b : slice.ker in 𝓝 0, sec b.val = sec (0 : W) → b = 0 := by
    filter_upwards [(continuous_subtype_val.tendsto (0 : slice.ker)).eventually hIsolated]
      with b hb heq
    exact Subtype.ext (hb (heq.trans hZero) b.property)
  have hZeroIndex := JainFirst.PolygonFredholm.index_eq_zero_of_isolated_level hSliceStrict
    hSliceFred (hSurj hOnto) ⟨{b : slice.ker | sec b.val = sec (0 : W) → b = 0},
      hLocal, fun b hb heq ↦ hb heq⟩
  have hOne : P.linearization.index = 1 := by omega
  refine ⟨hOne, ?_⟩
  exact (ContinuousLinearMap.finrank_ker_eq_iff_index_eq P.linearization hOnto).2
    (by simpa using hOne)

end OriginalPacket
end JainFirst.Pairwise.NativeRelativeContinuationSection
