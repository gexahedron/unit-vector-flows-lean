module

public import JainFirst.Native.NativeDiscFacePreglueDomainEstimates
public import JainFirst.Native.NativeDiscFacePreglueFibre
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
import all JainFirst.Floer.Disc
import all Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-!
# Uniform convergence away from the original insertion node

The explicit coordinate estimate is uniform on every closed-strip region
whose side coordinate has a fixed positive lower bound. Compactness of the
original closed disc then transports this convergence through the same
marked disc. Compactness of the target and the transverse time interval
transports it through the same original Hamiltonian flow, giving the full
original stationary chord strip as the exterior limit.

The native-square fibre preglue inherits that limit by its exact physical
readback, for any positive scale net tending to zero. The excluded node is
essential: the rescaled core retains the original nonconstant disc. These
are exterior map convergence statements; they assert no Floer equation,
residual estimate, derivative convergence or nonlinear correction.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeDiscFacePreglue

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The exact cutoff coordinate has a uniform `2 * ε / r` exterior bound. -/
theorem discCoordinate_norm_sub_one_le (upper : Bool) (node : ℝ)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {p : ℝ × ℝ}
    (hp : p ∈ closedStrip) (haway : r ≤ ‖sideCoordinate upper node p‖) :
    ‖discCoordinate upper node ε p - 1‖ ≤ 2 * ε / r := by
  have hne : sideCoordinate upper node p ≠ 0 :=
    norm_pos_iff.mp (hr.trans_le haway)
  calc
    ‖discCoordinate upper node ε p - 1‖
        ≤ 2 * ε / ‖sideCoordinate upper node p‖ :=
      cutoffCayley_norm_sub_one_le insertionCutoff insertionCutoff_nonneg
        insertionCutoff_pos_zero hε (sideCoordinate_mem_halfPlane upper node hp)
        hne (insertionCutoff_le_one _)
    _ ≤ 2 * ε / r :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hε.le) hr haway

/-- Positive scales give uniform convergence to the marked coordinate on
every exterior region, with no compactness assumption on that region. -/
theorem discCoordinate_tendstoUniformlyOn (upper : Bool) (node : ℝ)
    {region : Set (ℝ × ℝ)} {r : ℝ} (hr : 0 < r)
    (hregion : region ⊆ closedStrip)
    (haway : ∀ p ∈ region, r ≤ ‖sideCoordinate upper node p‖) :
    TendstoUniformlyOn (fun ε p ↦ discCoordinate upper node ε p)
      (fun _ ↦ (1 : ℂ)) (𝓝[>] (0 : ℝ)) region := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < δ * r / 2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [hpos, hsmall] with ε hε hsmall
  intro p hp
  rw [dist_comm, dist_eq_norm]
  apply (discCoordinate_norm_sub_one_le upper node hε hr (hregion hp) (haway p hp)).trans_lt
  apply (div_lt_iff₀ hr).2
  linarith

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁} {upper : Bool}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- The same original marked disc converges uniformly to its original
attaching point on every region separated from the insertion node. -/
theorem markedDiscMap_tendstoUniformlyOn (d : AttachedDisc x upper) (node : ℝ)
    {region : Set (ℝ × ℝ)} {r : ℝ} (hr : 0 < r)
    (hregion : region ⊆ closedStrip)
    (haway : ∀ p ∈ region, r ≤ ‖sideCoordinate upper node p‖) :
    TendstoUniformlyOn (fun ε ↦ markedDiscMap d node ε)
      (fun _ ↦ x.val (sideEndpoint upper)) (𝓝[>] (0 : ℝ)) region := by
  have hm : ‖(d.mark : ℂ)‖ = 1 := by
    simpa only [discBoundary, mem_sphere_zero_iff_norm] using d.mark.property
  have hmclosed : (d.mark : ℂ) ∈ closedDisc := mem_closedBall_zero_iff.mpr hm.le
  have huc : UniformContinuousOn d.disc closedDisc :=
    (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
      d.disc.smooth.continuousOn
  have hc := Metric.tendstoUniformlyOn_iff.mp
    (discCoordinate_tendstoUniformlyOn upper node hr hregion haway)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  obtain ⟨η, hη, hcontrol⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [hpos, hc η hη] with ε hε hcε
  intro p hp
  have hmem : (d.mark : ℂ) * discCoordinate upper node ε p ∈ closedDisc := by
    rw [closedDisc, mem_closedBall_zero_iff, norm_mul, hm, one_mul]
    exact discCoordinate_norm_le_one upper node hε (hregion hp)
  have he : (d.mark : ℂ) - (d.mark : ℂ) * discCoordinate upper node ε p =
      (d.mark : ℂ) * (1 - discCoordinate upper node ε p) := by ring
  have hd : dist (d.mark : ℂ) ((d.mark : ℂ) * discCoordinate upper node ε p) < η := by
    calc
      dist (d.mark : ℂ) ((d.mark : ℂ) * discCoordinate upper node ε p)
          = dist (1 : ℂ) (discCoordinate upper node ε p) := by
            rw [dist_eq_norm, he, norm_mul, hm, one_mul, dist_eq_norm]
      _ < η := hcε p hp
  simpa only [markedDiscMap, d.at_node] using
    hcontrol (d.mark : ℂ) hmclosed
      ((d.mark : ℂ) * discCoordinate upper node ε p) hmem hd

/-- The same original Hamiltonian flow transports exterior convergence to
the entire original chord, uniformly in the transverse strip coordinate. -/
theorem physicalMap_tendstoUniformlyOn (hω : form.IsNondegenerate)
    (d : AttachedDisc x upper) (node : ℝ)
    {region : Set (ℝ × ℝ)} {r : ℝ} (hr : 0 < r)
    (hregion : region ⊆ closedStrip)
    (haway : ∀ p ∈ region, r ≤ ‖sideCoordinate upper node p‖) :
    TendstoUniformlyOn (fun ε ↦ physicalMap d node ε)
      (fun p ↦ x.val (chordParameter p.2)) (𝓝[>] (0 : ℝ)) region := by
  let F : ℝ × M → M := fun q ↦ chordFlow A (sideTime upper) q.1 q.2
  have hF : Continuous F :=
    (chordFlow_contMDiff A hω).continuous.comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have huc : UniformContinuousOn F ((Icc (0 : ℝ) 1) ×ˢ (univ : Set M)) :=
    (isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous hF.continuousOn
  have hc := Metric.tendstoUniformlyOn_iff.mp
    (markedDiscMap_tendstoUniformlyOn d node hr hregion haway)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  obtain ⟨η, hη, hcontrol⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ
  filter_upwards [hc η hη] with ε hcε
  intro p hp
  have hd : dist (p.2, x.val (sideEndpoint upper))
      (p.2, markedDiscMap d node ε p) < η := by
    simpa only [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)] using hcε p hp
  have he : chordFlow A (sideTime upper) p.2 (x.val (sideEndpoint upper)) =
      x.val (chordParameter p.2) := by
    simpa only [projIcc_of_mem zero_le_one (hregion hp)] using
      chordFlow_from_side A hω x upper (⟨p.2, hregion hp⟩ : ChordInterval)
  simpa only [F, he, physicalMap] using
    hcontrol (p.2, x.val (sideEndpoint upper)) ⟨hregion hp, mem_univ _⟩
      (p.2, markedDiscMap d node ε p) ⟨hregion hp, mem_univ _⟩ hd

/-- The SAME native-square map of the original evaluation-fibre element
converges uniformly to the original stationary strip on exterior regions,
for every positive scale net tending to zero. -/
theorem fibrePreglue_tendstoUniformlyOn {ι : Type*}
    (hω : form.IsNondegenerate) {J : SmoothAlmostComplexStructure I M}
    {μ : DiscClass (sideBrane L₀ L₁ upper) → ℤ}
    (a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper)) (node : ℝ)
    (l : Filter ι) (scale : ι → ℝ) (hscale : ∀ i, 0 < scale i)
    (hscale₀ : Tendsto scale l (𝓝 (0 : ℝ)))
    {region : Set (ℝ × ℝ)} {r : ℝ} (hr : 0 < r)
    (hregion : region ⊆ closedStrip)
    (haway : ∀ p ∈ region, r ≤ ‖sideCoordinate upper node p‖) :
    TendstoUniformlyOn (fun i ↦ stripMap (fibrePreglue hω a node (hscale i)))
      (fun p ↦ x.val (chordParameter p.2)) l region := by
  have hs : Tendsto scale l (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hscale₀, Eventually.of_forall hscale⟩
  have hc := Metric.tendstoUniformlyOn_iff.mp
    (physicalMap_tendstoUniformlyOn hω (fibreDisc a) node hr hregion haway)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  filter_upwards [hs.eventually (hc δ hδ)] with i hi
  intro p hp
  rw [fibrePreglue_stripMap hω a node (hscale i) (hregion hp)]
  exact hi p hp

end JainFirst.NativeDiscFacePreglue
