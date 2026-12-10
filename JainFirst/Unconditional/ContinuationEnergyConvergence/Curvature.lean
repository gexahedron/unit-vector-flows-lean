module

public import JainFirst.Floer.ContinuationCurvature
public import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.IsUniformGroup.Order

/-!
# Convergence of the original continuation curvature integral

The continuation datum stays fixed. Its cylindrical ends confine the
literal Hamiltonian curvature to a fixed finite strip window. Uniform
convergence of the physical maps on that window therefore suffices for
convergence of its integral. Compact-open postcomposition supplies the
uniform curvature convergence without imposing compactness or properness
on the target, or a separately supplied confinement bound.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Interval Manifold Topology

namespace JainFirst.Unconditional.ContinuationEnergyConvergence

open JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (D : ContinuationData form)

private theorem physicalMap_continuous (v : C(Square, M)) :
    Continuous (stripMap v) :=
  v.continuous.comp ((continuous_stripParameter.comp continuous_fst).prodMk
    (continuous_projIcc.comp continuous_snd))

/-- The actual curvature, evaluated on convergent original physical maps,
converges uniformly on each compact source window. No common compact
target carrier is assumed. -/
theorem curvature_tendstoUniformlyOn
    {ι : Type*} {p : Filter ι} (v : ι → C(Square, M)) (u : C(Square, M))
    {A : Set Point} (hA : IsCompact A)
    (hconv : TendstoUniformlyOn (fun n ↦ stripMap (v n)) (stripMap u) p A) :
    TendstoUniformlyOn
      (fun n z ↦ D.curvature z (stripMap (v n) z))
      (fun z ↦ D.curvature z (stripMap u z)) p A := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let vA (n : ι) : C(A, M) :=
    ⟨fun z ↦ stripMap (v n) z, (physicalMap_continuous (v n)).comp continuous_subtype_val⟩
  let uA : C(A, M) :=
    ⟨fun z ↦ stripMap u z, (physicalMap_continuous u).comp continuous_subtype_val⟩
  have hvA : Tendsto vA p (𝓝 uA) := by
    exact ((physicalMap_continuous u).continuousOn.tendsto_domRestrict_iff_tendstoUniformlyOn
      (fun n ↦ (physicalMap_continuous (v n)).continuousOn)).2 hconv
  let source : C(A, Point) := ⟨Subtype.val, continuous_subtype_val⟩
  let curvature : C(Point × M, ℝ) :=
    ⟨fun q ↦ D.curvature q.1 q.2, D.continuous_curvature⟩
  have hgraph : Tendsto (fun n ↦ source.prodMk (vA n)) p (𝓝 (source.prodMk uA)) :=
    (ContinuousMap.continuous_prodMk.tendsto (source, uA)).comp
      (tendsto_const_nhds.prodMk_nhds hvA)
  have hcurvature : Tendsto (fun n ↦ curvature.comp (source.prodMk (vA n))) p
      (𝓝 (curvature.comp (source.prodMk uA))) :=
    (ContinuousMap.continuous_postcomp curvature).continuousAt.tendsto.comp hgraph
  have h := ContinuousMap.tendsto_iff_tendstoUniformly.1 hcurvature
  apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.2
  simpa only [ContinuousMap.coe_comp, Function.comp_def, ContinuousMap.prod_eval,
    vA, uA, source, curvature, ContinuousMap.coe_mk] using h

/-- Cylindricity reduces the whole-strip curvature integral to its literal
finite support window. Uniform physical-map convergence on this one
closed window implies convergence of the original curvature integrals. -/
theorem curvature_integral_tendsto_of_uniformOn
    {ι : Type*} {p : Filter ι} [p.IsCountablyGenerated]
    {R : ℝ} {Hminus Hplus : ℝ → M → ℝ}
    (hends : D.CylindricalEnds R Hminus Hplus)
    (v : ι → C(Square, M)) (u : C(Square, M))
    (hconv : TendstoUniformlyOn (fun n ↦ stripMap (v n)) (stripMap u) p
      (Icc (-R) R ×ˢ Icc (0 : ℝ) 1)) :
    Tendsto (fun n ↦ ∫ z in openStrip, D.curvature z (stripMap (v n) z)) p
      (𝓝 (∫ z in openStrip, D.curvature z (stripMap u z))) := by
  let A : Set Point := Icc (-R) R ×ˢ Icc (0 : ℝ) 1
  let S : Set Point := Icc (-R) R ×ˢ Ioo (0 : ℝ) 1
  have hA : IsCompact A := isCompact_Icc.prod isCompact_Icc
  have hSA : S ⊆ A := prod_mono subset_rfl Ioo_subset_Icc_self
  have hSO : S ⊆ openStrip := fun _ hz ↦ hz.2
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Ioo
  have hfinite : volume S ≠ ⊤ :=
    ne_of_lt ((measure_mono hSA).trans_lt hA.measure_lt_top)
  have hsupport (w : C(Square, M)) :
      (∫ z in openStrip, D.curvature z (stripMap w z)) =
        ∫ z in S, D.curvature z (stripMap w z) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (isOpen_Ioo.preimage continuous_snd).measurableSet hSO
    intro z hz
    exact hends.curvature_eq_zero (fun hs ↦ hz.2 ⟨hs, hz.1⟩) (stripMap w z)
  have hcont (w : C(Square, M)) : Continuous (fun z ↦ D.curvature z (stripMap w z)) :=
    D.continuous_curvature.comp (continuous_id.prodMk (physicalMap_continuous w))
  have hcurv := curvature_tendstoUniformlyOn D v u hA hconv
  obtain ⟨B, hB⟩ := hA.exists_bound_of_continuousOn (hcont u).continuousOn
  have hbound : ∀ᶠ n in p, ∀ z ∈ A, ‖D.curvature z (stripMap (v n) z)‖ ≤ B + 1 :=
    (uniformContinuous_norm.comp_tendstoUniformlyOn hcurv).eventually_forall_le
      (show B < B + 1 by linarith) hB
  have ht : Tendsto (fun n ↦ ∫ z in S, D.curvature z (stripMap (v n) z)) p
      (𝓝 (∫ z in S, D.curvature z (stripMap u z))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B + 1)
    · exact Eventually.of_forall fun n ↦ (hcont (v n)).aestronglyMeasurable
    · filter_upwards [hbound] with n hn
      filter_upwards [ae_restrict_mem hSm] with z hz
      exact hn z (hSA hz)
    · exact integrableOn_const hfinite
    · filter_upwards [ae_restrict_mem hSm] with z hz
      exact hcurv.tendsto_at (hSA hz)
  simpa only [← hsupport] using ht

/-- Locally uniform convergence on the original closed strip supplies the
fixed-window hypothesis. This applies to compact and moving-boundary
continuations without translating their central component. -/
theorem curvature_integral_tendsto_of_locallyUniform
    {ι : Type*} {p : Filter ι} [p.IsCountablyGenerated]
    {R : ℝ} {Hminus Hplus : ℝ → M → ℝ}
    (hends : D.CylindricalEnds R Hminus Hplus)
    (v : ι → C(Square, M)) (u : C(Square, M))
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ stripMap (v n)) (stripMap u) p closedStrip) :
    Tendsto (fun n ↦ ∫ z in openStrip, D.curvature z (stripMap (v n) z)) p
      (𝓝 (∫ z in openStrip, D.curvature z (stripMap u z))) := by
  apply curvature_integral_tendsto_of_uniformOn D hends v u
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_Icc.prod isCompact_Icc)).1 (hconv.mono (fun _ hz ↦ hz.2))

end JainFirst.Unconditional.ContinuationEnergyConvergence
