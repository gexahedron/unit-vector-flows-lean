module

public import JainFirst.Pairwise.TrineSpatialGluingParameterBackground
public import JainFirst.Pairwise.TrineSpatialSectionEndLimits
public import JainFirst.Floer.StripEndTopology
import all JainFirst.Pairwise.TrineSpatialSectionEndLimits
import all JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Native.BlockF2TraceBound

/-!
# Compactification and neck continuity of the true first jets

The derivative slots of the native finite features converge to the same
constant at the two ends: the longitudinal slot vanishes and the time
slot retains the derivative of time. This produces a continuous
compactification of the complete actual first jet. Consequently its
longitudinal translates vary continuously in the supremum norm.

An arbitrary stored bounded background is only specified on the closed
strip. We therefore read it after the canonical transverse clipping;
this agrees literally with the stored field on the physical strip.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Point" => (ℝ × ℝ)

/-- Canonical transverse clipping followed by literal longitudinal
translation of a stored background. -/
@[expose] def spatialGluingParameterClosedTranslate {E : Type} [MetricSpace E]
    (b : Point →ᵇ E) (a : ℝ) : Point →ᵇ E :=
  b.compContinuous ⟨fun z ↦ (z.1 + a, (chordParameter z.2 : ℝ)),
    (continuous_fst.add continuous_const).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))⟩

@[simp] theorem spatialGluingParameterClosedTranslate_apply {E : Type} [MetricSpace E]
    (b : Point →ᵇ E) (a : ℝ) (z : Point) :
    spatialGluingParameterClosedTranslate b a z = b (z.1 + a, (chordParameter z.2 : ℝ)) := rfl

theorem spatialGluingParameterClosedTranslate_eq_on {E : Type} [MetricSpace E]
    (b : Point →ᵇ E) (a : ℝ) {z : Point} (hz : z ∈ closedStrip) :
    spatialGluingParameterClosedTranslate b a z = b (z + (a, 0)) := by
  change b (z.1 + a, (chordParameter z.2 : ℝ)) = _
  rw [show (chordParameter z.2 : ℝ) = z.2 from
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)]
  congr 1
  exact Prod.ext rfl (add_zero _).symm

end JainFirst.Floer.V4

namespace JainFirst.Pairwise.TrineAmbient

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Floer Floer.V4 NativeInterface
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Features" => TrineSpatialFeatures
local notation "Jets" => TrineSpatialJetFeatures
local notation "tail" out => (ite (out = true) (atBot : Filter ℝ) atTop)

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output)
  (T : StripProductTransport (trineSpatialIndexedMap u.map))

/-- The two genuine derivative slots form a continuous field on the
closed strip, including its boundary values. -/
theorem continuousOn_trineSpatialGluingParameterJetSlots :
    ContinuousOn (fun z : Point ↦ (trineSpatialResidualJetAt u.map T z).2) closedStrip := by
  have hf := contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth
  have hd := hf.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp)
  exact (hd.clm_apply continuousOn_const).prodMk (hd.clm_apply continuousOn_const)

/-- The actual first jet extends over the full compactified square. The
extension is produced from native first-jet decay, rather than supplied
as an extra gluing hypothesis. -/
theorem exists_trineSpatialGluingParameterJetCompactification
    (hCert : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (a : Bool → TrineProduct)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t = a out) :
    ∃ J : C(Square, Jets),
      (∀ s : ℝ, ∀ t : ChordInterval,
        J (stripParameter s, t) = trineSpatialResidualJetAt u.map T (s, (t : ℝ))) ∧
      (∀ t : ChordInterval, J (chordStart, t) =
        trineSpatialResidualLimitJet u.map T true (t : ℝ)) ∧
      (∀ t : ChordInterval, J (chordFinish, t) =
        trineSpatialResidualLimitJet u.map T false (t : ℝ)) := by
  let d (z : Point) : Features × Features := (trineSpatialResidualJetAt u.map T z).2
  let d₀ : Features × Features := (0, (1, 0, 0))
  have hd : ContinuousOn d closedStrip := continuousOn_trineSpatialGluingParameterJetSlots u T
  have hLim (out : Bool) : TendstoUniformlyOn (fun s t ↦ d (s, t)) (fun _ ↦ d₀)
      (tail out) (Icc (0 : ℝ) 1) := by
    obtain ⟨B, _, hB⟩ := exists_trineSpatialResidualJet_exp_limit u T hCert hγ hDecay out (ha out)
    have hAbs : Tendsto (fun s : ℝ ↦ |s|) (tail out) atTop := by
      cases out
      · exact tendsto_abs_atTop_atTop
      · exact tendsto_abs_atBot_atTop
    have hExp : Tendsto (fun s : ℝ ↦ B * Real.exp (-γ * |s|)) (tail out) (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using (Real.tendsto_exp_atBot.comp
        (hAbs.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))).const_mul B
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [hB, hExp.eventually (Iio_mem_nhds hε)] with s hs hεs t ht
    rw [dist_comm, dist_eq_norm]
    have hNorm : ‖d (s, t) - d₀‖ ≤
        ‖trineSpatialResidualJetAt u.map T (s, t) - trineSpatialResidualLimitJet u.map T out t‖ :=
      by
        simpa only [Prod.snd_sub, trineSpatialResidualLimitJet] using
          norm_snd_le (trineSpatialResidualJetAt u.map T (s, t) -
            trineSpatialResidualLimitJet u.map T out t)
    exact (hNorm.trans (hs t ht)).trans_lt hεs
  obtain ⟨K, hK, hK₀, hK₁⟩ := exists_compactifiedStripMap hd (hLim true) (hLim false)
  let J : C(Square, Jets) := (trineSpatialFeatures u.map T).prodMk K
  have hClamp (t : ChordInterval) : chordParameter (t : ℝ) = t :=
    projIcc_of_mem zero_le_one t.property
  refine ⟨J, ?_, ?_, ?_⟩
  · intro s t
    change (trineSpatialFeatures u.map T (stripParameter s, t), K (stripParameter s, t)) = _
    rw [hK]
    apply Prod.ext
    · change trineSpatialFeatures u.map T (stripParameter s, t) =
        trineSpatialFeatures u.map T (stripParameter s, chordParameter (t : ℝ))
      rw [hClamp]
    · rfl
  · intro t
    change (trineSpatialFeatures u.map T (chordStart, t), K (chordStart, t)) = _
    rw [hK₀]
    change (_, d₀) = (trineSpatialFeatures u.map T (chordStart, chordParameter (t : ℝ)), d₀)
    rw [hClamp]
  · intro t
    change (trineSpatialFeatures u.map T (chordFinish, t), K (chordFinish, t)) = _
    rw [hK₁]
    change (_, d₀) = (trineSpatialFeatures u.map T (chordFinish, chordParameter (t : ℝ)), d₀)
    rw [hClamp]

/-- The canonical actual background has continuous neck dependence in
the supremum norm, even when the original stored extension was arbitrary
off the physical closed strip. -/
theorem continuous_trineSpatialGluingParameterJetBackground
    (hCert : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (a : Bool → TrineProduct)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t = a out)
    (b : Point →ᵇ Jets)
    (hb : ∀ z ∈ closedStrip, b z = trineSpatialResidualJetAt u.map T z) :
    Continuous (spatialGluingParameterClosedTranslate b) := by
  obtain ⟨J, hJ, -, -⟩ := exists_trineSpatialGluingParameterJetCompactification u T
    hCert hγ hDecay a ha
  have hc : Continuous (spatialGluingParameterTranslated J) :=
    continuous_spatialGluingParameterTranslated.comp (continuous_id.prodMk continuous_const)
  apply hc.congr
  intro r
  apply BoundedContinuousFunction.ext
  intro z
  change compactStripShift r J (stripParameter z.1, chordParameter z.2) =
    b (z.1 + r, (chordParameter z.2 : ℝ))
  rw [compactStripShift_finite, hJ, hb _ (chordParameter z.2).property]

end JainFirst.Pairwise.TrineAmbient
