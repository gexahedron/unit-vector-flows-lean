module

public import JainFirst.Pairwise.NativeOrdinaryCoherentContinuityTube
public import JainFirst.Pairwise.NativeOrdinaryTwistedEquationReadout
import all JainFirst.Native.BlockC2Geometry
import all JainFirst.Native.SliceStationaryStrips
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Continuity of the same ordinary correction's compactified coordinates

The operator `gaugedTwistedValue` is continuous in the full bounded-value norm.
Its almost-everywhere comparison with the actual moving tube extends first to
the closed strip and then, by density, to both compactified ends.  Consequently
the exact compactified values after the original inverse corner twist vary
continuously whenever the original fixed-source coordinates do.  No continuity
of the choice of native model chart or of the literal tube reader is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryCoherentContinuity

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open NativeOrdinaryTwistedSpliceSource TrineAmbient.GluingProjectionGauge
open JainFirst.Native.Slice.Block (closedStrip_subset_closure denseRange_stripParameter)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

section ValueComparison

variable {E : Type} [Fintype E]
local notation "Fibre" => Dart E → EuclideanSpace ℝ (Fin 2)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Pt" => Dart E → UnitSphere

private theorem compactValues_finite {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (T : SpatialStripTube Iₛ (M := Pt) δ planes)
    {x : StripW1p δ planes 4} (hx : x ∈ T.region)
    (s : ℝ) (t : ChordInterval) :
    T.compactValues x (stripParameter s, t) = T.fullBoundedValue x (s, (t : ℝ)) := by
  have h := T.compactValues_pullback x hx (s, (t : ℝ))
  have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
  change T.compactValues x (stripParameter s, chordParameter (t : ℝ)) =
    T.fullBoundedValue x (s, (t : ℝ)) at h
  rwa [ht] at h

private theorem twistedFullBoundedValue_eqOn_closedStrip
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (T : SpatialStripTube Iₛ (M := Pt) δ planes) (Q : Fibre ≃ₗᵢ[ℝ] Fibre)
    (x : StripW1p δ planes 4) (f : Point →ᵇ Fibre)
    (hf : (fun z ↦ Q (T.fullBoundedValue x z)) =ᵐ[μ] (f : Point → Fibre)) :
    EqOn (fun z ↦ Q (T.fullBoundedValue x z)) (f : Point → Fibre) Floer.closedStrip := by
  have hc : Continuous (fun z ↦ Q (T.fullBoundedValue x z)) :=
    Q.continuous.comp (T.fullBoundedValue x).continuous
  have hOpen : EqOn (fun z ↦ Q (T.fullBoundedValue x z))
      (f : Point → Fibre) openStrip :=
    Measure.eqOn_open_of_ae_eq hf (isOpen_Ioo.preimage continuous_snd)
      hc.continuousOn f.continuous.continuousOn
  exact hOpen.of_subset_closure hc.continuousOn f.continuous.continuousOn
    (fun _ hz ↦ Ioo_subset_Icc_self hz) closedStrip_subset_closure

/-- Sup-norm comparison for exact compactified coordinates in potentially
different original tubes and their retained constant isometries. -/
theorem dist_twistedCompactValues_le_dist_readers
    {δ : ℝ} {planes₀ planes₁ : Bool → ℝ → Submodule ℝ Fibre}
    (T₀ : SpatialStripTube Iₛ (M := Pt) δ planes₀)
    (T₁ : SpatialStripTube Iₛ (M := Pt) δ planes₁)
    (Q₀ Q₁ : Fibre ≃ₗᵢ[ℝ] Fibre)
    {x : StripW1p δ planes₀ 4} {y : StripW1p δ planes₁ 4}
    (hx : x ∈ T₀.region) (hy : y ∈ T₁.region)
    (f g : Point →ᵇ Fibre)
    (hf : (fun z ↦ Q₀ (T₀.fullBoundedValue x z)) =ᵐ[μ] (f : Point → Fibre))
    (hg : (fun z ↦ Q₁ (T₁.fullBoundedValue y z)) =ᵐ[μ] (g : Point → Fibre)) :
    dist (⟨fun q ↦ Q₀ (T₀.compactValues x q), Q₀.continuous.comp (T₀.compactValues x).continuous⟩ :
      C(Square, Fibre))
      (⟨fun q ↦ Q₁ (T₁.compactValues y q), Q₁.continuous.comp (T₁.compactValues y).continuous⟩ :
        C(Square, Fibre)) ≤ dist f g := by
  have hfClosed := twistedFullBoundedValue_eqOn_closedStrip T₀ Q₀ x f hf
  have hgClosed := twistedFullBoundedValue_eqOn_closedStrip T₁ Q₁ y g hg
  let e : ℝ × ChordInterval → Square := Prod.map stripParameter id
  have he : DenseRange e := denseRange_stripParameter.prodMap denseRange_id
  let K : Set Square := {z | dist (Q₀ (T₀.compactValues x z))
    (Q₁ (T₁.compactValues y z)) ≤ dist f g}
  have hK : IsClosed K :=
    isClosed_le ((Q₀.continuous.comp (T₀.compactValues x).continuous).dist
      (Q₁.continuous.comp (T₁.compactValues y).continuous)) continuous_const
  have hRange : range e ⊆ K := by
    rintro _ ⟨⟨s, t⟩, rfl⟩
    change dist (Q₀ (T₀.compactValues x (stripParameter s, t)))
      (Q₁ (T₁.compactValues y (stripParameter s, t))) ≤ dist f g
    have hfPoint : Q₀ (T₀.fullBoundedValue x (s, (t : ℝ))) = f (s, (t : ℝ)) :=
      hfClosed (show (s, (t : ℝ)) ∈ Floer.closedStrip from t.property)
    have hgPoint : Q₁ (T₁.fullBoundedValue y (s, (t : ℝ))) = g (s, (t : ℝ)) :=
      hgClosed (show (s, (t : ℝ)) ∈ Floer.closedStrip from t.property)
    rw [compactValues_finite T₀ hx, compactValues_finite T₁ hy, hfPoint, hgPoint]
    simpa only [dist_eq_norm, sub_apply] using (f - g).norm_coe_le_norm (s, (t : ℝ))
  exact (ContinuousMap.dist_le dist_nonneg).2
    (fun z ↦ closure_minimal hRange hK (he z))

end ValueComparison

section Original

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  (W : RetainedFrames G φ hw u v) (a : NeckRay W)
  (A : ContinuousWeightedSourceGaugeFamily (twistedPlanes W) a)

local notation "Fibre" => Dart E → EuclideanSpace ℝ (Fin 2)
local notation "X" => StripW1p δ (twistedPlanes W a) 4
local notation "T" R:max => W.frames.transport (R : ℝ) (Subtype.property R)
local notation "B" R:max => W.restored (R : ℝ) (Subtype.property R)

/-- Exact compactified coordinates of an original literal state, read in the
single fixed exterior-corner model. -/
def twistedCompactValues (R : NeckRay W) (x : StripW1p δ (literalPlanes W R) 4) :
    C(Square, Fibre) :=
  ⟨fun q ↦ (cornerTwist (T R)).symm
      ((B R).coefficientSection.tube.compactValues (literalCoefficientState W R x) q),
    (cornerTwist (T R)).symm.continuous.comp
      ((B R).coefficientSection.tube.compactValues (literalCoefficientState W R x)).continuous⟩

/-- Fixed-source continuity gives full compactified value continuity, including
both end paths. The actual regional states, original radius and same gauge are
used at every parameter. -/
theorem continuous_twistedCompactValues
    {K : Type*} [TopologicalSpace K]
    (parameter : K → A.neighborhood) (hParameter : Continuous parameter)
    (x : K → X) (hx : Continuous x)
    (hRegion : ∀ k, intoLiteral W a A (parameter k) (x k) ∈
      (B (parameter k).val).nativeChart.region) :
    Continuous (fun k ↦ twistedCompactValues W (parameter k).val
      (intoLiteral W a A (parameter k) (x k))) := by
  let r (k : K) : Point →ᵇ Fibre := gaugedTwistedValue W a A (parameter k) (x k)
  have hr : Continuous r :=
    ((continuous_gaugedTwistedValue W a A).comp hParameter).clm_apply hx
  have hRead (k : K) :
      (fun z ↦ (cornerTwist (T (parameter k).val)).symm
        ((B (parameter k).val).coefficientSection.tube.fullBoundedValue
          (literalCoefficientState W (parameter k).val
            (intoLiteral W a A (parameter k) (x k))) z)) =ᵐ[μ]
        (r k : Point → Fibre) :=
    (gaugedTwistedValue_ae W a A (parameter k) (x k)).symm
  apply continuous_iff_continuousAt.2
  intro k
  apply tendsto_iff_dist_tendsto_zero.2
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun j ↦ dist_twistedCompactValues_le_dist_readers
      (B (parameter j).val).coefficientSection.tube
      (B (parameter k).val).coefficientSection.tube
      (cornerTwist (T (parameter j).val)).symm (cornerTwist (T (parameter k).val)).symm
      ((literalCoefficientState_mem_region W (parameter j).val _).2 (hRegion j))
      ((literalCoefficientState_mem_region W (parameter k).val _).2 (hRegion k))
      (r j) (r k) (hRead j) (hRead k))
    (tendsto_iff_dist_tendsto_zero.1 hr.continuousAt)

end Original

end JainFirst.Pairwise.NativeOrdinaryCoherentContinuity
