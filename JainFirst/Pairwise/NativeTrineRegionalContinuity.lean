module

public import JainFirst.Pairwise.NativeTrineRegionalContinuityTube
public import JainFirst.Pairwise.NativeTrineRestoredEquationReadout
public import JainFirst.Pairwise.NativeTrineRegionalZeroRecovery
import all JainFirst.Native.BlockC2Geometry
import all JainFirst.Native.SliceStationaryStrips
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Continuity of the literal compactified maps of original regional zeros

Continuity of the supplied corrections in the original fixed source implies
continuity of their actual physical maps on the full compactified square. The
same source gauges give a value readout continuous in the uniform norm. Its almost
everywhere identification with each original tube reader extends to the closed
strip, and density controls both compactified ends. The original tube radius,
packets, zeros, weight and full chord paths are retained throughout.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2
open JainFirst.Native.Slice.Block (closedStrip_subset_closure denseRange_stripParameter)
open JainFirst.Pairwise.NativeTrineRestoredEquation

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem regional_compactValues_eq_fullBoundedValue_finite
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (T : SpatialStripTube I₃ (M := P) δ planes)
    {x : StripW1p δ planes 4} (hx : x ∈ T.region)
    (s : ℝ) (t : ChordInterval) :
    T.compactValues x (stripParameter s, t) = T.fullBoundedValue x (s, (t : ℝ)) := by
  have h := T.compactValues_pullback x hx (s, (t : ℝ))
  have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
  change T.compactValues x (stripParameter s, chordParameter (t : ℝ)) =
    T.fullBoundedValue x (s, (t : ℝ)) at h
  rwa [ht] at h

private theorem regional_fullBoundedValue_eqOn_closedStrip
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (T : SpatialStripTube I₃ (M := P) δ planes)
    (x : StripW1p δ planes 4) (f : Point →ᵇ Fibre)
    (hf : (T.fullBoundedValue x : Point → Fibre) =ᵐ[μ] (f : Point → Fibre)) :
    EqOn (T.fullBoundedValue x : Point → Fibre) (f : Point → Fibre) Floer.closedStrip := by
  have hOpen : EqOn (T.fullBoundedValue x : Point → Fibre)
      (f : Point → Fibre) openStrip :=
    Measure.eqOn_open_of_ae_eq hf (isOpen_Ioo.preimage continuous_snd)
      (T.fullBoundedValue x).continuous.continuousOn f.continuous.continuousOn
  exact hOpen.of_subset_closure
    (T.fullBoundedValue x).continuous.continuousOn f.continuous.continuousOn
    (fun _ hz ↦ Ioo_subset_Icc_self hz) closedStrip_subset_closure

/-- Uniform readout control also controls the entire compactified square,
even for different original moving source planes and tube readers. -/
private theorem regional_dist_compactValues_le_dist_readers
    {δ : ℝ} {planes₀ planes₁ : Bool → ℝ → Submodule ℝ Fibre}
    (T₀ : SpatialStripTube I₃ (M := P) δ planes₀)
    (T₁ : SpatialStripTube I₃ (M := P) δ planes₁)
    {x : StripW1p δ planes₀ 4} {y : StripW1p δ planes₁ 4}
    (hx : x ∈ T₀.region) (hy : y ∈ T₁.region)
    (f g : Point →ᵇ Fibre)
    (hf : (T₀.fullBoundedValue x : Point → Fibre) =ᵐ[μ] (f : Point → Fibre))
    (hg : (T₁.fullBoundedValue y : Point → Fibre) =ᵐ[μ] (g : Point → Fibre)) :
    dist (T₀.compactValues x) (T₁.compactValues y) ≤ dist f g := by
  have hfClosed := regional_fullBoundedValue_eqOn_closedStrip T₀ x f hf
  have hgClosed := regional_fullBoundedValue_eqOn_closedStrip T₁ y g hg
  let e : ℝ × ChordInterval → Square := Prod.map stripParameter id
  have he : DenseRange e := denseRange_stripParameter.prodMap denseRange_id
  let K : Set Square := {z | dist (T₀.compactValues x z) (T₁.compactValues y z) ≤ dist f g}
  have hK : IsClosed K :=
    isClosed_le ((T₀.compactValues x).continuous.dist (T₁.compactValues y).continuous)
      continuous_const
  have hRange : range e ⊆ K := by
    rintro _ ⟨⟨s, t⟩, rfl⟩
    change dist (T₀.compactValues x (stripParameter s, t))
      (T₁.compactValues y (stripParameter s, t)) ≤ dist f g
    rw [regional_compactValues_eq_fullBoundedValue_finite T₀ hx,
      regional_compactValues_eq_fullBoundedValue_finite T₁ hy,
      hfClosed (show (s, (t : ℝ)) ∈ Floer.closedStrip from t.property),
      hgClosed (show (s, (t : ℝ)) ∈ Floer.closedStrip from t.property)]
    simpa only [dist_eq_norm, BoundedContinuousFunction.sub_apply] using
      (f - g).norm_coe_le_norm (s, (t : ℝ))
  exact (ContinuousMap.dist_le dist_nonneg).2
    (fun z ↦ closure_minimal hRange hK (he z))

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  {I : TrineHeightGluingInverseFamily L R ψ B}

local notation "Planes" => chordSplicedPlanes D hσ ψ L.component.tube R.component.tube
  I.left_alignment I.right_alignment B
local notation "Packet" ℓ:max => TrineGluingNonlinearTubeData L.component R.component ψ B
  I.left_alignment I.right_alignment I.middle_data I.whole_data
  I.radius I.neighbourhood I.chart_radius ℓ

/-- The SAME supplied regional states have compactified coordinates continuous
in the uniform norm whenever their coordinates in one original fixed source are
continuous. No continuity of the choice of moving tube reader is supplied. -/
theorem TrineHeightGluingSplicedSourceData.continuous_regionalZero_compactValues
    (S : TrineHeightGluingSplicedSourceData I) (hδ : 0 ≤ δ)
    (a : Ici S.neck) (T₀ : Packet (a : ℝ))
    {A : Type*} [TopologicalSpace A]
    (parameter : A → (S.gauges a).neighborhood) (hParameter : Continuous parameter)
    (C : ∀ b, TrineRegionalZeroData L R ψ B I (parameter b).val)
    (hCoordinates : Continuous (fun b ↦
      (S.sourceEquiv hδ a (parameter b)).symm (C b).correction)) :
    Continuous (fun b ↦ (C b).tube_data.tube.compactValues (C b).correction) := by
  let x (b : A) : StripW1p δ (Planes a) 4 :=
    (S.sourceEquiv hδ a (parameter b)).symm (C b).correction
  let r (b : A) : Point →ᵇ Fibre := valueReader (S.gauges a) T₀.tube (parameter b) (x b)
  have hx : Continuous x := hCoordinates
  have hr : Continuous r :=
    ((continuous_valueReader (S.gauges a) T₀.tube).comp hParameter).clm_apply hx
  have hRead (b : A) :
      ((C b).tube_data.tube.fullBoundedValue (C b).correction : Point → Fibre) =ᵐ[μ]
        (r b : Point → Fibre) := by
    have h := valueReader_ae (S.gauges a) T₀.tube hδ (parameter b)
      (C b).tube_data.tube (x b)
    change ((C b).tube_data.tube.fullBoundedValue
      (S.sourceEquiv hδ a (parameter b) (x b)) : Point → Fibre) =ᵐ[μ]
        (r b : Point → Fibre) at h
    simpa only [x, ContinuousLinearEquiv.apply_symm_apply] using h
  apply continuous_iff_continuousAt.2
  intro b
  apply tendsto_iff_dist_tendsto_zero.2
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun c ↦ regional_dist_compactValues_le_dist_readers
      (C c).tube_data.tube (C b).tube_data.tube
      (C c).correction_region (C b).correction_region (r c) (r b) (hRead c) (hRead b))
    (tendsto_iff_dist_tendsto_zero.1 hr.continuousAt)

/-- The literal physical maps of the supplied original regional zeros depend
continuously on the parameter in the compact-open topology of the FULL square.
Only fixed-source coordinate continuity is assumed; the physical readout is
derived using the unchanged original tube and radius. -/
theorem TrineHeightGluingSplicedSourceData.continuous_regionalZero_physicalMap
    (S : TrineHeightGluingSplicedSourceData I) (hδ : 0 ≤ δ)
    (a : Ici S.neck) (T₀ : Packet (a : ℝ))
    {A : Type*} [TopologicalSpace A]
    (parameter : A → (S.gauges a).neighborhood) (hParameter : Continuous parameter)
    (C : ∀ b, TrineRegionalZeroData L R ψ B I (parameter b).val)
    (hCoordinates : Continuous (fun b ↦
      (S.sourceEquiv hδ a (parameter b)).symm (C b).correction)) :
    Continuous (fun b ↦ (C b).physicalMap) := by
  have hValues := S.continuous_regionalZero_compactValues hδ a T₀ parameter hParameter C
    hCoordinates
  have hEval : Continuous (fun p : A × Square ↦
      (C p.1).tube_data.tube.compactValues (C p.1).correction p.2) :=
    continuous_eval.comp ((hValues.comp continuous_fst).prodMk continuous_snd)
  have hTube := S.continuousOn_splicedCompactTube
    (fun b : A ↦ (parameter b).val) (continuous_subtype_val.comp hParameter)
    (fun b ↦ (C b).tube_data)
  have hPhysical : Continuous (fun p : A × Square ↦
      chordFlowSplicedCompactTube D hσ ψ L.component.tube R.component.tube
        I.left_alignment I.right_alignment ((parameter p.1).val : ℝ)
        (p.2, (C p.1).tube_data.tube.compactValues (C p.1).correction p.2)) :=
    hTube.comp_continuous
      (continuous_fst.prodMk (continuous_snd.prodMk hEval))
      (fun p ↦ ⟨mem_univ _, mem_univ _, by
        simpa only [(C p.1).tube_data.radius_eq] using
          (C p.1).tube_data.tube.compactValues_ball (C p.1).correction p.2⟩)
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hPhysical.congr (fun p ↦ by
    change _ = (C p.1).tube_data.tube.compactTube
      (p.2, (C p.1).tube_data.tube.compactValues (C p.1).correction p.2)
    rw [(C p.1).tube_data.compact_literal])

/-- Native recovery preserves the same continuous full compactified maps;
its smoothness and finite energy are the existing original-zero recovery. -/
theorem TrineHeightGluingSplicedSourceData.continuous_regionalZero_nativeStrip_map
    (S : TrineHeightGluingSplicedSourceData I) (hδ : 0 < δ)
    (a : Ici S.neck) (T₀ : Packet (a : ℝ))
    {A : Type*} [TopologicalSpace A]
    (parameter : A → (S.gauges a).neighborhood) (hParameter : Continuous parameter)
    (C : ∀ b, TrineRegionalZeroData L R ψ B I (parameter b).val)
    (hCoordinates : Continuous (fun b ↦
      (S.sourceEquiv hδ.le a (parameter b)).symm (C b).correction)) :
    Continuous (fun b ↦ ((C b).nativeStrip hδ).map) :=
  S.continuous_regionalZero_physicalMap hδ.le a T₀ parameter hParameter C hCoordinates

end JainFirst.Pairwise.TrineAmbient
