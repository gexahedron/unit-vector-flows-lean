module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalMixedIntermediaryFootprint
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableFill
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.LocalGradient
import all JainFirst.Floer.Strip
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-! The punctured comparable physical area is integrable and paid by the
original continuation sequence, without charging across collapsed points. -/

@[expose] public noncomputable section

open Complex ENNReal Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy ContinuationRemovable Extraction.SmallEnergy

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "SO" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

section RetainedCylinder

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward


local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Gmove" => (physicalGraphGauge (F := RD) WB forward)
local notation "Gfixed" => (Diffeomorph.refl Ig (R2 × Target) ∞)
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "hΩ" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))
local notation "hω" => (hΩ).isNondegenerate
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "embedNative" => (cobordismFixedBoundary_fullAmbientInclusion RD)
local notation "eG" => (Prod.map (id : R2 → R2) (embedNative : Target → Y))
local notation "Lout" =>
  (cobordismFixedBoundaryLower (WB).outgoingProfile
    (compactSupport edge (originalMovedLower G hRef upper hUpper a)))

local notation "en" => (cylindricalNeckEuclideanReadback (edge := edge))
local notation "Gauge" => ((R2 × Target) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × Target))

open StableExtraction

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane
local notation "aff" => StableExtraction.planeRescale

/-- The finite number of exceptional coordinates is null, and smooth
physical density on the complement inherits the original total energy
bound by exhausting just the exact compact native footprint tests. -/
theorem cylindrical_comparable_integrable_area_of_trimmed_tests
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ)
    {C : ℕ → ℂ} {r : ℕ → ℝ} {Z : Finset ℂ} {v : ℂ → Target}
    (hv : ContMDiffOn IC Iret ∞ v (HP \ (Z : Set ℂ)))
    {J : SmoothAlmostComplexStructure Iret Target} (hJ : (Ω).Tames J)
    (hCR : ∀ z ∈ HP \ (Z : Set ℂ), mfderivWithin IC Iret v HP z Complex.I =
      J (v z) (mfderivWithin IC Iret v HP z (1 : ℂ)))
    (hRead : NativeTrimmedFootprintReadback u σ C r v HP Z)
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (σ n)).energy ≤ B) :
    IntegrableOn (boundaryAreaDensity Ω v HP) HP ∧
      (∫ z in HP, boundaryAreaDensity Ω v HP z) ≤ B := by
  let S := HP \ (Z : Set ℂ)
  let b := boundaryAreaDensity Ω v HP
  let T := trimmedBubbleDomain HP Z
  have hHP : IsClosed HP := isClosed_le continuous_const Complex.continuous_im
  have hZ := Z.finite_toSet.isClosed
  have hHPm : MeasurableSet HP := hHP.measurableSet
  have hZm : MeasurableSet (Z : Set ℂ) := hZ.measurableSet
  have hS : MeasurableSet S := hHPm.diff hZm
  have hDiff : UniqueDiffOn ℝ S := (uniqueDiffOn_setOfPred_le_im 0).inter hZ.isOpen_compl
  have hCont : ContinuousOn b S := by
    refine (StableExtraction.continuousOn_boundaryAreaDensity Ω hDiff (hv.of_le (by simp))).congr ?_
    intro z hz
    simp only [b,boundaryAreaDensity,S,Set.sdiff_eq,
      mfderivWithin_inter (hZ.isOpen_compl.mem_nhds hz.2)]
  have hNN (z : ℂ) (hz : z ∈ S) : 0 ≤ b z :=
    boundary_neck_area_nonneg hJ (hCR z hz)
  have hAvoid : ∀ᵐ z : ℂ ∂volume, z ∉ (Z : Set ℂ) :=
    measure_eq_zero_iff_ae_notMem.1 (Z.finite_toSet.measure_zero volume)
  have hμ : (volume : Measure ℂ).restrict S = volume.restrict HP := by
    apply Measure.restrict_congr_set
    exact hAvoid.mono fun _ hz ↦ and_iff_left hz
  have hSM : AEStronglyMeasurable b (volume.restrict HP) := by
    rw [← hμ]
    exact hCont.aestronglyMeasurable hS
  have hbNN : 0 ≤ᵐ[volume.restrict HP] b := by
    rw [← hμ]
    exact ae_restrict_of_forall_mem hS hNN
  have hBound (m : ℕ) : (∫ z in T m, b z) ≤ B := by
    obtain ⟨hFoot,hMass⟩ := hRead.trimmed hHP m
    apply le_of_tendsto hMass
    filter_upwards [hFoot,hB] with n hn hnB
    let Q := physicalBubbleFootprint (C n) (r n) (T m)
    let f := continuationDensity D (u (σ n)).map
    have hSc : ∀ᵐ z ∂(volume : Measure R2).restrict Floer.closedStrip, 0 ≤ f z := by
      filter_upwards [ae_restrict_mem (isClosed_Icc.preimage continuous_snd).measurableSet,
        ae_restrict_of_ae (closedStrip_ae_le_openStrip (S := Floer.closedStrip) Subset.rfl)]
          with z hz hO
      exact (u (σ n)).density_nonneg (hO hz)
    have hIn : (∫ z in Q, f z) ≤ ∫ z in Floer.closedStrip, f z :=
      setIntegral_mono_set (continuationDensity_integrable_closed (u (σ n)))
        hSc hn.eventuallySubset
    have hRes : (volume : Measure R2).restrict openStrip = volume.restrict Floer.closedStrip := by
      apply Measure.restrict_congr_set
      filter_upwards [closedStrip_ae_le_openStrip (S := Floer.closedStrip) Subset.rfl] with z h
      exact ⟨fun hz ↦ Ioo_subset_Icc_self hz,h⟩
    exact hIn.trans (by simpa only [f,ContinuationStrip.energy,hRes] using hnB)
  have hT (m : ℕ) : IsCompact (T m) := trimmedBubbleDomain_isCompact hHP Z m
  have hTS (m : ℕ) : T m ⊆ S := fun _ hz ↦ ⟨hz.1.1,fun hp ↦
    hz.2 (self_subset_thickening (by positivity) _ hp)⟩
  have hLi : (∫⁻ z in HP, ENNReal.ofReal (b z)) ≤ ENNReal.ofReal B := by
    rw [← hμ]
    change (∫⁻ z in HP \ (Z : Set ℂ), ENNReal.ofReal (b z)) ≤ ENNReal.ofReal B
    rw [← iUnion_trimmedBubbleDomain]
    rw [setLIntegral_iUnion_of_directed _ (trimmedBubbleDomain_mono HP Z).directed_le]
    apply iSup_le
    intro m
    have hb : IntegrableOn b (T m) := (hCont.mono (hTS m)).integrableOn_compact (hT m)
    rw [← ofReal_integral_eq_lintegral_ofReal hb
      (ae_restrict_of_forall_mem (hT m).measurableSet (fun z hz ↦ hNN z (hTS m hz)))]
    exact ENNReal.ofReal_le_ofReal (hBound m)
  have hInt : IntegrableOn b HP :=
    (lintegral_ofReal_ne_top_iff_integrable hSM hbNN).1 (ne_top_of_le_ne_top ofReal_ne_top hLi)
  have hB₀ : 0 ≤ B := (integral_nonneg_of_ae (ae_restrict_of_forall_mem (hT 0).measurableSet
    (fun z hz ↦ hNN z (hTS 0 hz)))).trans (hBound 0)
  have hBound' := ENNReal.toReal_mono ofReal_ne_top hLi
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hbNN,ENNReal.toReal_ofReal hB₀,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hbNN)] at hBound'
  exact ⟨hInt,hBound'⟩

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_comparable_integrable_area_of_trimmed_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_comparable_integrable_area_of_trimmed_tests
