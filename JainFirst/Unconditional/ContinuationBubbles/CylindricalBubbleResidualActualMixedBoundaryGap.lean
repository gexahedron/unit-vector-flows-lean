module

public import JainFirst.Unconditional.Extraction.SmallEnergy.StripSmallEnergy

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualMixedBoundaryProbe
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualSigned
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckProbeFixedRing

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualBoundaryCore
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualMixedBoundaryDiagonal

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualInterior
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckResidualUniform
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAttachmentBoundary
import all JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAttachmentInterior

/-! Signed uniform boundary probes on the literal retained cylindrical
windows, with their original physical density, not graph area. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy ContinuationRemovable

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

local notation "Punct" => ({0} : Set ℂ)ᶜ
local notation "en" => (cylindricalNeckEuclideanReadback (edge := edge))


/-- The outer signed leg uses actual old-edge rays and the fixed
off-zero ring in every admissible strict middle scale. A persistent
mark discrepancy would give a positive original half-ball beneath
that same ring on a strict original selection. -/
theorem cylindrical_mixed_outer_mark_of_original_clean_ring
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ)
    (D' : ContinuationData Ω) (g : Gauge)
    (hFirst : ∀ x : R2 × Target, (g x).1 = x.1)
    (hHoriz : ∀ q (v : TangentSpace Ig q),
      (SmoothAlmostComplexStructure.pullback g (continuationPhysicalGraphACS hω D') q v).1 =
        (-v.1.2,v.1.1))
    (hVert : ∀ (q : R2 × Target) (v : TangentSpace Iret q.2), v ≠ 0 →
      0 < (Ω).eval₂ q.2 v
        (SmoothAlmostComplexStructure.pullback g (continuationPhysicalGraphACS hω D') q (0,v)).2)
    {F H N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I' : ModelWithCorners ℝ F H} [I'.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I' ∞ N]
    {j : N → Target} (hLag : (hω).IsLagrangianEmbedding I' j) (hClosed : IsClosed (range j))
    (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {K' : Set Target} (hK : IsCompact K')
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ shift n) Floer.closedStrip K')
    (hData : SelectedBubbleGraphInput hω D' g u σ shift (closedBall q 1) K')
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ closedBall q 1, z.2 = q.2 →
      (g.symm (z,selectedBubbleWindowMap u σ shift n z)).2 ∈ range j)
    {x y : Target} (hx : x ∈ K') (hy : y ∈ K') (hxTr : (g.symm (q,x)).2 ∈ range j)
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0))
    (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : Tendsto (fun n ↦ ε n / ρ n) atTop (𝓝 0)) (hcR : ∀ n, (c n).im = 0)
    {parent child : ℝ → Target} (hPK : MapsTo parent univ K') (hCK : MapsTo child univ K')
    (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x)) (hChild : Tendsto child atTop (𝓝 y))
    {rParent rChild : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo 0 rParent, Tendsto
      (fun n ↦ selectedBubbleWindowMap u σ shift n (boundarySourceAffine top q (c n + (ρ n*t : ℝ))))
      atTop (𝓝 (parent t)))
    (hIn : ∀ T ≥ rChild, Tendsto
      (fun n ↦ selectedBubbleWindowMap u σ shift n (boundarySourceAffine top q (c n + (ε n*T : ℝ))))
      atTop (𝓝 (child T)))
    (hClean : ∀ (τ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono τ → (∀ n, 0 < d n) →
      Tendsto d atTop (𝓝 0) →
      Tendsto (fun n ↦ ε (τ n)/d n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/ρ (τ n)) atTop (𝓝 0) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        let Q (n : ℕ) := originalNeckProbeFootprint (boundarySourceAffine top q) (shift (τ (κ n)))
          (aff (c (τ (κ n))) (d (κ n)) '' nativeBoundaryProbeRing)
        (∀ᶠ n in atTop, Q n ⊆ Floer.closedStrip) ∧ Tendsto (fun n ↦
          ∫ z in Q n, continuationDensity D (u (σ (τ (κ n)))).map z) atTop (𝓝 0)) :
    x = y := by
  rcases cylindrical_selected_boundary_mark_or_probe_on_actual_rays u σ shift D' g
    hFirst hHoriz hVert hLag hClosed top hq hK hConf hData hTrace hx hy hxTr hc hε hρ hε₀ hρ₀
    hRatio hcR hPK hCK hParent hChild hrParent hOut hIn with hEq | hProbe
  · exact hEq
  obtain ⟨Pr⟩ := hProbe
  exfalso
  let d (n : ℕ) := ‖Pr.z n-c (Pr.pick n)‖
  obtain ⟨κ,hκ,hStrip,hZero⟩ := hClean Pr.pick d Pr.strict Pr.dpos Pr.dzero Pr.inner Pr.outer
  let B := boundarySourceAffine top q
  let Q (n : ℕ) := originalNeckProbeFootprint B (shift (Pr.pick (κ n)))
    (aff (c (Pr.pick (κ n))) (d (κ n)) '' nativeBoundaryProbeRing)
  have hQm (n : ℕ) : MeasurableSet (Q n) := by
    have hR : Continuous (aff (c (Pr.pick (κ n))) (d (κ n))) := by
      unfold StableExtraction.planeRescale
      fun_prop
    have hB : Continuous (fun z ↦ B z + (shift (Pr.pick (κ n)), (0 : ℝ))) :=
      (boundarySourceAffine_smooth top q).continuous.add continuous_const
    exact ((nativeBoundaryProbeRing_compact.image hR).image hB).measurableSet
  have hMass : ∀ᶠ n in atTop,
      Pr.threshold ≤ ∫ z in Q n, continuationDensity D (u (σ (Pr.pick (κ n)))).map z := by
    filter_upwards [hStrip,hκ.tendsto_atTop.eventually Pr.original_mass] with n hn hPay
    have hSub : originalNeckProbeFootprint B (shift (Pr.pick (κ n)))
        (boundaryNeckProbe (c (Pr.pick (κ n))) (Pr.z (κ n))) ⊆ Q n :=
      image_mono (native_boundary_probe_subset_fixed_rescaled_ring (hcR (Pr.pick (κ n))) (Pr.dpos (κ n)))
    have hNonneg : ∀ᵐ z ∂volume.restrict (Q n), 0 ≤ continuationDensity D (u (σ (Pr.pick (κ n)))).map z := by
      filter_upwards [ae_restrict_mem (hQm n),ae_restrict_of_ae (Extraction.SmallEnergy.closedStrip_ae_le_openStrip hn)]
        with z hz hO
      exact (u (σ (Pr.pick (κ n)))).density_nonneg (hO hz)
    exact hPay.2.trans (setIntegral_mono_set
      ((continuationDensity_integrable_closed (u (σ (Pr.pick (κ n))))).mono_set hn) hNonneg
      hSub.eventuallySubset)
  obtain ⟨n,hn,hn'⟩ := (hMass.and (hZero.eventually (Iio_mem_nhds Pr.positive))).exists
  exact not_lt_of_ge hn hn'

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_outer_mark_of_original_clean_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_outer_mark_of_original_clean_ring
