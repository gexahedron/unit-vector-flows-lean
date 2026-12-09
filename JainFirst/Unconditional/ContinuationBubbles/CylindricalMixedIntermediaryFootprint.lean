module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleMixedAttachment
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingTrimmed
import all JainFirst.Unconditional.ContinuationBubbles.RescalingFootprintMassBranches
import all JainFirst.Unconditional.ContinuationBubbles.RescalingSelectedWindows

/-! The same punctured comparable boundary graph supplies exact original
native compact area tests. It never charges a test across a collapsed point. -/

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

/-- The established locally uniform comparable half-plane with first and
all higher within jets, on its genuine punctured carrier. -/
structure CylindricalComparableGraph
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ)
    (D' : ContinuationData Ω) (g : Gauge) (top : Bool)
    (c : ℕ → ℂ) (d : ℕ → ℝ) (Z : Finset ℂ) (Γ : ℂ → R2 × Target) : Prop where
  smooth : ContMDiffOn IC Ig ∞ Γ (HP \ (Z : Set ℂ))
  equation : ∀ z ∈ HP \ (Z : Set ℂ), mfderivWithin IC Ig Γ HP z Complex.I =
    SmoothAlmostComplexStructure.pullback g (continuationPhysicalGraphACS hω D')
      (Γ z) (mfderivWithin IC Ig Γ HP z (1 : ℂ))
  values : TendstoLocallyUniformlyOn
    (fun n ↦ eG ∘ selectedWindowGaugedComplexGraph g u σ shift n ∘ boundaryAffine top (c n).re (d n))
    (eG ∘ Γ) atTop (HP \ (Z : Set ℂ))
  jets : ∀ x k, TendstoLocallyUniformlyOn
    (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt Ig x ∘ selectedWindowGaugedComplexGraph g u σ shift n ∘
      boundaryAffine top (c n).re (d n)) HP)
    (iteratedFDerivWithin ℝ k (extChartAt Ig x ∘ Γ) HP)
    atTop ((HP \ (Z : Set ℂ)) ∩ Γ ⁻¹' (extChartAt Ig x).source)

/-- The closure of the original compact carrier and exact source
coordinate follow from the same raw graph values, on the original
comparably rescaled sequence. -/
theorem cylindrical_comparable_graph_source_confined
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ)
    {D' : ContinuationData Ω} (g : Gauge) (top : Bool) {q : R2}
    {c : ℕ → ℂ} {d : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 (LInv q)))
    (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (hClear : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c n))
    {K' : Set Target} (hK : IsCompact K')
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ shift n) Floer.closedStrip K')
    {Z : Finset ℂ} {Γ : ℂ → R2 × Target}
    (hGraph : CylindricalComparableGraph u σ shift D' g top c d Z Γ) :
    (∀ z ∈ HP \ (Z : Set ℂ), (g (Γ z)).1 = q) ∧
      MapsTo (fun z ↦ (g (Γ z)).2) (HP \ (Z : Set ℂ)) K' := by
  have hGap : Tendsto (fun n ↦ (if top then 1-(c n).im else (c n).im) / d n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hClear] with n hn
    change (1 : ℝ) = cylindricalSphereClearance top (c n) / d n
    rw [← hn,div_self (hd n).ne']
  have hLim := (boundaryAffine_original_attaching_point top hc hd hd₀ hGap).2
  have he := (retained_cylindrical_bubble_graph_embedding (edge := edge)).isEmbedding
  have hSource : ∀ z ∈ HP \ (Z : Set ℂ), (g (Γ z)).1 = L (LInv q) :=
    selected_affine_limit_source g u σ shift hLim he hGraph.values
  refine ⟨fun z hz ↦ (hSource z hz).trans (Complex.equivRealProdCLM.apply_symm_apply q),?_⟩
  intro z hz
  have hT := he.isInducing.tendsto_nhds_iff.2 (hGraph.values.tendsto_at hz)
  have hW := ((continuous_snd.comp g.contMDiff.continuous).tendsto (Γ z)).comp hT
  have hR : ∀ᶠ n in atTop, d n * ‖z‖ ≤ 1 := by
    have h := hd₀.mul_const ‖z‖
    rw [zero_mul] at h
    exact h.eventually (Iic_mem_nhds one_pos)
  refine hK.isClosed.mem_of_tendsto hW (hR.mono fun n hn ↦ ?_)
  change (g (selectedWindowGaugedComplexGraph g u σ shift n (boundaryAffine top (c n).re (d n) z))).2 ∈ K'
  rw [selectedWindowGaugedComplexGraph_recover,← selectedBubbleWindowMap_eq]
  exact hConf n (selectedWindow_real_mem_closed (boundaryAffine_mem_strip top (c n).re (hd n).le hn
    ⟨hz.1,mem_closedBall.2 (by simp [dist_zero_right])⟩))

/-- Exact original complex affine data for the comparable candidate,
including upper sign and precisely one physical stage shift. -/
def cylindricalComparableCentre (top : Bool) (shift : ℕ → ℝ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  (shift n : ℂ) + (((c n).re : ℂ) + if top then Complex.I else 0)

def cylindricalComparableScale (top : Bool) (d : ℕ → ℝ) (n : ℕ) : ℝ :=
  if top then -d n else d n

theorem cylindrical_comparable_graph_trimmed_footprint
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ)
    {D' : ContinuationData Ω} (g : Gauge) (top : Bool) {q : R2}
    {c : ℕ → ℂ} {d : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 (LInv q)))
    (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (hClear : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c n))
    {K' : Set Target} (hData : SelectedBubbleGraphInput hω D' g u σ shift (closedBall q 1) K')
    {Z : Finset ℂ} {Γ : ℂ → R2 × Target}
    (hGraph : CylindricalComparableGraph u σ shift D' g top c d Z Γ) :
    NativeTrimmedFootprintReadback u σ (cylindricalComparableCentre top shift c)
      (cylindricalComparableScale top d) (fun z ↦ (g (Γ z)).2) HP Z := by
  let cs (n : ℕ) : ℂ := ((c n).re : ℂ) + if top then Complex.I else 0
  let rs := cylindricalComparableScale top d
  let S := HP \ (Z : Set ℂ)
  let O := ball (LInv q) 1
  let v := fun z ↦ (g (Γ z)).2
  have hOpenZ := Z.finite_toSet.isClosed.isOpen_compl
  have hDiff : UniqueDiffOn ℝ S := (uniqueDiffOn_setOfPred_le_im 0).inter hOpenZ
  have hNeck (z : ℂ) (hz : z ∈ S) : (Z : Set ℂ)ᶜ ∈ 𝓝 z := hOpenZ.mem_nhds hz.2
  have hGap : Tendsto (fun n ↦ (if top then 1-(c n).im else (c n).im) / d n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hClear] with n hn
    change (1 : ℝ) = cylindricalSphereClearance top (c n) / d n
    rw [← hn,div_self (hd n).ne']
  have hAffine (n : ℕ) : boundaryAffine top (c n).re (d n) = aff (cs n) (rs n) :=
    boundaryAffine_eq_signed_planeRescale _ _ _
  have hLim := (boundaryAffine_original_attaching_point top hc hd hd₀ hGap).2
  have hcs : Tendsto cs atTop (𝓝 (LInv q)) := by
    apply (hLim 0).congr'
    exact Eventually.of_forall fun n ↦ by
      change boundaryAffine top (c n).re (d n) 0 = cs n
      rw [hAffine]
      simp [StableExtraction.planeRescale]
  have hrs : Tendsto rs atTop (𝓝 0) := by
    cases top
    · exact hd₀
    · change Tendsto (fun n ↦ -(d n)) atTop (𝓝 0)
      simpa only [neg_zero] using hd₀.neg
  have hrNE (n : ℕ) : rs n ≠ 0 := by
    cases top <;> simpa [rs,cylindricalComparableScale] using (hd n).ne'
  have hMaps (R : ℝ) : ∀ᶠ n in atTop,
      MapsTo (aff (cs n) (rs n)) (S ∩ ball 0 R) (complexStrip ∩ O) := by
    have hR : Tendsto (fun n ↦ d n * R) atTop (𝓝 0) := by
      simpa only [zero_mul] using hd₀.mul_const R
    have hSmall : ∀ᶠ n in atTop, d n * R ≤ 1 := hR.eventually (Iic_mem_nhds one_pos)
    filter_upwards [hSmall,eventually_selected_affine_window hcs hrs R] with n hn hn' z hz
    exact ⟨hAffine n ▸ boundaryAffine_mem_strip top (c n).re (hd n).le hn
      ⟨hz.1.1,ball_subset_closedBall hz.2⟩,hn' hz.2⟩
  have hNative : ∀ᶠ n in atTop, ∀ z ∈ SO ∩ O,
      LocalContinuationEquation D' (selectedBubbleWindowMap u σ shift n) (L z) ∧
        selectedShiftedBubbleDensity u σ shift n z =
          localContinuationDensity D' (selectedBubbleWindowMap u σ shift n) (L z) :=
    hData.native.mono fun n hn z hz ↦ hn z
      ⟨hz.1,ball_subset_closedBall (complexBall_subset_real_preimage q hz.2)⟩
  have he := (retained_cylindrical_bubble_graph_embedding (edge := edge)).isEmbedding
  have hSource := selected_affine_limit_source g u σ shift hLim he hGraph.values
  have hCR (z : ℂ) (hz : z ∈ S) :
      mfderivWithin IC Ig Γ S z Complex.I =
        SmoothAlmostComplexStructure.pullback g (continuationPhysicalGraphACS hω D')
          (Γ z) (mfderivWithin IC Ig Γ S z (1 : ℂ)) := by
    exact (by simpa only [S,Set.sdiff_eq,mfderivWithin_inter (hNeck z hz)] using hGraph.equation z hz)
  have hJets (x : R2 × Target) : TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ 1 (extChartAt Ig x ∘ selectedWindowGaugedComplexGraph g u σ shift n ∘
        aff (cs n) (rs n)) S)
      (iteratedFDerivWithin ℝ 1 (extChartAt Ig x ∘ Γ) S) atTop (S ∩ Γ ⁻¹' (extChartAt Ig x).source) := by
    refine ((hGraph.jets x 1).congr (fun n z hz ↦ ?_)).congr_right fun z hz ↦ ?_
    · rw [← hAffine n]
      simpa only [S,Set.sdiff_eq] using (iteratedFDerivWithin_inter (n := 1) (hNeck z hz.1)).symm
    · simpa only [S,Set.sdiff_eq] using (iteratedFDerivWithin_inter (n := 1) (hNeck z hz.1)).symm
  intro A hA hAS
  have hInt : ∀ᵐ z ∂volume.restrict A, S ∈ 𝓝 z ∧ ∀ᶠ n in atTop, aff (cs n) (rs n) z ∈ SO := by
    have hNe : ∀ᵐ z ∂volume.restrict A, z.im ≠ 0 :=
      ae_mono Measure.restrict_le_self Complex.ae_im_ne_zero
    filter_upwards [ae_restrict_mem hA.measurableSet,hNe] with z hz hne
    have hpos : 0 < z.im := lt_of_le_of_ne (hAS hz).1 (Ne.symm hne)
    refine ⟨inter_mem (mem_of_superset ((isOpen_lt continuous_const continuous_im).mem_nhds hpos)
      (fun _ (h : 0 < _) ↦ h.le)) (hNeck z (hAS hz)),?_⟩
    simpa only [hAffine,mem_preimage] using boundaryAffine_eventually_interior (c := c) top hd hd₀ hpos
  have h := tendsto_selected_native_affineFootprint_area g hω D' u σ shift
    hDiff hA hAS hrNE hMaps hInt hNative hGraph.smooth hSource hCR he
    (by simpa only [hAffine] using hGraph.values) hJets
  have hEq : (∫ z in A, boundaryAreaDensity Ω v S z) =
      ∫ z in A, boundaryAreaDensity Ω v HP z := by
    apply setIntegral_congr_fun hA.measurableSet
    intro z hz
    simp only [boundaryAreaDensity,S,Set.sdiff_eq,mfderivWithin_inter (hNeck z (hAS hz))]
  have hh := h.2
  change Tendsto _ atTop (𝓝 (∫ z in A, boundaryAreaDensity Ω v S z)) at hh
  rw [hEq] at hh
  exact ⟨h.1,hh⟩

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_comparable_graph_source_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_comparable_graph_source_confined

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_comparable_graph_trimmed_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_comparable_graph_trimmed_footprint
