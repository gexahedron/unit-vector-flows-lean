module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualSphere
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalSelected
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalFilled
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadChartShapes
import all JainFirst.Unconditional.ContinuationBubbles.CylindricalMixedIntermediaryFootprint

/-! True comparable spheres carry all original physical jets and exact
whole-plane source clearance after finite removal. -/

@[expose] public noncomputable section

open Complex ENNReal Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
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

/-- Exact whole-plane source and physical-map convergence for the
same selected filled sphere, without treating its excluded finite
set as another infinitesimal prelimit chart. -/
theorem cylindrical_comparable_sphere_actual_shape_and_map
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    {u : ℕ → ContinuationStrip D lo hi i o} {σ : ℕ → ℕ} {s : ℕ → ℝ}
    {D' : ContinuationData Ω} {q : R2} {lo' hi' K' : Set Target}
    {c : ℕ → ℂ} {d : ℕ → ℝ} {F : Finset ℂ} {Γ : ℂ → R2 × Target}
    (C : NativeTrimmedPayloadChart u σ D' q lo' hi' K')
    (hC : C.center = fun n ↦ (s n : ℂ) + c n) (hD : C.scale = d) (hS : C.domain = univ)
    (hF : C.exceptional = F) (hEq : EqOn C.map (Prod.snd ∘ Γ) (F : Set ℂ)ᶜ)
    (hΓ : ContMDiffOn IC Ig ∞ Γ (F : Set ℂ)ᶜ)
    (hVal : TendstoLocallyUniformlyOn
      (fun n ↦ (cylindricalNeckEuclideanReadback (edge := edge)) ∘
        (fixedPhysicalGraph (selectedBubbleWindowMap u σ s n) ∘ L) ∘ aff (c n) (d n))
      ((cylindricalNeckEuclideanReadback (edge := edge)) ∘ Γ) atTop (F : Set ℂ)ᶜ)
    (hJets : ∀ X k, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ k (extChartAt Ig X ∘
        (fixedPhysicalGraph (selectedBubbleWindowMap u σ s n) ∘ L) ∘ aff (c n) (d n)))
      (iteratedFDeriv ℝ k (extChartAt Ig X ∘ Γ)) atTop
      ((F : Set ℂ)ᶜ ∩ Γ ⁻¹' (extChartAt Ig X).source)) :
    Nonempty (NativePhysicalChartShape C.center C.scale C.domain) ∧
      NativePhysicalAffineMapReadback u σ C.center C.scale C.map C.domain C.exceptional := by
  let cp := fun n ↦ (s n : ℂ) + c n
  let G : Gauge := Diffeomorph.refl Ig (R2 × Target) ∞
  let v := Prod.snd ∘ Γ
  let f (n : ℕ) := fixedPhysicalGraph (selectedBubbleWindowMap u σ s n) ∘ L
  have hTest := C.tests
  rw [hC,hD,hS,hF] at hTest
  have hNZ := C.scale_nonzero
  rw [hD] at hNZ
  have hRawTest : NativeTrimmedFootprintReadback u σ cp d v univ F := by
    intro A hA hAS
    obtain ⟨hIn,hMass⟩ := hTest A hA hAS
    have hArea : (∫ z in A,boundaryAreaDensity Ω C.map univ z) =
        ∫ z in A,boundaryAreaDensity Ω v univ z := by
      apply setIntegral_congr_fun hA.measurableSet
      intro z hz
      have hzF : z ∈ (F : Set ℂ)ᶜ := (hAS hz).2
      have hNear : C.map =ᶠ[𝓝 z] v :=
        eventually_of_mem (F.finite_toSet.isClosed.isOpen_compl.mem_nhds hzF) hEq
      let df (k : ℂ → Target) := mfderiv IC Iret k z
      have hJ : df C.map = df v := hNear.mfderiv_eq
      rw [boundaryAreaDensity,boundaryAreaDensity,mfderivWithin_univ,mfderivWithin_univ]
      change (Ω).eval₂ (C.map z) (df C.map (1 : ℂ)) (df C.map Complex.I) =
        (Ω).eval₂ (v z) (df v (1 : ℂ)) (df v Complex.I)
      rw [hNear.eq_of_nhds,hJ]
    exact ⟨hIn,hArea ▸ hMass⟩
  have hG (n : ℕ) : selectedWindowGaugedComplexGraph G u σ s n = f n := by
    funext z
    have h := selectedWindowGaugedComplexGraph_recover G u σ s n z
    change selectedWindowGaugedComplexGraph G u σ s n z =
      (L z,stripMap (u (σ n)).map (L z + (s n,0))) at h
    rw [← selectedBubbleWindowMap_eq] at h
    exact h
  have hGv : Prod.snd ∘ (G : (R2 × Target) → R2 × Target) ∘ Γ = v := rfl
  have he := (cylindrical_neck_euclidean_smoothEmbedding (edge := edge)).isEmbedding
  have hRawMap : NativePhysicalAffineMapReadback u σ cp d v univ F := by
    refine native_selected_chart_actual_map_readback G he u σ s c d none F (Γ := Γ) ?_ ?_ ?_ ?_
    · simpa only [compactRootPhysicalCenter,compactRootLocalAnchor,compactRootSignedScale,
        reduceCtorEq,ite_false,compactRootDomain,hGv,cp] using hRawTest
    · simpa only [compactRootDomain,Set.sdiff_eq,univ_inter] using hΓ
    · simpa only [compactRootDomain,Set.sdiff_eq,univ_inter,compactRootLocalAnchor,compactRootSignedScale,
        reduceCtorEq,ite_false,hG,f] using hVal
    · intro X k
      simpa only [compactRootDomain,Set.sdiff_eq,univ_inter,compactRootLocalAnchor,compactRootSignedScale,
        reduceCtorEq,ite_false,hG,f,iteratedFDerivWithin_univ] using hJets X k
  rw [hC,hD,hS,hF]
  exact ⟨⟨hTest.planeShape hNZ⟩,hRawMap.congr_limit (fun z hz ↦ (hEq hz.2).symm)⟩

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_comparable_sphere_actual_shape_and_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_comparable_sphere_actual_shape_and_map
