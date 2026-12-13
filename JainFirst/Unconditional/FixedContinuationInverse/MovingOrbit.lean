module
public import JainFirst.Unconditional.FixedContinuationInverse.Application
public import JainFirst.Unconditional.MovingEndInverse.OrbitUnit

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPhaseCorrection
public import JainFirst.Unconditional.MovingEndInverse.Signed
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryGrowingJetsSelected

/-! The selected original endpoint operator carries the physical longitudinal derivative. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Module Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 JainFirst.StripGluing
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "ds" => ((1,0) : Point)
local instance fixedOrbitFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

open JainFirst.Unconditional.CrossBlock

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
set_option quotPrecheck false in
local notation "nativeForm" D:max => (JainFirst.Pairwise.GraphTrace.nativeLiftedCollarForm.prod (sphereProductForm D))

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)

local notation "Fibre" => ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
  (D → EuclideanSpace ℝ (Fin 2)))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "inc" => (cobordismFixedBoundary_fullAmbientInclusion D)
local notation "fam" => (family D j₀ j₁ hRange₀ hRange₁ selection)
set_option quotPrecheck false in
local notation "pOf" u:max => cobordismFixedBoundaryTracePlanes j₀ j₁ (Strip.map u) ((fam) (u)).frame.frame
  (lower_mem_range D j₀ hRange₀ u) (upper_mem_range D j₁ hRange₁ u)
set_option quotPrecheck false in
local notation "feat" u:max => (cobordismFixedBoundaryFeature inc (Strip.map u) ((fam) (u)).frame.matrix)
set_option quotPrecheck false in
local notation "Pcert" u:max => MixedStageCobordismRelativeUniformWeightCertificate D j₀ j₁ u (fam u).frame
  (lower_mem_range D j₀ hRange₀ u) (upper_mem_range D j₁ hRange₁ u) (fam u).reference

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck
open JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData

theorem fixed_moving_orbit (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output)
    (C : CobordismFixedBoundarySpatialSectionData A (fam u).tube δ (pOf u))
    (hC : (Pcert u) C) (hN : u.Nonstationary)
    (hOne : (fam u).reference.linearization.index = 1)
    (hDir : ∀ a : ℝ, |a| ≤ δ →
      (stripJetOperator 0 (pOf u) 4 (stripDirectionalSymbol C.centreSymbol a)).IsFredholm ∧
      ∃ I : StripLp (E := Fibre) 4 →L[ℝ] StripW1p 0 (pOf u) 4,
        (stripJetOperator 0 (pOf u) 4 (stripDirectionalSymbol C.centreSymbol a)).comp I =
           ContinuousLinearMap.id ℝ _) :
    RegularOrbit inc δ (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) u := by
  let ξ := cobordismFixedBoundary_longitudinalField u.map (fam u).frame.frame
  obtain ⟨v,_,hv,_,hSlice⟩ := hC.physicalSlice hN
  have hValue : (fun z ↦ (v.val z).1) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) • ξ z := by
    filter_upwards [hv,openStrip_ae] with z hz hOpen
    rw [hz]
    change Real.exp (δ * |z.1|) • _ = _
    rw [show ξ z = _ from cobordismFixedBoundary_longitudinalField_eq_open u.map
      (fam u).frame.frame hOpen]
  have hξ : ContDiffOn ℝ ∞ ξ openStrip :=
    (contDiffOn_cobordismFixedBoundary_longitudinalField inc u.map (fam u).frame u.smooth).mono
      (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hK : stripJetOperator δ (pOf u) 4 C.centreSymbol v = 0 := by
    rw [← C.linearization_eq_centreSymbol]
    exact hSlice.2.1.2.1
  have hi : (stripJetOperator δ (pOf u) 4 C.centreSymbol).index = 1 := by
    rw [← C.linearization_eq_centreSymbol]
    exact hC.index_eq_reference.trans hOne
  let G := orbitLocation u (lower_mem_range D j₀ hRange₀ u)
    (upper_mem_range D j₁ hRange₁ u) hδ hZero C
  refine ⟨G,ξ,v,hξ,?_,hValue,hK,hi,hDir⟩
  intro z hz
  let f : Fibre ≃L[ℝ] Fibre := (fam u).frame.frame (stripParameter z.1,chordParameter z.2)
  let g : Fibre ≃L[ℝ] Fibre := C.S.frame 0 z
  have he : g.symm = f := ContinuousLinearEquiv.ext
    (funext fun a ↦ C.orbit_frame (Ioo_subset_Icc_self hz) a)
  have he' : g = f.symm := by rw [← he]; rfl
  change ξ z = g (mfderiv 𝓘(ℝ,Point) (Iₘ D) (stripMap u.map) z ds)
  rw [he']
  exact cobordismFixedBoundary_longitudinalField_eq_open u.map (fam u).frame.frame hz

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary
