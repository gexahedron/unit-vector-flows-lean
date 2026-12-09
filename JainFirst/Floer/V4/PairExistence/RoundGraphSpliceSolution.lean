module

public import JainFirst.Floer.V4.PairExistence.SpatialSpliceInteriorRealization
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceBoundaryBootstrap
public import JainFirst.Floer.V4.PairExistence.SpatialStripCompletedTrace
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpliceAmbientEnergy
public import JainFirst.Floer.V4.PairExistence.SphereProductStripFiniteEnergy
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip

/-! The corrected completed value gives an actual finite-energy strip
with the external chord pair and the two original curved brane traces. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 5700000

variable {V E Z : Type} [Fintype V] [Fintype E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1,0) : Point)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "L" X => V2.decoratedLabels G X
local notation "Brane" b => (L (ite (b = true) Y X))
local notation "time" b => (ite (b = true) (1 : ℝ) 0)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (A : StripData (I := Iₛ) σ)
  {input middle output : HamiltonianChord A (L X) (L Y)}
  (u : Strip A middle output) (v : Strip A input middle)

local notation "u₀" => HeightGraphStripMap.ofStrip G X Y u
local notation "v₀" => HeightGraphStripMap.ofStrip G X Y v

/-- The exact preglued tube, actual finite-feature coefficients and a
completed zero produce a smooth geometric strip of finite native energy. -/
theorem exists_roundGraph_actual_spliceSolution_of_offsetZero
    (hA : A.hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u₀))
    (U : StripProductTransport (heightGraphStripStraightenedMap G X Y φ v₀))
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ,Fibre) Mₛ Fibre ∞)
    {δ : ℝ} (hδ : 0 < δ)
    (S₀ : SpatialStripTube Iₛ (M := Mₛ) δ (roundGraphSpatialPlanes G φ u₀ T))
    (S₁ : SpatialStripTube Iₛ (M := Mₛ) δ (roundGraphSpatialPlanes G φ v₀ U))
    (h₀ : S₀.compactTube = roundGraphSpatialCompactTube G φ u₀ T)
    (h₁ : S₁.compactTube = roundGraphSpatialCompactTube G φ v₀ U)
    (hmap₀ : S₀.map 0 = u.map) (hmap₁ : S₁.map 0 = v.map)
    (eL eR : Fibre ≃L[ℝ] Fibre) (ℓ : ℝ) {planes : Bool → ℝ → Submodule ℝ Fibre}
    (C : SpatialStripTube Iₛ (M := Mₛ) δ planes)
    (hCompact : C.compactTube = chordFlowSplicedCompactTube A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ)
    (hC : EqOn C.tube (chordFlowSplicedTube A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ) (closedStrip ×ˢ univ))
    (hBrane : ∀ side s, ∀ x ∈ ball (0 : Fibre) C.radius,
      x ∈ planes side s → C.tube ((s,time side),x) ∈ Brane side)
    (hL₂ : MemLp (fun w ↦ fderivWithin ℝ (roundGraphSpatialFeatureMap G φ u₀ T)
      closedStrip w ds) 2 ν)
    (hR₂ : MemLp (fun w ↦ fderivWithin ℝ (roundGraphSpatialFeatureMap G φ v₀ U)
      closedStrip w ds) 2 ν)
    (background : Point →ᵇ Z) (O : Set Z) (hO : IsOpen O)
    (J : Z × Fibre → Fibre →L[ℝ] Fibre) (H : Z × Fibre → Fibre)
    (hJ : ContDiffOn ℝ ∞ J (O ×ˢ ball 0 C.radius)) (hH : ContDiffOn ℝ ∞ H (O ×ˢ ball 0 C.radius))
    (hB : background ∈ boundedCompositionDomain O)
    (hBs : ContDiffOn ℝ ∞ (background : Point → Z) openStrip)
    (hExact : ∀ z ∈ openStrip, ∀ x ∈ ball (0 : Fibre) C.radius,
      J (background z,x) = C.pairPrincipalInFrame A z x ∧
      H (background z,x) = C.pairZerothResidualInFrame A z x)
    (error : StripLp (E := Fibre) 4)
    (he : (error : Point → Fibre) =ᵐ[ν] fun z ↦ Real.exp (δ*|z.1|) • H (background z,0))
    (b : StripW1p δ planes 4) (hb : b ∈ C.region)
    (hZero : C.spatialOffsetSection background O hO J H hJ hH error b = 0) :
    ∃ g : Strip A input output, g.map = C.map b := by
  have hHeight : chordVectorField A =
      fun _ ↦ σ.hamiltonianVectorField (sphereProductHeight (roundGraphHeightAxes G φ X Y)) := by
    funext t x
    unfold chordVectorField
    rw [hA]
    exact congrFun (congrFun (roundGraphHeightPairData_vectorField G φ X Y) t) x
  obtain ⟨hξ,hSi,hEq⟩ := C.spatialOffsetSection_zero_actual_equation background O hO J H hJ hH A
    hδ.le error he hB hBs hExact hb hZero
  have hWeak := C.spatialOffsetSection_zero_isWeakCauchyRiemannOn background O hO J H hJ hH
    error he hδ.le hB b hb hZero
  have hTrace (side : Bool) (s : ℝ) : stripMap (C.map b) (s,time side) ∈ Brane side :=
    C.stripMap_mem_originalTrace_of_region hδ.le hb (fun side ↦ Brane side) hBrane side s
  have hSide : ∀ side s, ContMDiffWithinAt 𝓘(ℝ,Point) Iₛ ∞ (stripMap (C.map b)) closedStrip (s,time side) := by
    intro side s
    exact spatialSplice_weak_smooth_at_boundary G φ C A hHeight
      (fun z x ↦ J (background z,x)) (fun z x ↦ H (background z,x)) hExact b hb
      (fun c r ↦ by
        have h := hTrace c r
        cases c <;> simpa only [stripBoundaryTime,graphBranes_support] using h) hWeak side s
  have hSmooth : ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞ (stripMap (C.map b)) closedStrip := by
    rintro ⟨s,t⟩ ht
    change t ∈ Icc (0 : ℝ) 1 at ht
    rcases lt_or_eq_of_le ht.1 with lo | lo
    · rcases lt_or_eq_of_le ht.2 with hi | hi
      · have hm : (s,t) ∈ openStrip := ⟨lo,hi⟩
        exact ((hSi (s,t) hm).contMDiffAt ((isOpen_Ioo.preimage continuous_snd).mem_nhds hm)).contMDiffWithinAt
      · subst t
        exact hSide true s
    · subst t
      exact hSide false s
  have hOutput (t : ChordInterval) : C.map b (chordStart,t) = output.val t := by
    rw [C.map_at_start b t,hCompact,chordFlowSplicedCompactTube,
      stripEndHomeomorph.symm_apply_eq.mpr stripEndHomeomorph_bot.symm,EReal.rec_bot,map_zero,
      ← S₀.map_zero,hmap₀]
    exact u.atOutput t
  have hInput (t : ChordInterval) : C.map b (chordFinish,t) = input.val t := by
    rw [C.map_at_finish b t,hCompact,chordFlowSplicedCompactTube,
      stripEndHomeomorph.symm_apply_eq.mpr stripEndHomeomorph_top.symm,EReal.rec_top,map_zero,
      ← S₁.map_zero,hmap₁]
    exact v.atInput t
  have hBoundary (side : Bool) (c : ChordInterval) :
      C.map b (c,if side then chordFinish else chordStart) ∈ Brane side := by
    let t : ChordInterval := if side then chordFinish else chordStart
    have hE := stripEndHomeomorph.apply_symm_apply c
    generalize he : stripEndHomeomorph.symm c = q at hE
    cases q using EReal.rec with
    | bot =>
      rw [stripEndHomeomorph_bot] at hE
      rw [← hE,hOutput]
      cases side
      · exact output.property.1
      · exact output.property.2.1
    | top =>
      rw [stripEndHomeomorph_top] at hE
      rw [← hE,hInput]
      cases side
      · exact input.property.1
      · exact input.property.2.1
    | coe s =>
      rw [stripEndHomeomorph_coe] at hE
      rw [← hE]
      have ht' : chordParameter (time side) = t := by cases side <;> apply projIcc_of_mem
      simpa only [stripMap,ht',t] using hTrace side s
  have hds := memLp_roundGraphSpliceTube_ambient_longitudinal_two G φ u₀ v₀ T U A ψ hδ
    S₀ S₁ h₀ h₁ eL eR ℓ C hC b hb hξ hSmooth hL₂ hR₂
  have hEnergy := sphereProduct_stripFiniteEnergy_of_longitudinal_memLp D A (C.map b) hSmooth hEq hds
  exact ⟨{ map := C.map b
           atOutput := hOutput
           atInput := hInput
           atLower := hBoundary false
           atUpper := hBoundary true
           smooth := hSmooth
           equation := hEq
           finiteEnergy := hEnergy },rfl⟩

end JainFirst.Floer.V4
