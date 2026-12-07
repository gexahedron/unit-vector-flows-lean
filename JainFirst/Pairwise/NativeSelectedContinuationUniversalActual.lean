module

public import JainFirst.Pairwise.NativeSelectedContinuationUniversalReadout
public import JainFirst.Pairwise.NativeSelectedContinuationUniversal
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactIncoming
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactCylindrical
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmBaselineMoving
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmSelectedMoving

/-!
# Universal surjectivity on the original Fredholm continuation charts

Each upgrade consumes one original Fredholm witness and keeps its planes,
tube, nonlinear section, state operator and parameter operator together.
The physical readouts are recovered from that same coefficient witness;
no new Fredholm or readout premise is imposed on the actual families.

`fixedPairUniversalWitness_of_fredholm` applies to every exact
`FixedPairFredholmWitness`.  Besides the direct ordinary specialization
below, its compact physical/final and incoming applications are obtained
from these existing producers, with all their original arguments retained:
`exists_compactTraceEndPhysicalFredholm`,
`exists_compactTraceEndFinalFredholm`,
`exists_retainedCompactCylindricalPhysicalFredholm`,
`exists_retainedCompactCylindricalFinalFredholm`,
`exists_retainedOrdinaryToIncomingPhysicalFredholm`, and
`exists_retainedIncomingToOrdinaryPhysicalFredholm`.
All six return precisely the predicate consumed by the generic upgrade.
The lower track in that upgrade is arbitrary, so the final-time lower and
the physical incoming lower require no change of the represented strip.

The two moving applications invoke the original baseline and selected
packet Fredholm producers once.  Both comparison directions, the full
chord paths and the already retained weight remain in their types.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationUniversal

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open Unconditional.ContinuationData Unconditional.ContinuationWeight
open NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters
local notation "CompactBase[" D "]" =>
  CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)
local notation "CompactFeature[" D "]" => (ℝ × CompactBase[D])
local notation "CompactJet[" D "]" =>
  (CompactFeature[D] × (Point →L[ℝ] CompactFeature[D]))

section Compact

variable {D : Type} [Fintype D]

local instance : NormedAddCommGroup CompactBase[D] := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance : NormedSpace ℝ CompactBase[D] := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance : NormedSpace ℝ CompactFeature[D] := Prod.normedSpace
local instance : NormedSpace ℝ (Point →L[ℝ] CompactFeature[D]) := by
  let _ : SMulCommClass ℝ ℝ CompactFeature[D] := smulCommClass_self ℝ CompactFeature[D]
  exact ContinuousLinearMap.toNormedSpace
local instance : NormedSpace ℝ CompactJet[D] := Prod.normedSpace
local instance : ProperSpace CompactJet[D] := by
  let _ : FiniteDimensional ℝ
      ((D → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (D → Vec3)) :=
    ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ CompactFeature[D] := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] CompactFeature[D]) :=
    ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ CompactJet[D]

/-- Every field of the original fixed-pair Fredholm witness is retained
inside the same existential tuple, together with surjectivity of its full
operator and its literal nonlinear-section derivative. -/
def FixedPairUniversalWitness
    (low high : BraneData (sphereProductModel D) (D → UnitSphere))
    {D₀ : ContinuationData (sphereProductForm D)}
    {Pminus Pplus : StripData (sphereProductForm D)} {O K : Set (D → UnitSphere)}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (a₀ : Λ) (δ : ℝ) (u : C(ChordInterval × ChordInterval, D → UnitSphere))
    (input output : C(ChordInterval, D → UnitSphere)) : Prop :=
  ∃ (planes : Bool → ℝ → Submodule ℝ (D → EuclideanSpace ℝ (Fin 2)))
    (S : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes)
    (Ψ : StripW1p δ planes 4 × Λ → StripLp (E := D → EuclideanSpace ℝ (Fin 2)) 4)
    (L : StripW1p δ planes 4 →L[ℝ] StripLp (E := D → EuclideanSpace ℝ (Fin 2)) 4)
    (B : Λ →L[ℝ] StripLp (E := D → EuclideanSpace ℝ (Fin 2)) 4),
    S.map 0 = u ∧
    (∀ b t, S.map b (chordStart, t) = output t ∧ S.map b (chordFinish, t) = input t) ∧
    (∀ b ∈ S.region, ∀ s, S.map b (stripParameter s, chordStart) ∈ low.support ∧
      S.map b (stripParameter s, chordFinish) ∈ high.support) ∧
    (∀ b ∈ S.core, ∀ s v, S.frame b (s, 0) v ∈ planes false s ↔
      low.TangentAt (stripMap (S.map b) (s, 0)) v) ∧
    (∀ b ∈ S.core, ∀ s v, S.frame b (s, 1) v ∈ planes true s ↔
      high.TangentAt (stripMap (S.map b) (s, 1)) v) ∧
    ContDiffOn ℝ ∞ Ψ (S.region ×ˢ (univ : Set Λ)) ∧
    Ψ (0, a₀) = 0 ∧ HasFDerivAt (fun x ↦ Ψ (x, a₀)) L 0 ∧
    HasFDerivAt Ψ (L.coprod B) (0, a₀) ∧
    Nonempty (ContinuationSectionCoefficients (Z := CompactJet[D]) S family a₀ Ψ L) ∧
    (fderiv ℝ (fun x ↦ Ψ (x, a₀)) 0).IsFredholm ∧
    Surjective (L.coprod B) ∧ Surjective (fderiv ℝ Ψ (0, a₀))

/-- Upgrade the exact supplied compact Fredholm witness, preserving every
one of its fields.  All physical and final compact fixed-pair producers
listed above have this same input predicate. -/
theorem fixedPairUniversalWitness_of_fredholm
    (low high : BraneData (sphereProductModel D) (D → UnitSphere))
    {D₀ : ContinuationData (sphereProductForm D)}
    {Pminus Pplus : StripData (sphereProductForm D)} {K : Set (D → UnitSphere)}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus univ K) (a₀ : Λ)
    {lower upper : ChordInterval → Set (D → UnitSphere)}
    {input output : C(ChordInterval, D → UnitSphere)}
    (u : ContinuationStrip (family.data a₀) lower upper input output) {δ : ℝ}
    (h : FixedPairFredholmWitness low high family a₀ δ u.map input output) :
    FixedPairUniversalWitness low high family a₀ δ u.map input output := by
  obtain ⟨planes, S, Ψ, L, B, hMap, hEnds, hSides, hSide₀, hSide₁,
    hSmooth, hZero, hL, hDeriv, hC, hFred⟩ := h
  obtain ⟨C⟩ := hC
  have hFredL : L.IsFredholm := by
    rwa [hL.fderiv] at hFred
  have hOnto : Surjective (fderiv ℝ Ψ (0, a₀)) :=
    surjective_nativeContinuation_fderiv
      (cobordismFixedBoundary_sphereProductInclusion D)
      (sphereProductForm_isSymplectic D).isNondegenerate
      family a₀ u S hMap Ψ L B hDeriv
      (nativeState_readout_of_coefficients C)
      (nativeParameter_readout_of_coefficients C u hMap B hDeriv) hFredL
      isOpen_sourceCore sourceCore_nonempty subset_rfl (fun _ _ ↦ mem_univ _)
  refine ⟨planes, S, Ψ, L, B, hMap, hEnds, hSides, hSide₀, hSide₁,
    hSmooth, hZero, hL, hDeriv, ⟨C⟩, hFred, ?_, hOnto⟩
  rwa [hDeriv.fderiv] at hOnto

end Compact

section Ordinary

open Unconditional.OrdinaryStage GraphTrace

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Every original ordinary fixed pair, including the empty stage, inherits
universal surjectivity at the same retained weight from its proved
Fredholm chart.  The family, parameter and full chords are unchanged. -/
theorem exists_retainedOrdinaryFixedPairUniversal
    {a : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : Λ} {δ : ℝ}
    (hWeight : ∀ P : OrdinaryStageFamily G φ a F aL,
      OrdinaryStageAllStagesAdmissible G φ P δ)
    (P₁ P₂ : OrdinaryStageFamily G φ a F aL) (s : Finset E)
    (K : CompactContinuationFamily (P₁.data s) (P₂.data s)) (b : Λ)
    {input : mixedStageChord G (P₂.data s) s} {output : mixedStageChord G (P₁.data s) s}
    (u : ContinuationStrip (K.family.data b) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ edgeStage s) input.val output.val) :
    FixedPairUniversalWitness (graphBranes G φ Floer.V2.Label.vertex)
      (nativeStageBrane s) K.family b δ u.map input.val output.val := by
  exact fixedPairUniversalWitness_of_fredholm
    (graphBranes G φ Floer.V2.Label.vertex) (nativeStageBrane s) K.family b u
    (exists_retainedOrdinaryFixedPairFredholm G φ hWeight P₁ P₂ s K b u)

end Ordinary

end JainFirst.Pairwise.NativeSelectedContinuationUniversal

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open Unconditional.ContinuationData Unconditional.ContinuationWeight
open NativeSelectedContinuationFredholm NativeSelectedContinuationUniversal
open NativeCylindricalEdgeFirst GraphTrace CylindricalGraphBraneAttachment
  NativeCylindricalOriginalEnds NativeCylindricalReindex NativeCylindricalGraph

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters
local notation "MovingFibre[" D "]" => ((ℂ × (R² × R²)) × (D → R²))
local notation "MovingAmbient[" D "]" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "MovingBase[" D "]" =>
  CobordismFixedBoundaryFeatures MovingFibre[D] MovingAmbient[D]
local notation "MovingFeature[" D "]" => (Point × (ℝ × MovingBase[D]))
local notation "MovingJet[" D "]" =>
  (MovingFeature[D] × (Point →L[ℝ] MovingFeature[D]))
local notation "MovingModel[" D "]" =>
  (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "MovingTarget[" D "]" => CobordismFixedBoundaryAmbient (D → UnitSphere)

local instance {D : Type} [Fintype D] : NormedAddCommGroup MovingBase[D] := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance {D : Type} [Fintype D] : NormedSpace ℝ MovingBase[D] := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance {D : Type} [Fintype D] : NormedSpace ℝ MovingFeature[D] := Prod.normedSpace
local instance {D : Type} [Fintype D] : NormedSpace ℝ (Point →L[ℝ] MovingFeature[D]) := by
  let _ : SMulCommClass ℝ ℝ MovingFeature[D] := smulCommClass_self ℝ MovingFeature[D]
  exact ContinuousLinearMap.toNormedSpace
local instance {D : Type} [Fintype D] : NormedSpace ℝ MovingJet[D] := Prod.normedSpace
local instance {D : Type} [Fintype D] : ProperSpace MovingJet[D] := by
  let _ : FiniteDimensional ℝ (MovingFibre[D] →L[ℝ] MovingAmbient[D]) :=
    ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ MovingFeature[D] := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] MovingFeature[D]) :=
    ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ MovingJet[D]

section Baseline

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)
  (s : Finset E) (axes : Dart E → Vec3) {forward : Bool}
  (K : CylindricalContinuationFamily G φ edge hRef upper hUpper hR W s axes forward)

/-- Both baseline directions use the actual family's own Fredholm tuple and
free perturbation region.  No replacement section or family is selected. -/
theorem exists_baseline_nativeContinuation_universal
    {ordinaryAxes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : Λ} {δ : ℝ}
    (hw : ContinuationCommonWeightAt G φ ordinaryAxes F aL edge hRef upper hUpper hR W axes δ)
    (he : edge ∉ s) (a₀ : Λ)
    {input : HamiltonianChord
      (actualSharedData edge hRef upper hUpper s axes (R * horizontalTraceRotation.im))
      (movingLowerTrack G edge hRef upper hUpper W axes forward chordFinish)
      (upperBrane edge hR s).support}
    {output : HamiltonianChord
      (actualSharedData edge hRef upper hUpper s axes (R * horizontalTraceRotation.im))
      (movingLowerTrack G edge hRef upper hUpper W axes forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip (K.family.data a₀)
      (movingLowerTrack G edge hRef upper hUpper W axes forward)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val) :
    ∃ (planes : Bool → ℝ → Submodule ℝ MovingFibre[RemainingDart edge])
      (S : SpatialStripTube MovingModel[RemainingDart edge]
        (M := MovingTarget[RemainingDart edge]) δ planes)
      (Ψ : StripW1p δ planes 4 × Λ → StripLp (E := MovingFibre[RemainingDart edge]) 4)
      (L : StripW1p δ planes 4 →L[ℝ] StripLp (E := MovingFibre[RemainingDart edge]) 4)
      (B : Λ →L[ℝ] StripLp (E := MovingFibre[RemainingDart edge]) 4),
      S.map 0 = u.map ∧ Ψ (0, a₀) = 0 ∧
      HasFDerivAt (fun x ↦ Ψ (x, a₀)) L 0 ∧ HasFDerivAt Ψ (L.coprod B) (0, a₀) ∧
      Nonempty (ContinuationSectionCoefficients (Z := MovingJet[RemainingDart edge])
        S K.family a₀ Ψ L) ∧
      (fderiv ℝ (fun x ↦ Ψ (x, a₀)) 0).IsFredholm ∧
      Surjective (L.coprod B) ∧ Surjective (fderiv ℝ Ψ (0, a₀)) := by
  obtain ⟨planes, S, Ψ, L, B, hMap, hZero, hL, hDeriv, hC, hFred⟩ :=
    exists_baseline_nativeContinuation_fredholm G φ edge hRef upper hUpper hR W s axes K
      hw he a₀ u
  obtain ⟨C⟩ := hC
  have hFredL : L.IsFredholm := by
    rwa [hL.fderiv] at hFred
  obtain ⟨W_u, hW, hWne, hWcore, hVisit⟩ :=
    (baselineAsSelectedFamily G φ edge hRef upper hUpper hR W s axes K).free_region_visit a₀ u
  have hω : (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)).IsNondegenerate :=
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic (RemainingDart edge))).isNondegenerate
  have hOnto : Surjective (fderiv ℝ Ψ (0, a₀)) :=
    surjective_nativeContinuation_fderiv
      (cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge))
      hω K.family a₀ u S hMap Ψ L B hDeriv
      (nativeState_readout_of_coefficients C)
      (nativeParameter_readout_of_coefficients C u hMap B hDeriv) hFredL hW hWne hWcore hVisit
  refine ⟨planes, S, Ψ, L, B, hMap, hZero, hL, hDeriv, ⟨C⟩, hFred, ?_, hOnto⟩
  rwa [hDeriv.fderiv] at hOnto

end Baseline

section Selected

open GraphCoefficients.NativeVertexSupport NativeCylindricalMemberCapAssembly
  NativeCylindricalCommonWeightPicker Unconditional.CylindricalEndData
  Unconditional.CylindricalEndData.Boundary Unconditional.CylindricalAlignedMembers

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : Λ)

/-- The originally selected packet at its already retained weight, in either
comparison direction, has the full universal derivative onto at every
actual native centre.  Its Fredholm tuple is consumed exactly once. -/
theorem selected_nativeContinuation_universal_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
      (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
    (c : Λ)
    {input : HamiltonianChord (retainedData hQ W p s b)
      (movingLowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E))
        (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
        (NativeCylindricalAdmissible.bufferedWindow W) a forward chordFinish)
      (upperBrane edge hR s).support}
    {output : HamiltonianChord (retainedData hQ W p s b)
      (movingLowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E))
        (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
        (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip (K.family.data c)
      (movingLowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E))
        (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
        (NativeCylindricalAdmissible.bufferedWindow W) a forward)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val) :
    ∃ (planes : Bool → ℝ → Submodule ℝ MovingFibre[RemainingDart edge])
      (S : SpatialStripTube MovingModel[RemainingDart edge]
        (M := MovingTarget[RemainingDart edge]) δ planes)
      (Ψ : StripW1p δ planes 4 × Λ → StripLp (E := MovingFibre[RemainingDart edge]) 4)
      (L : StripW1p δ planes 4 →L[ℝ] StripLp (E := MovingFibre[RemainingDart edge]) 4)
      (B : Λ →L[ℝ] StripLp (E := MovingFibre[RemainingDart edge]) 4),
      S.map 0 = u.map ∧ Ψ (0, c) = 0 ∧
      HasFDerivAt (fun x ↦ Ψ (x, c)) L 0 ∧ HasFDerivAt Ψ (L.coprod B) (0, c) ∧
      Nonempty (ContinuationSectionCoefficients (Z := MovingJet[RemainingDart edge])
        S K.family c Ψ L) ∧
      (fderiv ℝ (fun x ↦ Ψ (x, c)) 0).IsFredholm ∧
      Surjective (L.coprod B) ∧ Surjective (fderiv ℝ Ψ (0, c)) := by
  obtain ⟨planes, S, Ψ, L, B, hMap, hZero, hL, hDeriv, hC, hFred⟩ :=
    selected_nativeContinuation_fredholm_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he K c u
  obtain ⟨C⟩ := hC
  have hFredL : L.IsFredholm := by
    rwa [hL.fderiv] at hFred
  obtain ⟨W_u, hW, hWne, hWcore, hVisit⟩ := K.free_region_visit c u
  have hω : (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)).IsNondegenerate :=
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic (RemainingDart edge))).isNondegenerate
  have hOnto : Surjective (fderiv ℝ Ψ (0, c)) :=
    surjective_nativeContinuation_fderiv
      (cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge))
      hω K.family c u S hMap Ψ L B hDeriv
      (nativeState_readout_of_coefficients C)
      (nativeParameter_readout_of_coefficients C u hMap B hDeriv) hFredL hW hWne hWcore hVisit
  refine ⟨planes, S, Ψ, L, B, hMap, hZero, hL, hDeriv, ⟨C⟩, hFred, ?_, hOnto⟩
  rwa [hDeriv.fderiv] at hOnto

end Selected

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
