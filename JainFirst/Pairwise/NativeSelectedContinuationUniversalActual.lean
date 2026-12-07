module

public import JainFirst.Pairwise.NativeSelectedContinuationUniversalReadout
public import JainFirst.Pairwise.NativeSelectedContinuationUniversal
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactIncoming
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactCylindrical
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmBaselineMoving
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmSelectedMoving

/-!
# Universal surjectivity on the original Fredholm continuation charts

Each upgrade keeps one original physical chart's planes, tube, nonlinear
section, state operator and parameter operator together with Fredholmness.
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

The two moving applications retain the original baseline and selected
packet spectra, construct one physical section with its boundary geometry,
and prove Fredholmness and universal surjectivity on that same tuple.
Both comparison directions, all full chord paths, nonlinear boundary
membership, canonical tangent planes and the retained weight remain in
their public conclusions.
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
  Unconditional.ContinuationEndJets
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

local instance {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)] :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)] :
    IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

section MovingSpectra

set_option maxHeartbeats 15000000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)] {a : Dart E → Vec3}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (Up : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUp : ∀ i, (sphereProductForm (Dart E)).Compatible (Up i))
  (W : NativeCylindricalTestWindow hR) (s : Finset E)
  {Datum : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}

private theorem universal_equal_lowerBrane_of_equalProfiles
    (P : StripData (sphereProductForm (Dart E))) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : f = g) :
    lowerBrane G φ edge P hf = lowerBrane G φ edge P hg := by
  subst g
  rfl

/-- The selected spectral realization uses the complete chord map, not the
proof that its endpoints belong to a particular presentation of the branes. -/
private theorem universal_movingSpectra_congr_braneAndChord
    {L₀ L₁ L₀' L₁' : Set MovingTarget[RemainingDart edge]}
    {g : HamiltonianChord Datum L₀ L₁} {g' : HamiltonianChord Datum L₀' L₁'}
    {lo lo' hi hi' : BraneData MovingModel[RemainingDart edge] MovingTarget[RemainingDart edge]} {gap : ℝ}
    (hMap : g.val = g'.val) (hLo : lo = lo') (hHi : hi = hi')
    (hSpec : EndSpectralRealization Datum lo hi (fun _ x ↦ x) g gap) :
    EndSpectralRealization Datum lo' hi' (fun _ x ↦ x) g' gap := by
  unfold EndSpectralRealization at hSpec ⊢
  rw [← hMap, ← hLo, ← hHi]
  exact hSpec

/-- Keep the full original moving geometry while upgrading the same physical
section. The spectral normalization changes only the proofs of chord
membership; the complete chord maps and the given weight stay fixed. -/
private theorem selected_nativeContinuation_universal_withBoundary_of_actualSpectra
    {δ : ℝ} (hZero : ∀ t y, Datum.hamiltonian (t,y) = 0)
    (outgoing : ActualContinuationSpectra (G := G) (φ := φ) (edge := edge) (a := a) (hR := hR) hRef Up hUp s (Datum := Datum)
      (contDiff_cylindricalTestProfile W.H (W.C + 1)) δ)
    (incoming : ActualContinuationSpectra (G := G) (φ := φ) (edge := edge) (a := a) (hR := hR) hRef Up hUp s (Datum := Datum)
      (contDiff_cylindricalTestProfile W.H (-W.C - 2)) δ)
    {forward : Bool} (K : Family G φ edge hRef Up hUp hR W s a Datum forward)
    (c : Λ)
    {input : HamiltonianChord Datum (movingLowerTrack G edge hRef Up hUp W a forward chordFinish)
      (upperBrane edge hR s).support}
    {output : HamiltonianChord Datum (movingLowerTrack G edge hRef Up hUp W a forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip (K.family.data c) (movingLowerTrack G edge hRef Up hUp W a forward)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)
    (hEnd : ContinuationStripFullEndJets u δ) :
    ∃ (planes : Bool → ℝ → Submodule ℝ MovingFibre[RemainingDart edge])
      (S : SpatialStripTube MovingModel[RemainingDart edge]
        (M := MovingTarget[RemainingDart edge]) δ planes)
      (Ψ : StripW1p δ planes 4 × Λ → StripLp (E := MovingFibre[RemainingDart edge]) 4)
      (L : StripW1p δ planes 4 →L[ℝ] StripLp (E := MovingFibre[RemainingDart edge]) 4)
      (B : Λ →L[ℝ] StripLp (E := MovingFibre[RemainingDart edge]) 4),
      let PD := originalHeightData hRef Up hUp a (∅, false)
      S.map 0 = u.map ∧
      (∀ x t, S.map x (chordStart, t) = output.val t ∧
        S.map x (chordFinish, t) = input.val t) ∧
      (∀ x ∈ S.region, ∀ q,
        S.map x (stripParameter q, chordStart) ∈
          movingLowerTrack G edge hRef Up hUp W a forward (stripParameter q) ∧
        S.map x (stripParameter q, chordFinish) ∈ (upperBrane edge hR s).support) ∧
      (∀ x ∈ S.core, ∀ q v, S.frame x (q, 0) v ∈ planes false q ↔
        (lowerBrane G φ edge PD (K.lower_slice_smooth (stripParameter q))).TangentAt
          (stripMap (S.map x) (q, 0)) v) ∧
      (∀ x ∈ S.core, ∀ q v, S.frame x (q, 1) v ∈ planes true q ↔
        (upperBrane edge hR s).TangentAt (stripMap (S.map x) (q, 1)) v) ∧
      ContDiffOn ℝ ∞ Ψ (S.region ×ˢ (univ : Set Λ)) ∧
      Ψ (0, c) = 0 ∧
      HasFDerivAt (fun x ↦ Ψ (x, c)) L 0 ∧ HasFDerivAt Ψ (L.coprod B) (0, c) ∧
      Nonempty (ContinuationSectionCoefficients (Z := MovingJet[RemainingDart edge])
        S K.family c Ψ L) ∧
      (fderiv ℝ (fun x ↦ Ψ (x, c)) 0).IsFredholm ∧
      Surjective (L.coprod B) ∧ Surjective (fderiv ℝ Ψ (0, c)) := by
  let P := originalHeightData hRef Up hUp a (∅, false)
  let σ₀ : ContDiff ℝ ∞ W.outgoingProfile := contDiff_cylindricalTestProfile W.H (W.C + 1)
  let σ₁ : ContDiff ℝ ∞ W.incomingProfile := contDiff_cylindricalTestProfile W.H (-W.C - 2)
  let lo := lowerEmbedding G φ edge P σ₀
  let hi := upperEmbedding edge hR s
  let K₀ := compactSupport edge (originalMovedLower G hRef Up hUp a)
  let lb (t : ChordInterval) := movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane lo) chordStart t
  let ub (t : ChordInterval) := movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane hi) chordFinish t
  let outBrane := lowerBrane G φ edge P σ₀
  let inBrane := lowerBrane G φ edge P σ₁
  let high := upperBrane edge hR s
  have hSymp : (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)).IsSymplectic :=
    SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic (sphereProductForm_isSymplectic (RemainingDart edge))
  have hlo : range lo = cobordismFixedBoundaryLower W.outgoingProfile K₀ := lowerEmbedding_range G φ edge P σ₀
  have hEqL (t : ChordInterval) : lb t = lowerBrane G φ edge P (contDiff_movingProfile_at_boundary W forward t) :=
    gaugeImage_outgoingLower_eq_movingLower G φ edge P W forward σ₀ t
  have hEqH (t : ChordInterval) : ub t = high := gaugeImage_upper_eq_upper edge W forward s t
  have hSuppL (t : ChordInterval) : (lb t).support = movingLowerTrack G edge hRef Up hUp W a forward t := by
    rw [hEqL]
    exact lowerBrane_support G φ edge P (contDiff_movingProfile_at_boundary W forward t)
  have hSuppH (t : ChordInterval) : (ub t).support = range hi := by rw [hEqH]; rfl
  have hLagL (t : ChordInterval) : hSymp.isNondegenerate.IsLagrangianEmbedding (lb t).model (lb t).embedding := by
    rw [hEqL]
    exact lowerBrane_isLagrangian G φ edge P (contDiff_movingProfile_at_boundary W forward t)
  have hLagH (t : ChordInterval) : hSymp.isNondegenerate.IsLagrangianEmbedding (ub t).model (ub t).embedding := by
    rw [hEqH]
    exact upperBrane_isLagrangian edge hR s
  let input' : HamiltonianChord Datum (lb chordFinish).support (ub chordFinish).support :=
    ⟨input.val, (hSuppL chordFinish).symm ▸ input.property.1,
      (congrArg BraneData.support (hEqH chordFinish)).symm ▸ input.property.2.1, input.property.2.2⟩
  let output' : HamiltonianChord Datum (lb chordStart).support (ub chordStart).support :=
    ⟨output.val, (hSuppL chordStart).symm ▸ output.property.1,
      (congrArg BraneData.support (hEqH chordStart)).symm ▸ output.property.2.1, output.property.2.2⟩
  have hStartProfile : NativeCylindricalSelectedComparison.movingProfile W forward chordStart =
      if forward then W.outgoingProfile else W.incomingProfile := by
    rw [NativeCylindricalSelectedComparison.movingProfile,NativeCylindricalSelectedComparison.movingBoundaryClock_chordStart]
    cases forward <;> funext x <;> simp [PlanarGraphContinuation.height]
  have hFinishProfile : NativeCylindricalSelectedComparison.movingProfile W forward chordFinish =
      if forward then W.incomingProfile else W.outgoingProfile := by
    rw [NativeCylindricalSelectedComparison.movingProfile,NativeCylindricalSelectedComparison.movingBoundaryClock_chordFinish]
    cases forward <;> funext x <;> simp [PlanarGraphContinuation.height]
  have hRetained₀ : ∃ gap, AdmissibleWeight δ gap ∧
      EndSpectralRealization Datum (lb chordStart) (ub chordStart) (fun _ x ↦ x) output' gap := by
    cases forward
    · have h : lb chordStart = inBrane := (hEqL chordStart).trans
        (universal_equal_lowerBrane_of_equalProfiles P (contDiff_movingProfile_at_boundary W false chordStart) σ₁ hStartProfile)
      let g : HamiltonianChord Datum inBrane.support high.support :=
        ⟨output'.val, (congrArg BraneData.support h) ▸ output'.property.1,
          (congrArg BraneData.support (hEqH chordStart)) ▸ output'.property.2.1, output'.property.2.2⟩
      obtain ⟨gap,hGap,hSpec⟩ := incoming g
      exact ⟨gap,hGap,universal_movingSpectra_congr_braneAndChord rfl h.symm (hEqH chordStart).symm hSpec⟩
    · have h : lb chordStart = outBrane := (hEqL chordStart).trans
        (universal_equal_lowerBrane_of_equalProfiles P (contDiff_movingProfile_at_boundary W true chordStart) σ₀ hStartProfile)
      let g : HamiltonianChord Datum outBrane.support high.support :=
        ⟨output'.val, (congrArg BraneData.support h) ▸ output'.property.1,
          (congrArg BraneData.support (hEqH chordStart)) ▸ output'.property.2.1, output'.property.2.2⟩
      obtain ⟨gap,hGap,hSpec⟩ := outgoing g
      exact ⟨gap,hGap,universal_movingSpectra_congr_braneAndChord rfl h.symm (hEqH chordStart).symm hSpec⟩
  have hRetained₁ : ∃ gap, AdmissibleWeight δ gap ∧
      EndSpectralRealization Datum (lb chordFinish) (ub chordFinish) (fun _ x ↦ x) input' gap := by
    cases forward
    · have h : lb chordFinish = outBrane := (hEqL chordFinish).trans
        (universal_equal_lowerBrane_of_equalProfiles P (contDiff_movingProfile_at_boundary W false chordFinish) σ₀ hFinishProfile)
      let g : HamiltonianChord Datum outBrane.support high.support :=
        ⟨input'.val, (congrArg BraneData.support h) ▸ input'.property.1,
          (congrArg BraneData.support (hEqH chordFinish)) ▸ input'.property.2.1, input'.property.2.2⟩
      obtain ⟨gap,hGap,hSpec⟩ := outgoing g
      exact ⟨gap,hGap,universal_movingSpectra_congr_braneAndChord rfl h.symm (hEqH chordFinish).symm hSpec⟩
    · have h : lb chordFinish = inBrane := (hEqL chordFinish).trans
        (universal_equal_lowerBrane_of_equalProfiles P (contDiff_movingProfile_at_boundary W true chordFinish) σ₁ hFinishProfile)
      let g : HamiltonianChord Datum inBrane.support high.support :=
        ⟨input'.val, (congrArg BraneData.support h) ▸ input'.property.1,
          (congrArg BraneData.support (hEqH chordFinish)) ▸ input'.property.2.1, input'.property.2.2⟩
      obtain ⟨gap,hGap,hSpec⟩ := incoming g
      exact ⟨gap,hGap,universal_movingSpectra_congr_braneAndChord rfl h.symm (hEqH chordFinish).symm hSpec⟩
  obtain ⟨_,hδ₀,hSpec₀⟩ := hRetained₀
  obtain ⟨_,hδ₁,hSpec₁⟩ := hRetained₁
  obtain ⟨planes, S, Ψ, L, B, hMap, hEnds, hSides, hSide₀, hSide₁,
      hSmooth, hSectionZero, hL, hDeriv, _, _, _, _, F, T, clock, Raw, hv₀, hv₁,
      C, hPlanes, hTube, hRadius, hFrame, hS, hSR, hComp, hc, hbg, hRead, hRotation⟩ :=
    exists_planarGauge_nativeContinuationSection_withGeometry W forward
      lo hi K₀ hlo hSymp.isNondegenerate K.family c u hδ₁.1.le hEnd
  have hFredL : L.IsFredholm :=
    actualMovingRetainedChart_isFredholm W forward hSymp K.family c lo hi K₀ hlo
      hSuppL hSuppH hLagL hLagH hZero hZero input' output' u hδ₁ hδ₀ hSpec₁ hSpec₀
      hEnd S C F T hRotation clock hc hSides hSide₀ hSide₁ hv₀ hv₁ hPlanes hbg hRead
  obtain ⟨W_u, hW, hWne, hWcore, hVisit⟩ := K.free_region_visit c u
  have hOnto : Surjective (fderiv ℝ Ψ (0, c)) :=
    surjective_nativeContinuation_fderiv
      (cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge))
      hSymp.isNondegenerate K.family c u S hMap Ψ L B hDeriv
      (nativeState_readout_of_coefficients C)
      (nativeParameter_readout_of_coefficients C u hMap B hDeriv)
      hFredL hW hWne hWcore hVisit
  refine ⟨planes, S, Ψ, L, B, hMap, hEnds, hSides, ?_, ?_, hSmooth,
    hSectionZero, hL, hDeriv, ⟨C⟩, ?_, ?_, hOnto⟩
  · intro x hx q v
    rw [← gaugeImage_outgoingLower_eq_movingLower G φ edge P W forward σ₀ (stripParameter q)]
    exact hSide₀ x hx q v
  · intro x hx q v
    rw [← gaugeImage_upper_eq_upper edge W forward s (stripParameter q)]
    exact hSide₁ x hx q v
  · rw [hL.fderiv]
    exact hFredL
  · rwa [hDeriv.fderiv] at hOnto

end MovingSpectra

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

/-- Both baseline directions retain the full ends, moving-boundary membership
and canonical tangent planes of the same physical chart on which Fredholmness
and universal surjectivity are proved. The family and weight are unchanged. -/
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
      let PD := originalHeightData hRef upper hUpper axes (∅, false)
      S.map 0 = u.map ∧
      (∀ x t, S.map x (chordStart, t) = output.val t ∧
        S.map x (chordFinish, t) = input.val t) ∧
      (∀ x ∈ S.region, ∀ q,
        S.map x (stripParameter q, chordStart) ∈
          movingLowerTrack G edge hRef upper hUpper W axes forward (stripParameter q) ∧
        S.map x (stripParameter q, chordFinish) ∈ (upperBrane edge hR s).support) ∧
      (∀ x ∈ S.core, ∀ q v, S.frame x (q, 0) v ∈ planes false q ↔
        (lowerBrane G φ edge PD (K.lower_slice_smooth (stripParameter q))).TangentAt
          (stripMap (S.map x) (q, 0)) v) ∧
      (∀ x ∈ S.core, ∀ q v, S.frame x (q, 1) v ∈ planes true q ↔
        (upperBrane edge hR s).TangentAt (stripMap (S.map x) (q, 1)) v) ∧
      ContDiffOn ℝ ∞ Ψ (S.region ×ˢ (univ : Set Λ)) ∧
      Ψ (0, a₀) = 0 ∧
      HasFDerivAt (fun x ↦ Ψ (x, a₀)) L 0 ∧ HasFDerivAt Ψ (L.coprod B) (0, a₀) ∧
      Nonempty (ContinuationSectionCoefficients (Z := MovingJet[RemainingDart edge])
        S K.family a₀ Ψ L) ∧
      (fderiv ℝ (fun x ↦ Ψ (x, a₀)) 0).IsFredholm ∧
      Surjective (L.coprod B) ∧ Surjective (fderiv ℝ Ψ (0, a₀)) := by
  have hEdge := hw.2.2.2.2
  have hEnd := cylindricalMovingContinuationEndJets G φ edge hRef upper hUpper hR W axes
    hEdge s he forward K a₀ u
  obtain ⟨_, hOut, hIn⟩ := hEdge
  exact selected_nativeContinuation_universal_withBoundary_of_actualSpectra hRef upper hUpper W s
    (actualSharedData_hamiltonian edge hRef upper hUpper s axes (R * horizontalTraceRotation.im))
    (hOut s).2.1 (hIn s he).2.1
    (baselineAsSelectedFamily G φ edge hRef upper hUpper hR W s axes K) a₀ u hEnd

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
actual native centre. Its full moving-boundary geometry and section smoothness
are retained in that same Fredholm and universally surjective tuple. -/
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
      let PD := originalHeightData (Native.Slice.Block.productStructure_compatible (Dart E))
        (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a (∅, false)
      S.map 0 = u.map ∧
      (∀ x t, S.map x (chordStart, t) = output.val t ∧
        S.map x (chordFinish, t) = input.val t) ∧
      (∀ x ∈ S.region, ∀ q,
        S.map x (stripParameter q, chordStart) ∈
          movingLowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E))
            (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
            (NativeCylindricalAdmissible.bufferedWindow W) a forward (stripParameter q) ∧
        S.map x (stripParameter q, chordFinish) ∈ (upperBrane edge hR s).support) ∧
      (∀ x ∈ S.core, ∀ q v, S.frame x (q, 0) v ∈ planes false q ↔
        (lowerBrane G φ edge PD (K.lower_slice_smooth (stripParameter q))).TangentAt
          (stripMap (S.map x) (q, 0)) v) ∧
      (∀ x ∈ S.core, ∀ q v, S.frame x (q, 1) v ∈ planes true q ↔
        (upperBrane edge hR s).TangentAt (stripMap (S.map x) (q, 1)) v) ∧
      ContDiffOn ℝ ∞ Ψ (S.region ×ˢ (univ : Set Λ)) ∧
      Ψ (0, c) = 0 ∧
      HasFDerivAt (fun x ↦ Ψ (x, c)) L 0 ∧ HasFDerivAt Ψ (L.coprod B) (0, c) ∧
      Nonempty (ContinuationSectionCoefficients (Z := MovingJet[RemainingDart edge])
        S K.family c Ψ L) ∧
      (fderiv ℝ (fun x ↦ Ψ (x, c)) 0).IsFredholm ∧
      Surjective (L.coprod B) ∧ Surjective (fderiv ℝ Ψ (0, c)) := by
  obtain ⟨_, _, _, _, _, hOutgoing, hIncoming, _, _, _, _⟩ := hWeight
  have hEnd := selectedContinuation_fullEndJets_of_retainedRates hQ W s p b
    (hOutgoing s) (hIncoming s he) K c u
  exact selected_nativeContinuation_universal_withBoundary_of_actualSpectra
    (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
    (NativeCylindricalAdmissible.bufferedWindow W) s
    (retainedData_hamiltonian_zero hQ W s p b)
    (fun g ↦ ((hOutgoing s) p b g).1) (fun g ↦ ((hIncoming s he) p b g).1) K c u hEnd

end Selected

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
