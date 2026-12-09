module

public import JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonInterfaces
public import JainFirst.Pairwise.NativeSelectedContinuationSectionSelectedTangents

/-! Expose only the signed endpoint data of the original selected cylindrical
packet. The two endpoint chords are recast along equal original gauge-image
branes without changing their paths or the admissible spectral gaps. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 GraphTrace
  CylindricalGraphBraneAttachment NativeCylindricalOriginalEnds NativeCylindricalReindex
  NativeCylindricalGraph GraphCoefficients.NativeVertexSupport
  NativeCylindricalCommonWeightPicker NativeCylindricalMemberCapAssembly
  Unconditional.ContinuationData Unconditional.CylindricalEndData
  Unconditional.CylindricalEndData.Boundary Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow

local instance selectedSignedSpectraTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance selectedSignedSpectraTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

/-- The two signed endpoint spectra for the given original one-way family
member. The whole negative path is the supplied output and the whole positive
path the supplied input. Both gaps remain admissible at the original weight;
the branes are the literal endpoint gauge images in the original moving chart. -/
theorem exists_selectedMoving_signedSpectra_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR (WB W) s a
      (retainedData hQ W p s b) forward)
    (c : HilbertParameters)
    {input : HamiltonianChord (retainedData hQ W p s b)
      (movingLowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E))
        (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) (WB W) a forward chordFinish)
      (upperBrane edge hR s).support}
    {output : HamiltonianChord (retainedData hQ W p s b)
      (movingLowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E))
        (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) (WB W) a forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip (K.family.data c)
      (movingLowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E))
        (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) (WB W) a forward)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val) :
    let P := originalHeightData (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a (∅, false)
    let σ₀ : ContDiff ℝ ∞ (WB W).outgoingProfile := contDiff_cylindricalTestProfile (WB W).H ((WB W).C + 1)
    let lo := lowerEmbedding G φ edge P σ₀
    let hi := upperEmbedding edge hR s
    let B (d j : Bool) : BraneData (ModelWithCorners.prod
        (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
        (sphereProductModel (RemainingDart edge)))
      (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)) := if j = true then
      (cobordismFixedBoundary_embeddingBrane hi).continuationGaugeImage
        (planarGaugeDiffeomorph (WB W) (taperedGaugeClock forward (ite (d = true) chordFinish chordStart, chordFinish)))
      else
        (cobordismFixedBoundary_embeddingBrane lo).continuationGaugeImage
          (planarGaugeDiffeomorph (WB W)
            (taperedGaugeClock forward (ite (d = true) chordFinish chordStart, chordStart)))
    ∃ g : ∀ d : Bool,
        HamiltonianChord (retainedData hQ W p s b) (B d false).support (B d true).support,
      (g false).val = output.val ∧ (g true).val = input.val ∧
      (∀ d t, u.map (ite (d = true) chordFinish chordStart,t) = (g d).val t) ∧
      ∃ gap : Bool → ℝ, (∀ d, AdmissibleWeight δ (gap d)) ∧
        ∀ d, EndSpectralRealization (retainedData hQ W p s b) (B d false) (B d true) (fun _ x ↦ x) (g d) (gap d) := by
  intro P σ₀ lo hi B
  obtain ⟨_,_,_,_,_,hOutgoing,hIncoming,_,_,_,_⟩ := hWeight
  let σ₁ : ContDiff ℝ ∞ (WB W).incomingProfile :=
    contDiff_cylindricalTestProfile (WB W).H (-(WB W).C - 2)
  have hLo (d : Bool) : B d false = lowerBrane G φ edge P
      (contDiff_movingProfile_at_boundary (WB W) forward (ite (d = true) chordFinish chordStart)) :=
    gaugeImage_outgoingLower_eq_movingLower G φ edge P (WB W) forward σ₀ (ite (d = true) chordFinish chordStart)
  have hHi (d : Bool) : B d true = upperBrane edge hR s :=
    gaugeImage_upper_eq_upper edge (WB W) forward s (ite (d = true) chordFinish chordStart)
  have hLSupp (d : Bool) : (B d false).support =
      movingLowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E))
        (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) (WB W) a forward
        (ite (d = true) chordFinish chordStart) := by
    rw [hLo]
    exact lowerBrane_support G φ edge P
      (contDiff_movingProfile_at_boundary (WB W) forward (ite (d = true) chordFinish chordStart))
  have hUSupp (d : Bool) : (B d true).support = (upperBrane edge hR s).support :=
    congrArg BraneData.support (hHi d)
  let g : ∀ d : Bool,
      HamiltonianChord (retainedData hQ W p s b) (B d false).support (B d true).support := by
    intro d
    cases d
    · exact ⟨output.val,
        Eq.mp (congrArg (fun L : Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)) ↦
          output.val chordStart ∈ L) (hLSupp false).symm)
          output.property.1,
        Eq.mp (congrArg (fun L : Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)) ↦
          output.val chordFinish ∈ L) (hUSupp false).symm)
          output.property.2.1, output.property.2.2⟩
    · exact ⟨input.val,
        Eq.mp (congrArg (fun L : Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)) ↦
          input.val chordStart ∈ L) (hLSupp true).symm)
          input.property.1,
        Eq.mp (congrArg (fun L : Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)) ↦
          input.val chordFinish ∈ L) (hUSupp true).symm)
          input.property.2.1, input.property.2.2⟩
  have hAt (d : Bool) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
      (hProfile : NativeCylindricalSelectedComparison.movingProfile (WB W) forward
        (ite (d = true) chordFinish chordStart) = f)
      (hNative : EdgeMemberSpectralRateWeight hQ W s hf δ) :
      ∃ gap, AdmissibleWeight δ gap ∧
        EndSpectralRealization (retainedData hQ W p s b) (B d false) (B d true) (fun _ x ↦ x) (g d) gap := by
    have hLower : B d false = lowerBrane G φ edge P hf := (hLo d).trans (by
      subst f
      rfl)
    let g' : HamiltonianChord (retainedData hQ W p s b) (lowerBrane G φ edge P hf).support
        (upperBrane edge hR s).support :=
      ⟨(g d).val,
        Eq.mp (congrArg (fun L : Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)) ↦
          (g d).val chordStart ∈ L)
          (congrArg BraneData.support hLower)) (g d).property.1,
        Eq.mp (congrArg (fun L : Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)) ↦
          (g d).val chordFinish ∈ L) (hUSupp d))
          (g d).property.2.1, (g d).property.2.2⟩
    obtain ⟨gap,hδ,hSpectra⟩ := (hNative p b g').1
    let X := CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)
    let IX := ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel (RemainingDart edge))
    have hTransfer {S₀ S₁ S₀' S₁' : Set X}
        {before : HamiltonianChord (retainedData hQ W p s b) S₀ S₁}
        {after : HamiltonianChord (retainedData hQ W p s b) S₀' S₁'}
        {lo₀ hi₀ lo₁ hi₁ : BraneData IX X}
        (hMap : before.val = after.val) (hLoEq : lo₀ = lo₁) (hHiEq : hi₀ = hi₁)
        (hSpec : EndSpectralRealization (retainedData hQ W p s b) lo₀ hi₀
          (fun _ x ↦ x) before gap) :
        EndSpectralRealization (retainedData hQ W p s b) lo₁ hi₁ (fun _ x ↦ x) after gap := by
      unfold EndSpectralRealization at hSpec ⊢
      rw [← hMap, ← hLoEq, ← hHiEq]
      exact hSpec
    exact ⟨gap,hδ,hTransfer (before := g') (after := g d) rfl hLower.symm (hHi d).symm hSpectra⟩
  have hStart : NativeCylindricalSelectedComparison.movingProfile (WB W) forward chordStart =
      if forward then (WB W).outgoingProfile else (WB W).incomingProfile := by
    rw [NativeCylindricalSelectedComparison.movingProfile,
      NativeCylindricalSelectedComparison.movingBoundaryClock_chordStart]
    cases forward <;> funext x <;> simp [PlanarGraphContinuation.height]
  have hFinish : NativeCylindricalSelectedComparison.movingProfile (WB W) forward chordFinish =
      if forward then (WB W).incomingProfile else (WB W).outgoingProfile := by
    rw [NativeCylindricalSelectedComparison.movingProfile,
      NativeCylindricalSelectedComparison.movingBoundaryClock_chordFinish]
    cases forward <;> funext x <;> simp [PlanarGraphContinuation.height]
  have hBoth (d : Bool) : ∃ gap, AdmissibleWeight δ gap ∧
      EndSpectralRealization (retainedData hQ W p s b) (B d false) (B d true) (fun _ x ↦ x) (g d) gap := by
    cases d
    · by_cases hp : forward = true
      · exact hAt false σ₀ (by simpa [hp] using hStart) (hOutgoing s)
      · exact hAt false σ₁ (by simpa [hp] using hStart) (hIncoming s he)
    · by_cases hp : forward = true
      · exact hAt true σ₁ (by simpa [hp] using hFinish) (hIncoming s he)
      · exact hAt true σ₀ (by simpa [hp] using hFinish) (hOutgoing s)
  choose gap hAdmiss hSpectra using hBoth
  have hChord (d : Bool) (t : ChordInterval) :
      u.map (ite (d = true) chordFinish chordStart,t) = (g d).val t := by
    cases d
    · exact u.atOutput t
    · exact u.atInput t
  exact ⟨g,rfl,rfl,hChord,gap,hAdmiss,hSpectra⟩

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_selectedMoving_signedSpectra_of_originalPacketWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_selectedMoving_signedSpectra_of_originalPacketWeight

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
