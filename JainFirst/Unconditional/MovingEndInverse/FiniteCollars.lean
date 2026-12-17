module

public import JainFirst.Unconditional.ContinuationChordEnds.Paper
public import JainFirst.Unconditional.HomotopyEndBreakingPreglue.Main
public import JainFirst.Unconditional.MovingHomotopyLevels.Graph

/-! A finite moving window has genuine complete ends at every retained length. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingEndInverse

open MovingHomotopyLevels

open ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 800000

local notation "R2" => (ℝ × ℝ)

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, R2)

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Unconditional.ContinuationCentralSmallEnergy
  JainFirst.Unconditional.CylindricalEndData.Boundary JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationChordEnds

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

set_option quotPrecheck false
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "RD" => RemainingDart edge
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef Up hUp hR WB s a Aret forward

set_option quotPrecheck false
local notation "Lfix" => cobordismFixedBoundaryLower (WB).outgoingProfile
  (compactSupport edge (originalMovedLower G hRef Up hUp a))
local notation "Lend" => (fun b' : Bool ↦ Lret (if b' then chordFinish else chordStart))
local notation "M" => CobordismFixedBoundaryAmbient (RD → UnitSphere)

open Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationMoving

variable
  (Kfirst : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR (NativeCylindricalAdmissible.bufferedWindow W)
    s a (retainedData hQ W p s b) forward)
  (Ksecond : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR (NativeCylindricalAdmissible.bufferedWindow W)
    s a (retainedData hQ W p s b) (!forward))
  (bfirst bsecond : HilbertParameters) (c : HilbertParameters × HilbertParameters)

local notation "datum" => (fun t ↦ translatedData Kfirst.family Ksecond.family bfirst bsecond t c)
local notation "track" => lowerTrack G edge hRef Up hUp WB a forward
local notation "Lrev" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a (!forward)

variable {T : ℕ → ℝ}


open HomotopyEndBreakingPreglue
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Physical" => originalHeightData hRef Up hUp a

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

set_option quotPrecheck false in
local notation "Lout" => lowerBrane G φ edge (Physical (∅, false))
  (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1))
set_option quotPrecheck false in
local notation "Lin" => lowerBrane G φ edge (Physical (∅, false))
  (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2))

theorem finite_collars (he : edge ∉ s) {t : ℝ} (ht : 0 ≤ t) :
    LimitLevelsComplete (datum t) (track t) (fun _ ↦ Uret)
      Aret Aret (Lret chordStart) Uret (Lret chordStart) Uret := by
  have hω : (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)).IsSymplectic :=
    SmoothTwoForm.IsSymplectic.prod GraphTrace.cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic (RemainingDart edge))
  have hH := retainedData_hamiltonian_zero hQ W s p b
  have hEnd := physicalEnd_of_hQ hQ
  have : (Lout).model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  have : IsManifold (Lout).model ∞ (Lout).carrier := lowerBrane_isManifold G φ edge _ _
  have : (Lin).model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  have : IsManifold (Lin).model ∞ (Lin).carrier := lowerBrane_isManifold G φ edge _ _
  have : (upperBrane edge hR s).model.Boundaryless :=
    inferInstanceAs ((IT).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  have : IsManifold (upperBrane edge hR s).model ∞ (upperBrane edge hR s).carrier :=
    upperBrane_isManifold edge hR s
  let ι := cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge)
  have hι := ι.toContMDiffMap.contMDiff
  have hιe := ι.isSmoothEmbedding_toFun.isEmbedding
  have regOut := cylindricalEdgeOutgoing_endpointRegime G φ edge hRef Up hUp hR WB a hEnd
    (retainedData hQ W p s b) hH s
  have regIn := cylindricalEdgeIncoming_endpointRegime G φ edge hRef Up hUp hR WB a hEnd
    (retainedData hQ W p s b) hH s he
  have cOut := cylindricalLowerBrane_support_isClosed G φ edge (Physical (∅, false))
    (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1))
  have cIn := cylindricalLowerBrane_support_isClosed G φ edge (Physical (∅, false))
    (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2))
  have cUp := cylindricalUpperBrane_support_isClosed edge hR s
  have htD := translatedData_exact_tails Kfirst.family Ksecond.family bfirst bsecond ht c
  have hn := exactOnStripData_mono htD
    (show Iic (-(t+1)) ⊆ Iic (-t) ∪ Ici (t+1) from fun z hz ↦ .inl
      (show z ≤ -t by have : z ≤ -(t+1) := hz; linarith))
  have hp := exactOnStripData_mono htD
    (show Ici (t+1) ⊆ Iic (-t) ∪ Ici (t+1) from subset_union_right)
  have hl := lowerTrack_negative_tail G edge hRef Up hUp WB a forward ht
  have hr := lowerTrack_positive_tail G edge hRef Up hUp WB a forward ht
  have hL : ∀ z ≤ -(t+1), track t (stripParameter z) = Lret chordStart :=
    fun z hz ↦ hl _ (.inr ⟨z,by linarith,rfl⟩)
  have hR' : ∀ z, t+1 ≤ z → track t (stripParameter z) = Lret chordStart :=
    fun z hz ↦ hr _ (.inr ⟨z,hz,rfl⟩)
  have h₀ : track t chordStart = Lret chordStart := hl chordStart (.inl rfl)
  have h₁ : track t chordFinish = Lret chordStart := hr chordFinish (.inl rfl)
  have hB := Kfirst.lower_negative_collar chordStart (.inl rfl)
  intro v hv hEq hlo hup hcpt hfin
  cases forward
  · rw [hB] at h₀ h₁ hL hR' ⊢
    exact exists_continuationStrip_of_limitLevel hω hι hιe _ _ _ regIn regIn
      cIn cUp cIn cUp (t+1) hn hp hL (fun _ _ ↦ rfl) hR' (fun _ _ ↦ rfl)
      h₀ rfl h₁ rfl hv hEq hlo hup hcpt hfin
  rw [hB] at h₀ h₁ hL hR' ⊢
  exact exists_continuationStrip_of_limitLevel hω hι hιe _ _ _ regOut regOut
    cOut cUp cOut cUp (t+1) hn hp hL (fun _ _ ↦ rfl) hR' (fun _ _ ↦ rfl)
    h₀ rfl h₁ rfl hv hEq hlo hup hcpt hfin

end JainFirst.Unconditional.MovingEndInverse
