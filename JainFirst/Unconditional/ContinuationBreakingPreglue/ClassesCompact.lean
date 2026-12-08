module

public import JainFirst.Unconditional.ContinuationBreakingPreglue.Main
public import JainFirst.Unconditional.ContinuationBreakingPreglue.EndCoordinates
public import JainFirst.Pairwise.OrdinaryStagePreglue
public import JainFirst.Pairwise.OrdinaryStageBaseEndApplication
public import JainFirst.Pairwise.MixedStageStationaryCharts
public import JainFirst.Pairwise.NativeCylindricalEndsSpectral
public import JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
public import JainFirst.Unconditional.ContinuationData.Interfaces
public import JainFirst.Unconditional.CylindricalEndData.Interfaces
public import JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
import all JainFirst.Pairwise.MixedStageEndWeights
import all JainFirst.NativeInterface.V2.Application

/-!
# The breaking preglue for the compact fixed-boundary continuation problems

Blueprint action `continuation-maps--breaking-preglue` (lane `continuation_breaking_preglue`).

Every `CompactContinuationFamily Pm Pp` (continuation-data classes (0)–(2)) has fixed boundary sets
and exact collars `Iic 0` / `Ici 1` at every member `b`, so the generic theorem applies once
chord-flow coordinates are given at every chord of the two endpoint data
(`compactFamilyBreakingPreglues`). The coordinates are chosen ONCE from the endpoint datum and the
chord, before any strip and neck length:

* `stageCoordinatesOn` / `stageCoordinates`: every chord of every stage `s` of every member of
  `OrdinaryStageFamily`, the protected base stage `s = ∅` included — unconditional, from the
  member's own generic axes (`OrdinaryStagePreglue.selectedChart`) and the base product
  nondegeneracy `OrdinaryStageBase.baseStage_nondegeneratePair`;
* `cylCompactCoordinates`: every chord of a compact cylindrical end datum `A` at index `i` with
  nondegenerate chord endpoints (the published end-data certificate, a field of `EndMembers`);
* `cylFinalCoordinates`: every chord of its exact final-time frame `chordFinalFrameData A`
  (zero Hamiltonian), from the same certificate through `nondegeneratePair_chordFinalFrame`.

The per-constructor statements of the required selected problems are `OrdinaryBreakingPreglues`,
`CompactPhysicalBreakingPreglues`, `CompactFinalBreakingPreglues`, `SelectedCompactBreakingPreglues`
with their theorems; the incoming constructors and the moving one are in later modules.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBreakingPreglue

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000

local notation "Square" => (ChordInterval × ChordInterval)

section Generic

variable {E : Type} [Fintype E]

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "σ" => sphereProductForm (Dart E)
local notation "Λ" => JainFirst.Analysis.HilbertParameters

/-- Every breaking of a member `b` of a compact fixed-boundary continuation family with boundary
sets `L₀`, `L₁` has the retained preglue, in the coordinates `Cm` (negative end `Pm`) and `Cp`
(positive end `Pp`) chosen from the endpoint datum and the matched chord. -/
def CompactFamilyBreakingPreglues {Pm Pp : StripData σ} (K : CompactContinuationFamily Pm Pp)
    (b : Λ) (L₀ L₁ : Set Mₛ) {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
    (Cm : ∀ x : HamiltonianChord Pm L₀ L₁, ChordFlowCoordinates Pm L₀ L₁ x.val Wm)
    (Cp : ∀ x : HamiltonianChord Pp L₀ L₁, ChordFlowCoordinates Pp L₀ L₁ x.val Wp) : Prop :=
  (∀ (input : C(ChordInterval, Mₛ)) (x y : HamiltonianChord Pm L₀ L₁)
    (w : ContinuationStrip (K.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input x.val)
    (u : Strip Pm x y), ∃ R₀ : ℝ, NegativeBreakingPreglueAt (Cm x) w u R₀) ∧
  (∀ (output : C(ChordInterval, Mₛ)) (x y : HamiltonianChord Pp L₀ L₁)
    (w : ContinuationStrip (K.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) x.val output)
    (u : Strip Pp y x), ∃ R₀ : ℝ, PositiveBreakingPreglueAt (Cp x) w u R₀)

/-- The generic theorem for compact fixed-boundary continuation families: every member, both
ends, every matched chord, every `K`-strip and endpoint strip. -/
theorem compactFamilyBreakingPreglues {Pm Pp : StripData σ} (K : CompactContinuationFamily Pm Pp)
    (b : Λ) (L₀ L₁ : Set Mₛ) {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
    (Cm : ∀ x : HamiltonianChord Pm L₀ L₁, ChordFlowCoordinates Pm L₀ L₁ x.val Wm)
    (Cp : ∀ x : HamiltonianChord Pp L₀ L₁, ChordFlowCoordinates Pp L₀ L₁ x.val Wp) :
    CompactFamilyBreakingPreglues K b L₀ L₁ Cm Cp :=
  ⟨fun _ x _ w u ↦ exists_negativeBreakingPreglueAt (Cm x) w u
      (negativeExactCollar_of_fixed (K.family.exact_negative b)),
    fun _ x _ w u ↦ exists_positiveBreakingPreglueAt (Cp x) w u
      (positiveExactCollar_of_fixed (K.family.exact_positive b))⟩

end Generic

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Fₛ" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "Λ" => JainFirst.Analysis.HilbertParameters
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
set_option quotPrecheck false in
local notation "BC" => BoundaryCoordinates (Module.finrank ℝ (B₀).modelSpace)
local notation "IV" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

/-! ## Coordinates at ordinary-stage chords (every stage, base stage included) -/

section Stage

variable {a : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}

/-- Chord-flow coordinates exist at every chord of every stage of every member, the protected base
stage included. The upper set may be presented by any set equal to `edgeStage s`. -/
theorem nonempty_stageCoordinates (P : OrdinaryStageFamily G φ a F aL) (s : Finset E)
    {L₁ : Set Mₛ} (hL₁ : edgeStage s = L₁) (g : HamiltonianChord (P.data s) G.vertexConstraint L₁) :
    Nonempty (ChordFlowCoordinates (P.data s) G.vertexConstraint L₁ g.val Fₛ) := by
  subst hL₁
  by_cases hs : s = ∅
  · subst hs
    obtain ⟨ψ, hx, Q₀, Q₁, hzero, -, h₀, h₁⟩ :=
      exists_normalized_mixedStageChordChart G φ (OrdinaryStageBase.baseStage_nondegeneratePair G φ P) g
    exact ⟨chordFlowCoordinatesOfChart (P.data ∅) (hσ).isNondegenerate g ψ hx hzero Q₀ Q₁ h₀ h₁⟩
  · let c := OrdinaryStagePreglue.selectedChart G φ P hs g
    exact ⟨chordFlowCoordinatesOfChart (P.data s) (hσ).isNondegenerate g c.chart c.center_mem
      c.center_zero c.lowerPlane c.upperPlane c.lower_image c.upper_image⟩

/-- The coordinates chosen once at a stage chord, from the member, the stage and the chord only. -/
def stageCoordinatesOn (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) {L₁ : Set Mₛ}
    (hL₁ : edgeStage s = L₁) (g : HamiltonianChord (P.data s) G.vertexConstraint L₁) :
    ChordFlowCoordinates (P.data s) G.vertexConstraint L₁ g.val Fₛ :=
  Classical.choice (nonempty_stageCoordinates G φ P s hL₁ g)

/-- The coordinates chosen once at a stage chord with its literal upper set `edgeStage s`. -/
def stageCoordinates (P : OrdinaryStageFamily G φ a F aL) (s : Finset E)
    (g : mixedStageChord G (P.data s) s) :
    ChordFlowCoordinates (P.data s) G.vertexConstraint (edgeStage s) g.val Fₛ :=
  stageCoordinatesOn G φ P s rfl g

end Stage

/-! ## Coordinates at compact cylindrical end chords and their final-time frames -/

section CylindricalEnds

variable {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (edge : E)

local notation "Y" i:max => nativeTraceEndStageBrane hR hsmall edge i

/-- The published endpoint certificate of a compact cylindrical end datum gives the actual
nondegenerate pair of the vertex brane and the end brane for the chord flow. -/
theorem cylEnd_nondegeneratePair (A : StripData σ) (i : Finset E × Bool)
    (hEnd : NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) A
      (vertexBraneParam G φ) (nativeTraceEndStageParam hR hsmall edge i)) :
    NondegeneratePair (I₀ := (B₀).model) (I₁ := (Y i).model) A (hσ).isNondegenerate
      (B₀).embedding (Y i).embedding (chordFlow A 0) :=
  nondegeneratePair_chordFlow A (hσ).isNondegenerate (B₀).embedding (Y i).embedding
    (graphLagrangianObligation G φ Floer.V2.Label.vertex)
    (nativeTraceEndStageParam_isLagrangianEmbedding hR hsmall edge i)
    (mixedStage_complementary_dimensions G φ i.1).symm hEnd

/-- Chord-flow coordinates at every chord of a compact cylindrical end datum with nondegenerate
chord endpoints at its index. -/
theorem nonempty_cylCompactCoordinates (A : StripData σ) (i : Finset E × Bool)
    (hEnd : NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) A
      (vertexBraneParam G φ) (nativeTraceEndStageParam hR hsmall edge i))
    (g : HamiltonianChord A G.vertexConstraint (Y i).support) :
    Nonempty (ChordFlowCoordinates A G.vertexConstraint (Y i).support g.val BC) := by
  have : (B₀).model.Boundaryless := inferInstanceAs (IV).Boundaryless
  have : IsManifold (B₀).model ∞ (B₀).carrier := inferInstanceAs (IsManifold IV ∞ (V → TrineLevel))
  have : (Y i).model.Boundaryless := inferInstanceAs (nativeStageModel i.1).Boundaryless
  have : IsManifold (Y i).model ∞ (Y i).carrier :=
    inferInstanceAs (IsManifold (nativeStageModel i.1) ∞ (NativeStageCarrier i.1))
  exact nonempty_chordFlowCoordinates_of_nondegeneratePair A hσ
    (cylEnd_nondegeneratePair G φ hR hsmall edge A i hEnd) (range_vertexBraneParam G φ) rfl g

/-- The coordinates chosen once at a compact cylindrical end chord. -/
def cylCompactCoordinates (A : StripData σ) (i : Finset E × Bool)
    (hEnd : NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) A
      (vertexBraneParam G φ) (nativeTraceEndStageParam hR hsmall edge i))
    (g : HamiltonianChord A G.vertexConstraint (Y i).support) :
    ChordFlowCoordinates A G.vertexConstraint (Y i).support g.val BC :=
  Classical.choice (nonempty_cylCompactCoordinates G φ hR hsmall edge A i hEnd g)

/-- Chord-flow coordinates at every chord of the exact final-time frame of a compact cylindrical
end datum with nondegenerate chord endpoints (zero Hamiltonian, identity flow). -/
theorem nonempty_cylFinalCoordinates (A A' : StripData σ) (hA' : chordFinalFrameData A hσ = A')
    (i : Finset E × Bool)
    (hEnd : NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) A
      (vertexBraneParam G φ) (nativeTraceEndStageParam hR hsmall edge i))
    (g : HamiltonianChord A' (chordFinalLower A G.vertexConstraint) (Y i).support) :
    Nonempty (ChordFlowCoordinates A' (chordFinalLower A G.vertexConstraint) (Y i).support g.val
      (BoundaryCoordinates
        (Module.finrank ℝ (ContinuationWeight.chordFinalLowerBrane A B₀).modelSpace))) := by
  subst hA'
  have : (ContinuationWeight.chordFinalLowerBrane A B₀).model.Boundaryless :=
    inferInstanceAs (IV).Boundaryless
  have : IsManifold (ContinuationWeight.chordFinalLowerBrane A B₀).model ∞
      (ContinuationWeight.chordFinalLowerBrane A B₀).carrier :=
    inferInstanceAs (IsManifold IV ∞ (V → TrineLevel))
  have : (Y i).model.Boundaryless := inferInstanceAs (nativeStageModel i.1).Boundaryless
  have : IsManifold (Y i).model ∞ (Y i).carrier :=
    inferInstanceAs (IsManifold (nativeStageModel i.1) ∞ (NativeStageCarrier i.1))
  have hnd := ContinuationWeight.nondegeneratePair_chordFinalFrame A hσ B₀ (Y i)
    (cylEnd_nondegeneratePair G φ hR hsmall edge A i hEnd)
  have h₀ : range (ContinuationWeight.chordFinalLowerBrane A B₀).embedding =
      chordFinalLower A G.vertexConstraint := by
    have h := ContinuationWeight.chordFinalLowerBrane_support A B₀
    rw [graphBranes_support] at h
    exact h
  exact nonempty_zeroHCoordinates hσ (chordFinalFrameData A hσ) (fun _ _ ↦ rfl) hnd.1 hnd.2.1
    (transverse_of_nondegeneratePair_zero hnd) h₀ rfl g

/-- The coordinates chosen once at a final-time frame chord. -/
def cylFinalCoordinates (A A' : StripData σ) (hA' : chordFinalFrameData A hσ = A')
    (i : Finset E × Bool)
    (hEnd : NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) A
      (vertexBraneParam G φ) (nativeTraceEndStageParam hR hsmall edge i))
    (g : HamiltonianChord A' (chordFinalLower A G.vertexConstraint) (Y i).support) :
    ChordFlowCoordinates A' (chordFinalLower A G.vertexConstraint) (Y i).support g.val
      (BoundaryCoordinates
        (Module.finrank ℝ (ContinuationWeight.chordFinalLowerBrane A B₀).modelSpace)) :=
  Classical.choice (nonempty_cylFinalCoordinates G φ hR hsmall edge A A' hA' i hEnd g)

end CylindricalEnds

/-! ## The required selected compact problems -/

section Problems

/-- Constructor `ordinary`: both ends ordinary-stage members at the same stage `s` (base stage
included), boundary sets `G.vertexConstraint`, `edgeStage s`. -/
def OrdinaryBreakingPreglues {a : D → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : Λ} (Pm Pp : OrdinaryStageFamily G φ a F aL) (s : Finset E)
    (K : CompactContinuationFamily (Pm.data s) (Pp.data s)) (b : Λ) : Prop :=
  CompactFamilyBreakingPreglues (Wm := Fₛ) (Wp := Fₛ) K b G.vertexConstraint (edgeStage s)
    (stageCoordinates G φ Pm s) (stageCoordinates G φ Pp s)

/-- The breaking preglue for every member of an ordinary-stage continuation family. -/
theorem ordinaryBreakingPreglues {a : D → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : Λ}
    (Pm Pp : OrdinaryStageFamily G φ a F aL) (s : Finset E)
    (K : CompactContinuationFamily (Pm.data s) (Pp.data s)) (b : Λ) :
    OrdinaryBreakingPreglues G φ Pm Pp s K b :=
  compactFamilyBreakingPreglues K b _ _ _ _

variable {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool →
    SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)) (aC : Dart E → Vec3)

local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y" i:max => nativeTraceEndStageBrane hR small edge i

/-- Constructor `compactPhysical`: both ends the retained physical cylindrical end
`originalHeightData … i`, boundary sets `G.vertexConstraint`, `(Y i).support`. -/
def CompactPhysicalBreakingPreglues (i : Finset E × Bool)
    (hEnd : NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
      (originalHeightData hRef upper hUpper aC i) (vertexBraneParam G φ)
      (nativeTraceEndStageParam hR small edge i))
    (K : CompactContinuationFamily (originalHeightData hRef upper hUpper aC i)
      (originalHeightData hRef upper hUpper aC i)) (b : Λ) : Prop :=
  CompactFamilyBreakingPreglues (Wm := BC) (Wp := BC) K b G.vertexConstraint (Y i).support
    (cylCompactCoordinates G φ hR small edge _ i hEnd)
    (cylCompactCoordinates G φ hR small edge _ i hEnd)

/-- The breaking preglue for every member of a physical cylindrical compact family. -/
theorem compactPhysicalBreakingPreglues (i : Finset E × Bool)
    (hEnd : NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
      (originalHeightData hRef upper hUpper aC i) (vertexBraneParam G φ)
      (nativeTraceEndStageParam hR small edge i))
    (K : CompactContinuationFamily (originalHeightData hRef upper hUpper aC i)
      (originalHeightData hRef upper hUpper aC i)) (b : Λ) :
    CompactPhysicalBreakingPreglues G φ hR edge hRef upper hUpper aC i hEnd K b :=
  compactFamilyBreakingPreglues K b _ _ _ _

/-- Constructor `compactFinal`: both ends the retained final-time cylindrical end
`originalFinalData … i`, boundary sets `chordFinalLower (originalHeightData … i) G.vertexConstraint`,
`(Y i).support`. -/
def CompactFinalBreakingPreglues (i : Finset E × Bool)
    (hEnd : NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
      (originalHeightData hRef upper hUpper aC i) (vertexBraneParam G φ)
      (nativeTraceEndStageParam hR small edge i))
    (K : CompactContinuationFamily (originalFinalData hRef upper hUpper aC i)
      (originalFinalData hRef upper hUpper aC i)) (b : Λ) : Prop :=
  CompactFamilyBreakingPreglues K b
    (chordFinalLower (originalHeightData hRef upper hUpper aC i) G.vertexConstraint) (Y i).support
    (cylFinalCoordinates G φ hR small edge _ _ rfl i hEnd)
    (cylFinalCoordinates G φ hR small edge _ _ rfl i hEnd)

/-- The breaking preglue for every member of a final-time cylindrical compact family. -/
theorem compactFinalBreakingPreglues (i : Finset E × Bool)
    (hEnd : NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
      (originalHeightData hRef upper hUpper aC i) (vertexBraneParam G φ)
      (nativeTraceEndStageParam hR small edge i))
    (K : CompactContinuationFamily (originalFinalData hRef upper hUpper aC i)
      (originalFinalData hRef upper hUpper aC i)) (b : Λ) :
    CompactFinalBreakingPreglues G φ hR edge hRef upper hUpper aC i hEnd K b :=
  compactFamilyBreakingPreglues K b _ _ _ _

/-- Constructor `selectedCompact`: two members `Q.data pminus i`, `Q.data pplus i` of the same
retained end family, boundary sets `G.vertexConstraint`, `(Y i).support`. The endpoint
certificates are fields of `EndMembers`. -/
def SelectedCompactBreakingPreglues {U : Set Mₛ}
    {Q : Unconditional.CylindricalEndData.EndFamily hRef upper hUpper aC U}
    (hQ : Unconditional.CylindricalEndData.EndMembers G φ edge hRef upper hUpper hR aC U Q)
    (pminus pplus : Λ) (i : Finset E × Bool)
    (K : CompactContinuationFamily (Q.data pminus i) (Q.data pplus i)) (b : Λ) : Prop :=
  CompactFamilyBreakingPreglues (Wm := BC) (Wp := BC) K b G.vertexConstraint (Y i).support
    (cylCompactCoordinates G φ hR small edge _ i (hQ pminus i).2.2.2.2.2.1)
    (cylCompactCoordinates G φ hR small edge _ i (hQ pplus i).2.2.2.2.2.1)

/-- The breaking preglue for every member of a selected compact continuation family. -/
theorem selectedCompactBreakingPreglues {U : Set Mₛ}
    {Q : Unconditional.CylindricalEndData.EndFamily hRef upper hUpper aC U}
    (hQ : Unconditional.CylindricalEndData.EndMembers G φ edge hRef upper hUpper hR aC U Q)
    (pminus pplus : Λ) (i : Finset E × Bool)
    (K : CompactContinuationFamily (Q.data pminus i) (Q.data pplus i)) (b : Λ) :
    SelectedCompactBreakingPreglues G φ hR edge hRef upper hUpper aC hQ pminus pplus i K b :=
  compactFamilyBreakingPreglues K b _ _ _ _

/-- The physical end certificate at the seed parameter of a retained end family: `Q.data 0 i` is
the physical end and its certificate is a field of `EndMembers`. -/
theorem physicalEnd_of_endMembers {U : Set Mₛ}
    {Q : Unconditional.CylindricalEndData.EndFamily hRef upper hUpper aC U}
    (hQ : Unconditional.CylindricalEndData.EndMembers G φ edge hRef upper hUpper hR aC U Q)
    (i : Finset E × Bool) :
    NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
      (originalHeightData hRef upper hUpper aC i) (vertexBraneParam G φ)
      (nativeTraceEndStageParam hR small edge i) := by
  have h := (hQ 0 i).2.2.2.2.2.1
  rw [(hQ 0 i).2.2.2.2.1] at h
  exact h

end Problems

end JainFirst.Unconditional.ContinuationBreakingPreglue
