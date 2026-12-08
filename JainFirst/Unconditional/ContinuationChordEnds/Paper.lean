module

public import JainFirst.Unconditional.ContinuationChordEnds.Families
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityPaper
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactIncoming
public import JainFirst.Unconditional.CylindricalAlignedMembers.Readback
public import JainFirst.Unconditional.Extraction.SmallEnergy.SelectedInterior
public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
import all JainFirst.Pairwise.CylindricalGraphBraneAttachment

/-!
# Completion of the limit levels of every required selected continuation problem

Blueprint action `continuation-maps--central-level-chord-ends`, lane `continuation_chord_ends`.

The required selected continuation problems ("selected fixed continuations") are the nine constructors
of `NativeSelectedContinuationRegularity.PaperContinuation`. `PaperLimitLevelsComplete problem` states,
for EVERY member of the problem's stored family (in particular the selected regular one), that every
smooth finite-energy limit level with compact image closure, with that problem's literal boundary tracks,
converges at both ends to complete chords of that problem's literal end data and is the strip map of a
native `ContinuationStrip` with those chords (`LimitLevelsComplete`). `paperLimitLevelsComplete` proves
it for every problem.

The only data used besides the problem itself are its own parameters (`hQ`, the retained end family
certificate, of which the cylindrical endpoint nondegeneracy is a field, and the window `W`) and the
published ambient embeddings (`sphereProductInclusion`, `cobordismFixedBoundary_fullAmbientInclusion`).
The collars are the exact collars `exact_negative` / `exact_positive` of the stored families (`R = 1`); the
moving tracks use the fields `lower_negative_collar` / `lower_positive_collar` of the selected moving
families.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationChordEnds

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Λ" => JainFirst.Analysis.HilbertParameters
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y" i:max => nativeTraceEndStageBrane hR small edge i
local notation "Physical" => originalHeightData hRef Up hUp a
local notation "Final" => originalFinalData hRef Up hUp a
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "ιₛ" => sphereProductInclusion (Dart E)
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

omit [Fact (R < 1 / 8)] in
/-- The vertex brane support is the vertex constraint. -/
theorem vertexBrane_support_eq : (B₀).support = G.vertexConstraint :=
  range_vertexBraneParam G φ

include hQ in
/-- The cylindrical endpoint certificate at every index, read from the retained end family (the seed
member `Q.data 0 i` is the physical end, both are fields of `EndMembers`). -/
theorem physicalEnd_of_hQ (i : Finset E × Bool) :
    NondegenerateChordEndpoints (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)))
      (I₁ := nativeStageModel i.1)
      (Physical i) (vertexBraneParam G φ) (nativeTraceEndStageParam hR small edge i) := by
  have h := (hQ 0 i).2.2.2.2.2.1
  rw [(hQ 0 i).2.2.2.2.1] at h
  exact h

section Compact

variable {Pm Pp : StripData (sphereProductForm (Dart E))}

/-- One compact constructor, generic in its two end data: fixed tracks on both sides. -/
private theorem compact_levels (K : CompactContinuationFamily Pm Pp) (b : Λ)
    {B0m B1m B0p B1p : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    [B0m.model.Boundaryless] [IsManifold B0m.model ∞ B0m.carrier]
    [B1m.model.Boundaryless] [IsManifold B1m.model ∞ B1m.carrier]
    [B0p.model.Boundaryless] [IsManifold B0p.model ∞ B0p.carrier]
    [B1p.model.Boundaryless] [IsManifold B1p.model ∞ B1p.carrier]
    (hm : EndpointRegime hσ Pm B0m B1m) (hp : EndpointRegime hσ Pp B0p B1p)
    (c0m : IsClosed B0m.support) (c1m : IsClosed B1m.support)
    (c0p : IsClosed B0p.support) (c1p : IsClosed B1p.support) {L₀ L₁ : Set (Dart E → UnitSphere)}
    (h0m : B0m.support = L₀) (h1m : B1m.support = L₁) (h0p : B0p.support = L₀)
    (h1p : B1p.support = L₁) :
    LimitLevelsComplete (K.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) Pm Pp L₀ L₁ L₀ L₁ :=
  limitLevelsComplete_of_collars hσ (sphereProductInclusion_contMDiff (Dart E))
    (JainFirst.Unconditional.Extraction.SmallEnergy.sphereProductInclusion_isEmbedding (Dart E)) _ _ _ hm hp c0m c1m c0p c1p
    (K.family.exact_negative b) (K.family.exact_positive b) h0m h1m h0p h1p
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end Compact

/-! ## Brane instances -/

omit [Fact (R < 1 / 8)] in
theorem vertexBrane_boundaryless : (B₀).model.Boundaryless :=
  inferInstanceAs (ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))).Boundaryless

omit [Fact (R < 1 / 8)] in
theorem vertexBrane_isManifold : IsManifold (B₀).model ∞ (B₀).carrier :=
  (JainFirst.Floer.V4.graphBranes_valid G φ JainFirst.Floer.V2.Label.vertex).1

omit [Fact (R < 1 / 8)] in
theorem stageBrane_boundaryless (s : Finset E) : (nativeStageBrane s).model.Boundaryless := by
  change (nativeStageModel s).Boundaryless
  infer_instance

omit [Fact (R < 1 / 8)] in
theorem stageBrane_isManifold (s : Finset E) :
    IsManifold (nativeStageBrane s).model ∞ (nativeStageBrane s).carrier :=
  (nativeStageBrane_valid s).1

theorem traceBrane_boundaryless (i : Finset E × Bool) : (Y i).model.Boundaryless :=
  inferInstanceAs (nativeStageModel i.1).Boundaryless

theorem traceBrane_isManifold (i : Finset E × Bool) : IsManifold (Y i).model ∞ (Y i).carrier :=
  inferInstanceAs (IsManifold (nativeStageModel i.1) ∞ (NativeStageCarrier i.1))

/-! ## The nine constructors -/

section Problems

variable {ordinaryAxes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}

/-- Constructor `ordinary`: tracks `G.vertexConstraint`, `edgeStage s`. -/
theorem ordinary_levels (Pm Pp : OrdinaryStageFamily G φ ordinaryAxes F aL) (s : Finset E)
    (K : CompactContinuationFamily (Pm.data s) (Pp.data s)) (b : Λ) :
    LimitLevelsComplete (K.family.data b) (fun _ ↦ G.vertexConstraint) (fun _ ↦ edgeStage s)
      (Pm.data s) (Pp.data s) G.vertexConstraint (edgeStage s) G.vertexConstraint (edgeStage s) := by
  have := vertexBrane_boundaryless (G := G) (φ := φ)
  have := vertexBrane_isManifold (G := G) (φ := φ)
  have := stageBrane_boundaryless (E := E) s
  have := stageBrane_isManifold (E := E) s
  exact compact_levels K b (ordinaryStage_endpointRegime G φ Pm s)
    (ordinaryStage_endpointRegime G φ Pp s) (vertexBrane_support_isClosed G φ)
    (stageBrane_support_isClosed s) (vertexBrane_support_isClosed G φ)
    (stageBrane_support_isClosed s) vertexBrane_support_eq (nativeStageBrane_support s)
    vertexBrane_support_eq (nativeStageBrane_support s)

/-- A cylindrical compact end datum with the retained certificate at index `i`. -/
private theorem cylEnd_regime (A : StripData (sphereProductForm (Dart E))) (i : Finset E × Bool)
    (hEnd : NondegenerateChordEndpoints (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)))
      (I₁ := nativeStageModel i.1) A (vertexBraneParam G φ)
      (nativeTraceEndStageParam hR small edge i)) :
    EndpointRegime hσ A B₀ (Y i) :=
  cylindricalCompactEnd_endpointRegime G φ hR small edge A i hEnd

/-- Constructors `compactPhysical` and `selectedCompact` (generic two cylindrical compact ends at the
same index): tracks `G.vertexConstraint`, `(Y i).support`. -/
theorem cylCompact_levels {Pm Pp : StripData (sphereProductForm (Dart E))} (i : Finset E × Bool)
    (hm : NondegenerateChordEndpoints (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)))
      (I₁ := nativeStageModel i.1) Pm (vertexBraneParam G φ)
      (nativeTraceEndStageParam hR small edge i))
    (hp : NondegenerateChordEndpoints (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)))
      (I₁ := nativeStageModel i.1) Pp (vertexBraneParam G φ)
      (nativeTraceEndStageParam hR small edge i))
    (K : CompactContinuationFamily Pm Pp) (b : Λ) :
    LimitLevelsComplete (K.family.data b) (fun _ ↦ G.vertexConstraint) (fun _ ↦ (Y i).support)
      Pm Pp G.vertexConstraint (Y i).support G.vertexConstraint (Y i).support := by
  have := vertexBrane_boundaryless (G := G) (φ := φ)
  have := vertexBrane_isManifold (G := G) (φ := φ)
  have := traceBrane_boundaryless (hR := hR) (edge := edge) i
  have := traceBrane_isManifold (hR := hR) (edge := edge) i
  exact compact_levels K b (cylEnd_regime Pm i hm) (cylEnd_regime Pp i hp)
    (vertexBrane_support_isClosed G φ) (traceEndBrane_support_isClosed hR small edge i)
    (vertexBrane_support_isClosed G φ) (traceEndBrane_support_isClosed hR small edge i)
    vertexBrane_support_eq rfl vertexBrane_support_eq rfl

include φ hQ in
/-- Constructor `compactFinal`: both ends `originalFinalData … i`, tracks
`chordFinalLower (originalHeightData … i) G.vertexConstraint`, `(Y i).support`. -/
theorem compactFinal_levels (i : Finset E × Bool)
    (K : CompactContinuationFamily (Final i) (Final i)) (b : Λ) :
    LimitLevelsComplete (K.family.data b)
      (fun _ ↦ chordFinalLower (Physical i) G.vertexConstraint) (fun _ ↦ (Y i).support)
      (Final i) (Final i) (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support
      (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support := by
  have : (ContinuationWeight.chordFinalLowerBrane (Physical i) B₀).model.Boundaryless :=
    vertexBrane_boundaryless (G := G) (φ := φ)
  have : IsManifold (ContinuationWeight.chordFinalLowerBrane (Physical i) B₀).model ∞
      (ContinuationWeight.chordFinalLowerBrane (Physical i) B₀).carrier :=
    vertexBrane_isManifold (G := G) (φ := φ)
  have := traceBrane_boundaryless (hR := hR) (edge := edge) i
  have := traceBrane_isManifold (hR := hR) (edge := edge) i
  have hnd' : NondegeneratePair (I₀ := (B₀).model) (I₁ := (Y i).model) (Physical i)
      (hσ).isNondegenerate (B₀).embedding (Y i).embedding (chordFlow (Physical i) 0) :=
    nondegeneratePair_chordFlow (Physical i) (hσ).isNondegenerate (B₀).embedding
      (Y i).embedding (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex)
      (nativeTraceEndStageParam_isLagrangianEmbedding hR small edge i)
      (JainFirst.Unconditional.OrdinaryStage.vertexStage_complementary_dimensions G φ i.1).symm
      (physicalEnd_of_hQ hQ i)
  have hreg : EndpointRegime hσ (Final i) (ContinuationWeight.chordFinalLowerBrane (Physical i) B₀)
      (Y i) := finalFrame_endpointRegime hσ (Physical i) B₀ (Y i) hnd'
  have hsupp : (ContinuationWeight.chordFinalLowerBrane (Physical i) B₀).support =
      chordFinalLower (Physical i) G.vertexConstraint := by
    rw [ContinuationWeight.chordFinalLowerBrane_support, vertexBrane_support_eq]
  have hcl := finalFrameLower_support_isClosed hσ (Physical i) B₀ (vertexBrane_support_isClosed G φ)
  exact compact_levels K b hreg hreg hcl (traceEndBrane_support_isClosed hR small edge i) hcl
    (traceEndBrane_support_isClosed hR small edge i) hsupp rfl hsupp rfl

/-- Constructors `ordinaryToIncoming` and `ordinaryToSelectedIncoming`: ordinary member at stage `s` to
a cylindrical compact incoming end at index `(s, false)`; tracks `G.vertexConstraint`,
`(Y (s, false)).support` (equal to `edgeStage s`). -/
theorem ordinaryToCyl_levels (P : OrdinaryStageFamily G φ ordinaryAxes F aL) (s : Finset E)
    {Pp : StripData (sphereProductForm (Dart E))}
    (hp : NondegenerateChordEndpoints (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)))
      (I₁ := nativeStageModel (s, false).1) Pp (vertexBraneParam G φ)
      (nativeTraceEndStageParam hR small edge (s, false)))
    (K : CompactContinuationFamily (P.data s) Pp) (b : Λ) :
    LimitLevelsComplete (K.family.data b) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (Y (s, false)).support) (P.data s) Pp G.vertexConstraint (Y (s, false)).support
      G.vertexConstraint (Y (s, false)).support := by
  have := vertexBrane_boundaryless (G := G) (φ := φ)
  have := vertexBrane_isManifold (G := G) (φ := φ)
  have := stageBrane_boundaryless (E := E) s
  have := stageBrane_isManifold (E := E) s
  have := traceBrane_boundaryless (hR := hR) (edge := edge) (s, false)
  have := traceBrane_isManifold (hR := hR) (edge := edge) (s, false)
  exact compact_levels K b (ordinaryStage_endpointRegime G φ P s) (cylEnd_regime Pp (s, false) hp)
    (vertexBrane_support_isClosed G φ) (stageBrane_support_isClosed s)
    (vertexBrane_support_isClosed G φ) (traceEndBrane_support_isClosed hR small edge (s, false))
    vertexBrane_support_eq
    ((nativeStageBrane_support s).trans
      (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
    vertexBrane_support_eq rfl

/-- Constructors `incomingToOrdinary` and `selectedIncomingToOrdinary`: the reverse direction. -/
theorem cylToOrdinary_levels (P : OrdinaryStageFamily G φ ordinaryAxes F aL) (s : Finset E)
    {Pm : StripData (sphereProductForm (Dart E))}
    (hm : NondegenerateChordEndpoints (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)))
      (I₁ := nativeStageModel (s, false).1) Pm (vertexBraneParam G φ)
      (nativeTraceEndStageParam hR small edge (s, false)))
    (K : CompactContinuationFamily Pm (P.data s)) (b : Λ) :
    LimitLevelsComplete (K.family.data b) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (Y (s, false)).support) Pm (P.data s) G.vertexConstraint (Y (s, false)).support
      G.vertexConstraint (Y (s, false)).support := by
  have := vertexBrane_boundaryless (G := G) (φ := φ)
  have := vertexBrane_isManifold (G := G) (φ := φ)
  have := stageBrane_boundaryless (E := E) s
  have := stageBrane_isManifold (E := E) s
  have := traceBrane_boundaryless (hR := hR) (edge := edge) (s, false)
  have := traceBrane_isManifold (hR := hR) (edge := edge) (s, false)
  exact compact_levels K b (cylEnd_regime Pm (s, false) hm) (ordinaryStage_endpointRegime G φ P s)
    (vertexBrane_support_isClosed G φ) (traceEndBrane_support_isClosed hR small edge (s, false))
    (vertexBrane_support_isClosed G φ) (stageBrane_support_isClosed s)
    vertexBrane_support_eq rfl vertexBrane_support_eq
    ((nativeStageBrane_support s).trans
      (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)

end Problems

/-! ## The selected moving constructor -/

section Moving

local notation "Track" => movingLowerTrack G edge hRef Up hUp WB a
set_option quotPrecheck false in
local notation "Lout" => lowerBrane G φ edge (Physical (∅, false))
  (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1))
set_option quotPrecheck false in
local notation "Lin" => lowerBrane G φ edge (Physical (∅, false))
  (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2))

/-- Constructor `selectedMoving`: the moving-boundary comparison family at the selected cylindrical
member `retainedData hQ W p s b` (zero Hamiltonian, noncompact ambient), at a stage with `edge ∉ s`,
member `c`: tracks `movingLowerTrack … forward` and the fixed `upperBrane s`, end labels the track
values at the two compactified ends. -/
theorem selectedMoving_levels (s : Finset E) (he : edge ∉ s) (p b : Λ) (forward : Bool)
    (K : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hR WB s a
      (retainedData hQ W p s b) forward) (c : Λ) :
    LimitLevelsComplete (K.family.data c) (Track forward)
      (fun _ ↦ (upperBrane edge hR s).support) (retainedData hQ W p s b) (retainedData hQ W p s b)
      (Track forward chordStart) (upperBrane edge hR s).support (Track forward chordFinish)
      (upperBrane edge hR s).support := by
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
  have hneg := K.lower_negative_collar
  have hpos := K.lower_positive_collar
  cases forward with
  | true =>
    exact limitLevelsComplete_of_collars hω hι hιe _ _ _ regOut regIn cOut cUp cIn cUp
      (K.family.exact_negative c) (K.family.exact_positive c)
      (hneg chordStart (Or.inl rfl)).symm rfl (hpos chordFinish (Or.inl rfl)).symm rfl
      (fun c' hc' ↦ (hneg c' hc').trans (hneg chordStart (Or.inl rfl)).symm) (fun _ _ ↦ rfl)
      (fun c' hc' ↦ (hpos c' hc').trans (hpos chordFinish (Or.inl rfl)).symm) (fun _ _ ↦ rfl)
  | false =>
    exact limitLevelsComplete_of_collars hω hι hιe _ _ _ regIn regOut cIn cUp cOut cUp
      (K.family.exact_negative c) (K.family.exact_positive c)
      (hneg chordStart (Or.inl rfl)).symm rfl (hpos chordFinish (Or.inl rfl)).symm rfl
      (fun c' hc' ↦ (hneg c' hc').trans (hneg chordStart (Or.inl rfl)).symm) (fun _ _ ↦ rfl)
      (fun c' hc' ↦ (hpos c' hc').trans (hpos chordFinish (Or.inl rfl)).symm) (fun _ _ ↦ rfl)

end Moving

/-! ## Every required selected problem -/

variable (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
  (aL : Λ)

/-- **The recorded statement for one required selected continuation problem**: at every member of
its stored family (the selected regular member included), every smooth finite-energy limit level with
compact image closure, with the problem's literal tracks, completes at its two chord ends of the
problem's literal end data (`LimitLevelsComplete`). -/
def PaperLimitLevelsComplete (problem : PaperContinuation hQ W ordinaryAxes F aL) : Prop :=
  match problem with
  | .ordinary Pm Pp s Kf => ∀ b, LimitLevelsComplete (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ edgeStage s) (Pm.data s) (Pp.data s) G.vertexConstraint (edgeStage s)
      G.vertexConstraint (edgeStage s)
  | .compactPhysical i Kf => ∀ b, LimitLevelsComplete (Kf.family.data b)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ (Y i).support) (Physical i) (Physical i)
      G.vertexConstraint (Y i).support G.vertexConstraint (Y i).support
  | .compactFinal i Kf => ∀ b, LimitLevelsComplete (Kf.family.data b)
      (fun _ ↦ chordFinalLower (Physical i) G.vertexConstraint) (fun _ ↦ (Y i).support)
      (Final i) (Final i) (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support
      (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support
  | .ordinaryToIncoming P s Kf => ∀ b, LimitLevelsComplete (Kf.family.data b)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ (Y (s, false)).support) (P.data s) (Physical (s, false))
      G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support
  | .incomingToOrdinary P s Kf => ∀ b, LimitLevelsComplete (Kf.family.data b)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ (Y (s, false)).support) (Physical (s, false)) (P.data s)
      G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support
  | .selectedCompact pminus pplus i Kf => ∀ b, LimitLevelsComplete (Kf.family.data b)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ (Y i).support) (Q.data pminus i) (Q.data pplus i)
      G.vertexConstraint (Y i).support G.vertexConstraint (Y i).support
  | .ordinaryToSelectedIncoming P s p Kf => ∀ b, LimitLevelsComplete (Kf.family.data b)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ (Y (s, false)).support) (P.data s) (Q.data p (s, false))
      G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support
  | .selectedIncomingToOrdinary P s p Kf => ∀ b, LimitLevelsComplete (Kf.family.data b)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ (Y (s, false)).support) (Q.data p (s, false)) (P.data s)
      G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support
  | .selectedMoving s _ p b forward Kf => ∀ c, LimitLevelsComplete (Kf.family.data c)
      (movingLowerTrack G edge hRef Up hUp WB a forward) (fun _ ↦ (upperBrane edge hR s).support)
      (retainedData hQ W p s b) (retainedData hQ W p s b)
      (movingLowerTrack G edge hRef Up hUp WB a forward chordStart) (upperBrane edge hR s).support
      (movingLowerTrack G edge hRef Up hUp WB a forward chordFinish) (upperBrane edge hR s).support

/-- **Action `continuation-maps--central-level-chord-ends`, selected fixed continuations.** Every
required selected continuation problem (every constructor of `PaperContinuation`, every member of its
family, hence the selected regular one) completes every smooth finite-energy limit level with compact
image closure at its two chord ends. -/
theorem paperLimitLevelsComplete (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperLimitLevelsComplete hQ W ordinaryAxes F aL problem := by
  cases problem with
  | ordinary Pm Pp s Kf => exact fun b ↦ ordinary_levels Pm Pp s Kf b
  | compactPhysical i Kf =>
      exact fun b ↦ cylCompact_levels i (physicalEnd_of_hQ hQ i) (physicalEnd_of_hQ hQ i) Kf b
  | compactFinal i Kf => exact fun b ↦ compactFinal_levels hQ i Kf b
  | ordinaryToIncoming P s Kf =>
      exact fun b ↦ ordinaryToCyl_levels P s (physicalEnd_of_hQ hQ (s, false)) Kf b
  | incomingToOrdinary P s Kf =>
      exact fun b ↦ cylToOrdinary_levels P s (physicalEnd_of_hQ hQ (s, false)) Kf b
  | selectedCompact pminus pplus i Kf =>
      exact fun b ↦ cylCompact_levels i (hQ pminus i).2.2.2.2.2.1 (hQ pplus i).2.2.2.2.2.1 Kf b
  | ordinaryToSelectedIncoming P s p Kf =>
      exact fun b ↦ ordinaryToCyl_levels P s (hQ p (s, false)).2.2.2.2.2.1 Kf b
  | selectedIncomingToOrdinary P s p Kf =>
      exact fun b ↦ cylToOrdinary_levels P s (hQ p (s, false)).2.2.2.2.2.1 Kf b
  | selectedMoving s he p b forward Kf =>
      exact fun c ↦ selectedMoving_levels hQ W s he p b forward Kf c

end JainFirst.Unconditional.ContinuationChordEnds
