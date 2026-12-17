module

public import JainFirst.Unconditional.CylindricalRegularity.Cross.JointSection
public import JainFirst.Unconditional.CylindricalRegularity.Cross.Classification
public import JainFirst.Unconditional.CylindricalRegularity.Cross.Atlas
public import JainFirst.Pairwise.CobordismFixedBoundaryFullAmbientNorm
public import JainFirst.Pairwise.CobordismFixedBoundaryRecoveredRegularityLabels
public import JainFirst.Pairwise.CobordismFixedBoundaryOrderedEndRegularityCover
import JainFirst.Analysis.SeparableHilbertParameters

/-!
# X3: Sard–Smale on the retained family for the cross strips — `CrossActualRegularity`

Agent `crx` (5 Dec 2026), package X3 of `research/agents/cyl_regularity/survey/PLAN.md`; the frozen statement
`CrossActualRegularity` of `CylindricalRegularity/Interfaces.lean:298`, proved with no extra hypothesis.

Port of `exists_mixedStage_nativeIncoming_denseCrossRegularParameters`
(`MixedStageNativeIncomingFixedParameterRegularity.lean:77`) to the **retained** family `Fam s` (that theorem
constructs its own family and is not used):

* `incoming_cross_residual`: at a proper stage, one bound `η > 0` (the window of the atlas X2, chosen before the
  parameter); for every `0 < δ < η`, residually many parameters `b` make every cross strip of
  `(Fam s).data b` (incoming profile) regular in a realized native chart. Strata: ordered pairs of baseline
  chords (finite, `selectedHeight_incoming_finite`; members' chords through `Family.chordEquiv`). Local bad sets:
  the physical sections X2, the joint section X1 at margin `1`, and
  `exists_cobordismFixedBoundary_recoveredNativeRegularity_of_jointSection_labels`. Global:
  `exists_cobordismFixedBoundary_denseRegularParameters_of_orderedEndCovers`, and a dense Gδ is residual.
* `crossActualRegularity`: the cap is the minimum of the per-stage bounds over the finitely many proper stages; the
  outgoing profile has no cross strip (X4, `outgoing_samePlanarEnd`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Cross

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAdmissible JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 195000

local instance crossMainExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- One stratum of the Sard–Smale cover: a parameter, a strip of that member between chords starting at the two
prescribed points, with the cross-incoming heights. -/
private structure CrossStratum {D : Type} [Fintype D] {L₀ L₁ : Set (Target D)}
    (family : HilbertParameters → StripData (form D)) (endpoints : Target D × Target D) (height : ℝ) where
  param : HilbertParameters
  left : HamiltonianChord (family param) L₀ L₁
  right : HamiltonianChord (family param) L₀ L₁
  strip : Strip (family param) left right
  left_eq : left.val chordStart = endpoints.1
  right_eq : right.val chordStart = endpoints.2
  cross : ((left.val chordStart).1.1.im = 0 ∧ (right.val chordStart).1.1.im = height) ∨
    ((right.val chordStart).1.1.im = 0 ∧ (left.val chordStart).1.1.im = height)

local notation "mid" => stripTransportMidpoint

section Generic

variable {D : Type} [Fintype D] {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  {base : StripData (form D)} (hBase : ∀ t x, base.hamiltonian (t, x) = 0)
  (F : Family D (bufferedWindow W) base)
  {P' : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))} {rest : Set (D → UnitSphere)}

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Model D) ∞ N₀ (Target D)) (j₁ : SmoothEmbedding I₁ (Model D) ∞ N₁ (Target D))
  (hRange₀ : range j₀ = cobordismFixedBoundaryLower (bufferedWindow W).incomingProfile P')
  (hRange₁ : range j₁ = cobordismFixedBoundaryUpper hR rest)

include hBase in
/-- **X3, generic form.** Let `F` be an admissible family over a zero-Hamiltonian baseline on the buffered
window, with literal boundary embeddings `j₀, j₁` of the incoming lower graph and the upper trace, finitely many
baseline incoming chords, and a physical-section atlas (X2) in one window `(r, η)` for every strip of every
member. Then for every weight `0 < δ < η`, residually many parameters `b` make every cross strip of `F.data b`
regular in a realized native chart. -/
theorem residual_cross_of_atlas
    [hChords : Finite (HamiltonianChord base (cobordismFixedBoundaryLower (bufferedWindow W).incomingProfile P')
      (cobordismFixedBoundaryUpper hR rest))]
    {r η : ℝ} (hr : 0 < r) (hηr : η ≤ r)
    (hSec : ∀ (k : HilbertParameters)
      {input output : HamiltonianChord (F.data k)
        (cobordismFixedBoundaryLower (bufferedWindow W).incomingProfile P')
        (cobordismFixedBoundaryUpper hR rest)}
      (u : Strip (F.data k) input output),
      Nonempty (MixedStageCobordismFamilyPhysicalSections D j₀ j₁ u
        (fun t ↦ mixedStageCobordismRelative_mem_range_of_eq j₀ hRange₀ (u.atLower t))
        (fun t ↦ mixedStageCobordismRelative_mem_range_of_eq j₁ hRange₁ (u.atUpper t)) r η))
    {δ : ℝ} (hδ : 0 < δ) (hδη : δ < η) :
    ∀ᶠ b in residual HilbertParameters,
      ∀ {input output : HamiltonianChord (F.data b)
          (cobordismFixedBoundaryLower (bufferedWindow W).incomingProfile P')
          (cobordismFixedBoundaryUpper hR rest)}
        (u : Strip (F.data b) input output), StripClass.cross.mem u →
        ActualStripStateRegular (cobordismFixedBoundary_embeddingBrane j₀)
          (cobordismFixedBoundary_embeddingBrane j₁) δ u := by
  classical
  let _ : SecondCountableTopology HilbertParameters := secondCountableTopology_hilbertParameters
  have hZero (k : HilbertParameters) (t : ℝ) (x : Target D) : (F.data k).hamiltonian (t, x) = 0 := by
    rw [F.sameHamiltonian k]
    exact hBase t x
  let C₀ := HamiltonianChord base (cobordismFixedBoundaryLower (bufferedWindow W).incomingProfile P')
    (cobordismFixedBoundaryUpper hR rest)
  let ht : ℝ := 8 * R * horizontalTraceRotation.im
  let X (d : C₀ × C₀) := CrossStratum
    (L₀ := cobordismFixedBoundaryLower (bufferedWindow W).incomingProfile P')
    (L₁ := cobordismFixedBoundaryUpper hR rest)
    F.data (d.1.val chordStart, d.2.val chordStart) ht
  let ends (d : C₀ × C₀) (out : Bool) : Target D :=
    if out then d.2.val chordStart else d.1.val chordStart
  let Reg (d : C₀ × C₀) (z : X d) : Prop := ActualStripStateRegular
    (cobordismFixedBoundary_embeddingBrane j₀) (cobordismFixedBoundary_embeddingBrane j₁) δ z.strip
  have hEndJ (d : C₀ × C₀) (z : X d) (out : Bool) :
      CobordismFixedBoundaryEndReadoutJets (Model D) (stripMap z.strip.map) (ends d out) out r := by
    obtain ⟨Γ⟩ := hSec z.param z.strip
    cases out
    · have he : z.strip.map (chordFinish, mid) = d.1.val chordStart :=
        (z.strip.atInput mid).trans
          ((JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian (F.data z.param)
            (hZero z.param) z.left mid).trans z.left_eq)
      change CobordismFixedBoundaryEndReadoutJets (Model D) (stripMap z.strip.map)
        (d.1.val chordStart) false r
      exact Eq.mp (congrArg (fun x : Target D ↦
        CobordismFixedBoundaryEndReadoutJets (Model D) (stripMap z.strip.map) x false r) he)
        (Γ.endReadouts true)
    · have he : z.strip.map (chordStart, mid) = d.2.val chordStart :=
        (z.strip.atOutput mid).trans
          ((JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian (F.data z.param)
            (hZero z.param) z.right mid).trans z.right_eq)
      change CobordismFixedBoundaryEndReadoutJets (Model D) (stripMap z.strip.map)
        (d.2.val chordStart) true r
      exact Eq.mp (congrArg (fun x : Target D ↦
        CobordismFixedBoundaryEndReadoutJets (Model D) (stripMap z.strip.map) x true r) he)
        (Γ.endReadouts false)
  have hLocal (d : C₀ × C₀) (z : X d) :
      ∃ (r₀ ε εw : ℝ) (Bad : Set HilbertParameters), 0 < r₀ ∧ 0 < ε ∧ 0 < εw ∧
        IsClosed Bad ∧ IsNowhereDense Bad ∧ ∀ y : X d,
          ‖y.param - z.param‖ < r₀ → y.param ∉ Bad →
          let b : ℝ × ℝ → Ambient D := fun w ↦
            (cobordismFixedBoundary_fullAmbientInclusion D) (stripMap y.strip.map w) -
              (cobordismFixedBoundary_fullAmbientInclusion D) (stripMap z.strip.map w)
          (∀ w ∈ closedStrip, ‖b w‖ ≤ ε) →
          ∀ hb : MemLp (stripJet δ b) 4 (volume.restrict openStrip),
            ‖hb.toLp (stripJet δ b)‖ < εw → Reg d y := by
    obtain ⟨Γ⟩ := hSec z.param z.strip
    obtain ⟨C, -, -, -, hFred⟩ := Γ.weighted δ hδ.le hδη
    obtain ⟨P₀, L, -, ⟨J⟩, hOnto⟩ :=
      family_jointSection_of_fredholm W hBase F z.strip C hFred z.cross (margin := 1) one_pos
    obtain ⟨B, hB, hMat⟩ := Γ.matrixBound
    obtain ⟨ε, εw, r₀, Bad, hε, hεw, hr₀, hClosed, hThin, hApply⟩ :=
      exists_cobordismFixedBoundary_recoveredNativeRegularity_of_jointSection_labels hRange₀ hRange₁ C J
        (norm_mfderiv_cobordismFixedBoundary_fullAmbientInclusion D) hδ hFred hOnto
        (hδη.trans_le hηr) hr.le hB (hEndJ d z) hMat
    exact ⟨r₀, ε, εw, Bad, hr₀, hε, hεw, hClosed, hThin,
      fun y hp hBad hVal hb hLp ↦ hApply y.strip hp hBad (hEndJ d y) hVal hb hLp⟩
  obtain ⟨Good, hDense, hGδ, hReg⟩ :=
    exists_cobordismFixedBoundary_denseRegularParameters_of_orderedEndCovers
      (fun d (z : X d) ↦ z.param) (fun d (z : X d) ↦ z.strip.map) Reg
      (cobordismFixedBoundary_fullAmbientInclusion D)
      (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff hδ.le (hδη.trans_le hηr) ends
      (fun d z ↦ z.strip.smooth) hEndJ hLocal
  filter_upwards [residual_of_dense_Gδ hGδ hDense] with k hk
  intro input output u hCross
  have hne : (input.val chordStart).1.1 ≠ (output.val chordStart).1.1 := hCross
  exact hReg (F.chordEquiv k _ _ input, F.chordEquiv k _ _ output)
    (⟨k, input, output, u, rfl, rfl, incoming_cross_heights (bufferedWindow W) (hZero k) hne⟩ :
        X (F.chordEquiv k _ _ input, F.chordEquiv k _ _ output)) hk

end Generic

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)

local notation "RD" => RemainingDart edge
local notation "IV" => nativeVertexModel V
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "P" => originalHeightData hRef upper hUpper
local notation "A₀" s:max a:max => actualSharedData edge hRef upper hUpper s a
  (R * horizontalTraceRotation.im)
local notation "L₀" a:max profile:max => cobordismFixedBoundaryLower profile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "W'" => bufferedWindow W

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- **X3 at one proper stage (retained family).** For the retained family `F` of a proper stage, one bound
`η > 0` chosen before the parameter (the window of the atlas X2); for every weight `0 < δ < η`, residually many
parameters `b` make every cross strip of `F.data b` (incoming profile) regular in a realized native chart with the
two literal embedding branes. Instance of `residual_cross_of_atlas`. -/
theorem incoming_cross_residual (a : Dart E → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (P a i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (P a i) G.vertexConstraint
        (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))))
    (s : Finset E) (he : edge ∉ s) (F : ActualFamily W' edge hRef upper hUpper s a) :
    ∃ η > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < η →
      ∀ᶠ b in residual HilbertParameters,
        ∀ {input output : HamiltonianChord (F.data b) (L₀ a (W').incomingProfile) (L₁ s)}
          (u : Strip (F.data b) input output), StripClass.cross.mem u →
          ActualStripStateRegular
            (cobordismFixedBoundary_embeddingBrane
              (lowerEmbedding G φ edge (P a (∅,false))
                (contDiff_cylindricalTestProfile (W').H (-(W').C - 2))))
            (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)) δ u := by
  obtain ⟨r, hr, η, hη, hηr, hSec⟩ :=
    incoming_physicalSections G φ edge hRef upper hUpper hR W' a hEnd hFinite s he F
  have hChords : Finite (HamiltonianChord (A₀ s a) (L₀ a (W').incomingProfile) (L₁ s)) :=
    selectedHeight_incoming_finite G hRef upper hUpper edge W' (Fact.out (p := R < 1 / 8)) a hFinite
      s he
  exact ⟨η, hη, fun δ hδ hδη ↦ residual_cross_of_atlas W
    (actualSharedData_hamiltonian edge hRef upper hUpper s a (R * horizontalTraceRotation.im)) F
    (hChords := hChords)
    (lowerEmbedding G φ edge (P a (∅,false)) (contDiff_cylindricalTestProfile (W').H (-(W').C - 2)))
    (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge (P a (∅,false))
      (contDiff_cylindricalTestProfile (W').H (-(W').C - 2)))
    (upperEmbedding_range edge hR s) hr hηr hSec hδ hδη⟩

/-- **`CrossActualRegularity` (the frozen sub-package X of `cylindrical-test-curves--all-strip-regularity`).**
For the retained height and the retained admissible families on the buffered window: a cap `β > 0`, and for every
weight `0 < δ < β`, at every stage (outgoing profile) and every proper stage (incoming profile), residually many
parameters `b` make every cross strip of `(Fam s).data b` regular in a realized native chart. -/
theorem crossActualRegularity : CrossActualRegularity G φ edge hRef upper hUpper hR W := by
  classical
  intro a hEnd hFinite Fam
  let ProperStage := {s : Finset E // edge ∉ s}
  have : Nonempty ProperStage := ⟨⟨∅, Finset.notMem_empty edge⟩⟩
  choose η hη hres using fun t : ProperStage ↦
    incoming_cross_residual G φ edge hRef upper hUpper hR W a hEnd hFinite t.val t.property (Fam t.val)
  let β := Finset.univ.inf' (Finset.univ_nonempty (α := ProperStage)) η
  have hβ : 0 < β := (Finset.lt_inf'_iff _).2 fun t _ ↦ hη t
  refine ⟨β, hβ, fun δ hδ hδβ ↦ ⟨?_, ?_⟩⟩
  · intro s _
    refine Filter.Eventually.of_forall fun b ↦ ?_
    intro input output u hu
    exact absurd (outgoing_samePlanarEnd (Fam s) b _ _ u) hu
  · intro s hs
    exact hres ⟨s, hs⟩ δ hδ (hδβ.trans_le (Finset.inf'_le η (Finset.mem_univ _)))

end JainFirst.Unconditional.CylindricalRegularity.Cross
