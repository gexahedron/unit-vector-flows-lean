module

public import JainFirst.Unconditional.CylindricalFredholm.Statements
public import JainFirst.Unconditional.CrossBlock.Interface
public import JainFirst.Pairwise.NativeCylindricalAdmissibleVisits
public import JainFirst.Pairwise.CobordismFixedBoundaryOriginalSideTangents
public import JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity

/-!
# Statements for `cylindrical-test-curves--all-strip-regularity`

Survey `csr` (5 Dec 2026). **Statements only; nothing here is proved and nothing is assumed.**
Plan: `research/agents/cyl_regularity/survey/PLAN.md`.

The action: "Choose one permitted actual cylindrical datum for which every required strip is regular."

## Objects (all fixed before the parameter)

* the height `a` with the compact end hypotheses `hEnd`, `hFinite` of the proved selector
  `exists_selectedHeight_all_finite` (the same binders as `CylindricalFredholm.FamilyCountCap`);
* the test window `bufferedWindow W` (the buffered window is chosen once, before the graphs and the family:
  the regular cross-incoming visits of `NativeCylindricalAdmissibleVisits` exist for it);
* one retained admissible family per stage, `Fam s : ActualFamily (bufferedWindow W) edge … s a` (node
  `cylindrical-test-curves--admissible-perturbations`); the two test profiles of stage `s` share the datum
  `(Fam s).data b`;
* the weight `δ`: every statement below is in **cap form** (`Capped`): one `β > 0`, depending only on the
  objects above, below which every weight works. The retained weight is then the single coordinator-owned
  `δ` below this cap, `CylindricalFredholm.FamilyCountCap`, the compact spectral selector and the
  continuation caps;
* for each stage and profile, a selection of the `CrossBlock` type on **every** member (`MemberSelections`),
  with a window `(r, η)` containing `δ` (supplied by `CylindricalFredholm.familySelection_of_window`), fixed
  before the parameter.

## Regularity

`MemberLevelRegular … sel δ b u` is literally `CrossBlock.LevelRegular` for the selection `sel b`: the
selected weighted derivative of the strip `u` of `(Fam s).data b`, with the certificate of the selection
(same frame, tube, symbol and index as its reference), is onto. The consumer shape is
`CrossBlock.AllStripsRegular` (`0 < δ < η` and every strip regular).

## The closing statement

`AllStripRegularity`: for every stage, every window containing `δ` and every selection, **residually many**
parameters `b` (hence a dense set, and `b` as small as wanted) make every strip of `(Fam s).data b` regular,
for the outgoing profile at every stage and for the incoming profile at every proper stage `edge ∉ s`.

## Packages (a partition of the strips)

* `CrossRegularity` — strips whose two chords start over different planar points (the cross-incoming strips;
  the outgoing profile has none). Sard–Smale on the retained family: provable from proved nodes.
* `StationaryRegularity` — stationary strips. Constant end model at the retained weight.
* `DiagonalRegularity` — nonstationary strips whose two chords start over the same planar point (all
  outgoing strips and the same-fibre incoming strips). These strips lie in the frozen region of every member
  (`NativeCylindricalAdmissibleFreeRegion`: both test graphs and every original end fibre are outside the
  closure of the permitted region), so no choice of `b` affects them; their regularity is the regularity of the
  original isolated-end equations, which no proved node supplies (see the plan). **Open obligation.**

Sub-packages (section at the end): `CrossActualRegularity` (Sard–Smale, realized-chart form),
`StationaryActualRegularity`, `SelectionConjugacy` (realized chart → certified selection chart),
`EndDataRegularity` (the missing input: regularity of the isolated-end equations; open) and `DiagonalTransfer`
(split transfer from the end equations to the equal-end cylindrical strips).

`Assembly.lean` proves `AllStripRegularity` from the three package statements, and the three packages from the
sub-packages.
-/

@[expose] public noncomputable section

open Filter Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAdmissible

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-! ## Strip classes (generic over the fixed-boundary cylinder) -/

section Classes

variable {F K N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace K] {IN : ModelWithCorners ℝ F K}
  [MetricSpace N] [ChartedSpace K N] [IsManifold IN ∞ N]
  {form : SmoothTwoForm
    (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) IN)
    (CobordismFixedBoundaryAmbient N)}
  {A : StripData form} {L₀ L₁ : Set (CobordismFixedBoundaryAmbient N)}

/-- The two chords of the strip start over the same planar point: an equal-end ("diagonal") strip. -/
def SamePlanarEnd {input output : HamiltonianChord A L₀ L₁} (_u : Strip A input output) : Prop :=
  (input.val chordStart).1.1 = (output.val chordStart).1.1

/-- The three classes of strips of the partition, and the class of all strips. -/
inductive StripClass
  /-- the two chords start over different planar points -/
  | cross
  /-- stationary strips -/
  | stationary
  /-- nonstationary strips whose two chords start over the same planar point -/
  | diagonal
  /-- every strip -/
  | all

/-- Membership of a strip in a class. -/
def StripClass.mem : StripClass → ∀ {input output : HamiltonianChord A L₀ L₁}, Strip A input output → Prop
  | .cross, _, _, u => ¬ SamePlanarEnd u
  | .stationary, _, _, u => ¬ u.Nonstationary
  | .diagonal, _, _, u => SamePlanarEnd u ∧ u.Nonstationary
  | .all, _, _, _ => True

end Classes

/-- Cap form of a weight statement: one positive cap below which every positive weight works. It composes
by `min` with the other caps of the retained weight. -/
def Capped (Q : ℝ → Prop) : Prop :=
  ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β → Q δ

/-! ## The cylindrical objects -/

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
local notation "L₀" a:max profile:max => cobordismFixedBoundaryLower profile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "W'" => bufferedWindow W

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- A selection of the `CrossBlock` type (`MixedStageCobordismRelativeUniformFamilySelection`) on **every**
member `F.data b` of one retained family, for one profile and stage, in one window `(r, η)`. It is fixed
before the parameter; `CylindricalFredholm.familySelection_of_window` supplies one (by choice) from every
family window. -/
abbrev MemberSelections (a : Dart E → Vec3) {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (s : Finset E) (F : ActualFamily W' edge hRef upper hUpper s a) (r η : ℝ) : Type :=
  ∀ b : HilbertParameters,
    MixedStageCobordismRelativeUniformFamilySelection RD
      (lowerEmbedding G φ edge (P a (∅,false)) hprofile) (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P a (∅,false)) hprofile)
      (upperEmbedding_range edge hR s) (F.data b) r η

/-- **Regularity of one strip of one member**, in the consumers' type: `CrossBlock.LevelRegular` for the
selection `sel b` at the weight `δ`. -/
def MemberLevelRegular (a : Dart E → Vec3) {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (s : Finset E) (F : ActualFamily W' edge hRef upper hUpper s a) {r η : ℝ}
    (sel : MemberSelections G φ edge hRef upper hUpper hR W a hprofile s F r η) (δ : ℝ)
    (b : HilbertParameters) {input output : HamiltonianChord (F.data b) (L₀ a profile) (L₁ s)}
    (u : Strip (F.data b) input output) : Prop :=
  CrossBlock.LevelRegular RD (lowerEmbedding G φ edge (P a (∅,false)) hprofile)
    (upperEmbedding edge hR s) (lowerEmbedding_range G φ edge (P a (∅,false)) hprofile)
    (upperEmbedding_range edge hR s) (sel b) δ u

/-- For one profile and the retained families: at the weight `δ`, for every stage in `stages`, every window
`(r, η)` containing `δ` and every member selection fixed before the parameter, residually many parameters
make every strip of the class `cls` of the member regular. -/
def ResidualClassRegular (a : Dart E → Vec3) {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (Fam : ∀ s : Finset E, ActualFamily W' edge hRef upper hUpper s a) (δ : ℝ)
    (stages : Finset E → Prop) (cls : StripClass) : Prop :=
  ∀ s : Finset E, stages s → ∀ {r η : ℝ}
    (sel : MemberSelections G φ edge hRef upper hUpper hR W a hprofile s (Fam s) r η), δ < η →
    ∀ᶠ b in residual HilbertParameters,
      ∀ {input output : HamiltonianChord ((Fam s).data b) (L₀ a profile) (L₁ s)}
        (u : Strip ((Fam s).data b) input output), cls.mem u →
        MemberLevelRegular G φ edge hRef upper hUpper hR W a hprofile s (Fam s) sel δ b u

/-- The consumer shape for one profile: residually many parameters make the member satisfy
`CrossBlock.AllStripsRegular` for the given selection. -/
def ResidualAllStripsRegular (a : Dart E → Vec3) {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (Fam : ∀ s : Finset E, ActualFamily W' edge hRef upper hUpper s a) (δ : ℝ)
    (stages : Finset E → Prop) : Prop :=
  ∀ s : Finset E, stages s → ∀ {r η : ℝ}
    (sel : MemberSelections G φ edge hRef upper hUpper hR W a hprofile s (Fam s) r η), δ < η →
    ∀ᶠ b in residual HilbertParameters,
      CrossBlock.AllStripsRegular RD (lowerEmbedding G φ edge (P a (∅,false)) hprofile)
        (upperEmbedding edge hR s) (lowerEmbedding_range G φ edge (P a (∅,false)) hprofile)
        (upperEmbedding_range edge hR s) (sel b) δ

/-- **The action `cylindrical-test-curves--all-strip-regularity`** (closing statement, cap form). For the
retained height (with its compact end hypotheses) and the retained admissible families on the buffered
window, there is a cap `β > 0` such that for every weight `0 < δ < β`: for the outgoing profile at every
stage and for the incoming profile at every proper stage, every window containing `δ` and every member
selection, residually many parameters `b` make **every** strip of `(Fam s).data b` regular in the
`CrossBlock` sense. -/
def AllStripRegularity : Prop :=
  ∀ (a : Dart E → Vec3)
    (_hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (P a i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (_hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (P a i) G.vertexConstraint
        (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))))
    (Fam : ∀ s : Finset E, ActualFamily W' edge hRef upper hUpper s a),
    Capped fun δ ↦
      ResidualAllStripsRegular G φ edge hRef upper hUpper hR W a
        (contDiff_cylindricalTestProfile (W').H ((W').C + 1)) Fam δ (fun _ ↦ True) ∧
      ResidualAllStripsRegular G φ edge hRef upper hUpper hR W a
        (contDiff_cylindricalTestProfile (W').H (-(W').C - 2)) Fam δ (fun s ↦ edge ∉ s)

/-- The same shape for one class of strips (both profiles). -/
def ClassRegularity (cls : StripClass) : Prop :=
  ∀ (a : Dart E → Vec3)
    (_hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (P a i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (_hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (P a i) G.vertexConstraint
        (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))))
    (Fam : ∀ s : Finset E, ActualFamily W' edge hRef upper hUpper s a),
    Capped fun δ ↦
      ResidualClassRegular G φ edge hRef upper hUpper hR W a
        (contDiff_cylindricalTestProfile (W').H ((W').C + 1)) Fam δ (fun _ ↦ True) cls ∧
      ResidualClassRegular G φ edge hRef upper hUpper hR W a
        (contDiff_cylindricalTestProfile (W').H (-(W').C - 2)) Fam δ (fun s ↦ edge ∉ s) cls

/-- **Package X (provable).** Strips whose two chords start over different planar points (the cross-incoming
strips; for the outgoing profile the class is empty). Sard–Smale on the retained family `Fam s`. -/
abbrev CrossRegularity : Prop :=
  ClassRegularity G φ edge hRef upper hUpper hR W .cross

/-- **Package S.** Stationary strips (constant end model at the retained weight). -/
abbrev StationaryRegularity : Prop :=
  ClassRegularity G φ edge hRef upper hUpper hR W .stationary

/-- **Package D (open obligation).** Nonstationary equal-end strips: all outgoing strips and the same-fibre
incoming strips. They lie in the frozen region of every member, so their regularity is that of the original
isolated-end equations `originalFinalData hRef upper hUpper a (endIndex edge s i)`, which no proved node
supplies. -/
abbrev DiagonalRegularity : Prop :=
  ClassRegularity G φ edge hRef upper hUpper hR W .diagonal

/-! ## Sub-packages (independent, for parallel agents)

The Sard–Smale engine of the fixed-boundary cobordism frame
(`exists_cobordismFixedBoundary_recoveredNativeRegularity_of_jointSection_labels`,
`exists_cobordismFixedBoundary_denseRegularParameters_of_orderedEndCovers`) concludes regularity in **some**
realized native chart, `ActualStripStateRegular` with the two literal embedding branes. The consumers use the
certified chart of their selection (`CrossBlock.LevelRegular`). The bridge `SelectionConjugacy` (chart
independence of surjectivity) connects the two. -/

/-- Regularity in a realized native chart (`ActualStripStateRegular`, the conclusion shape of the cobordism
Sard–Smale engine) of every strip of the class `cls` of residually many members, for one profile. -/
def ResidualActualRegular (a : Dart E → Vec3) {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (Fam : ∀ s : Finset E, ActualFamily W' edge hRef upper hUpper s a) (δ : ℝ)
    (stages : Finset E → Prop) (cls : StripClass) : Prop :=
  ∀ s : Finset E, stages s → ∀ᶠ b in residual HilbertParameters,
    ∀ {input output : HamiltonianChord ((Fam s).data b) (L₀ a profile) (L₁ s)}
      (u : Strip ((Fam s).data b) input output), cls.mem u →
      Native.StripAnalysis.ActualStripStateRegular
        (cobordismFixedBoundary_embeddingBrane (lowerEmbedding G φ edge (P a (∅,false)) hprofile))
        (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)) δ u

/-- `ResidualActualRegular` for both profiles, in cap form. -/
def ActualClassRegularity (cls : StripClass) : Prop :=
  ∀ (a : Dart E → Vec3)
    (_hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (P a i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (_hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (P a i) G.vertexConstraint
        (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))))
    (Fam : ∀ s : Finset E, ActualFamily W' edge hRef upper hUpper s a),
    Capped fun δ ↦
      ResidualActualRegular G φ edge hRef upper hUpper hR W a
        (contDiff_cylindricalTestProfile (W').H ((W').C + 1)) Fam δ (fun _ ↦ True) cls ∧
      ResidualActualRegular G φ edge hRef upper hUpper hR W a
        (contDiff_cylindricalTestProfile (W').H (-(W').C - 2)) Fam δ (fun s ↦ edge ∉ s) cls

/-- **X1–X4 (provable).** Sard–Smale on the retained family for the cross strips: joint section and universal
surjectivity at every cross strip (active free-region visit), physical-section atlas with its window before the
parameter, local nowhere-dense bad sets, countable ordered-end cover. -/
abbrev CrossActualRegularity : Prop :=
  ActualClassRegularity G φ edge hRef upper hUpper hR W .cross

/-- **S1.** Every stationary strip is regular in a realized chart (constant end model below the end gap). Stated
in the residual form of the other packages; it is expected for every parameter. -/
abbrev StationaryActualRegularity : Prop :=
  ActualClassRegularity G φ edge hRef upper hUpper hR W .stationary

/-- **X5 (bridge, provable).** Surjectivity in a realized native chart gives surjectivity of the certified
weighted derivative of any `CrossBlock` selection at the same strip and weight (chart independence: the two
derivatives are conjugate by isomorphisms of the weighted completions). -/
def SelectionConjugacy : Prop :=
  ∀ (a : Dart E → Vec3) {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile) (s : Finset E)
    (F : ActualFamily W' edge hRef upper hUpper s a) {r η : ℝ}
    (sel : MemberSelections G φ edge hRef upper hUpper hR W a hprofile s F r η) (δ : ℝ), 0 < δ → δ < η →
    ∀ (b : HilbertParameters) {input output : HamiltonianChord (F.data b) (L₀ a profile) (L₁ s)}
      (u : Strip (F.data b) input output),
      Native.StripAnalysis.ActualStripStateRegular
        (cobordismFixedBoundary_embeddingBrane (lowerEmbedding G φ edge (P a (∅,false)) hprofile))
        (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)) δ u →
      MemberLevelRegular G φ edge hRef upper hUpper hR W a hprofile s F sel δ b u

/-- **D1 (open; no proved node supplies it).** Regularity at the weight `δ` of every nonstationary strip of the
original isolated-end equations `P a i = originalHeightData hRef upper hUpper a i` of the three ends
`endIndex edge s` of every stage (the equations the cylinder carries in its end fibres, through
`originalFinalData` and `actualSharedData`), between the vertex brane and the end stage brane. These are the
fixed aligned-reference Cayley paths with the height Hamiltonian; they are not members of `OrdinaryStageFamily`,
and the outgoing ends `(insert edge s, true)` use the outgoing-sphere image brane. -/
def EndDataRegular (a : Dart E → Vec3) (δ : ℝ) : Prop :=
  ∀ (s : Finset E) (k : Fin 3)
    {x y : HamiltonianChord (P a (endIndex edge s k)) G.vertexConstraint
      (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s k)))}
    (u : Strip (P a (endIndex edge s k)) x y), u.Nonstationary →
    Native.StripAnalysis.ActualStripStateRegular (graphBranes G φ Floer.V2.Label.vertex)
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s k)) δ u

/-- `EndDataRegular` in cap form, for every height with the compact end hypotheses. -/
def EndDataRegularity : Prop :=
  ∀ (a : Dart E → Vec3)
    (_hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (P a i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (_hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (P a i) G.vertexConstraint
        (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)))),
    Capped (EndDataRegular G φ edge hRef upper hUpper hR a)

/-- **D2 (provable in principle, not in Lean).** Split transfer: at an equal-end strip of a member (planar
projection constant at a crossing, inside the frozen split region), the cylindrical linearization is the planar
scalar operator at the two transverse boundary lines plus the linearization of the corresponding strip of the
isolated-end equation (through `originalFinalData` and the end-count homeomorphisms); so regularity of the
isolated-end strips gives realized-chart regularity of the equal-end cylindrical strips. -/
def DiagonalTransfer : Prop :=
  ∀ (a : Dart E → Vec3)
    (_hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (P a i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (_hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (P a i) G.vertexConstraint
        (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))))
    (Fam : ∀ s : Finset E, ActualFamily W' edge hRef upper hUpper s a),
    Capped fun δ ↦ EndDataRegular G φ edge hRef upper hUpper hR a δ →
      ResidualActualRegular G φ edge hRef upper hUpper hR W a
        (contDiff_cylindricalTestProfile (W').H ((W').C + 1)) Fam δ (fun _ ↦ True) .diagonal ∧
      ResidualActualRegular G φ edge hRef upper hUpper hR W a
        (contDiff_cylindricalTestProfile (W').H (-(W').C - 2)) Fam δ (fun s ↦ edge ∉ s) .diagonal

end JainFirst.Unconditional.CylindricalRegularity
