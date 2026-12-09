module

public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Embeddings
public import JainFirst.Unconditional.CylindricalEndData.Boundary.Structures
public import JainFirst.Unconditional.CylindricalEndData.Escape.Interfaces
public import JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity
public import JainFirst.Pairwise.CobordismFixedBoundaryNormedJointSection
public import JainFirst.Pairwise.CobordismFixedBoundaryFamilyUniformWeightFredholm
public import JainFirst.Pairwise.CobordismFixedBoundaryOriginalSideTangents

/-!
# Statements: residual regularity of the outgoing-image ends (agent `ier`)

Blueprint action `cylindrical-test-curves--image-end-residual-regularity`: "For the retained end family `Q` over
the escape collar, with the manuscript boundary structures, and the retained weight `δ`: for every stage `s`,
residually many parameters `p` make every nonstationary strip of the end equation `Q(p)` at the index
`(insert edge s, true)`, between the vertex brane and the outgoing-image brane
`nativeTraceEdgeEndMap ∘ nativeStageParam (insert edge s)`, regular in a realized chart." Route: consults 021 and
022 (`blueprint/evidence/cylindrical-end-regularity-decision.md`: "prove regularity directly for
`nativeTraceEdgeEndMap ∘ nativeStageParam (insert edge s)` … frozen-end decay, weighted Fredholm charts, universal
surjectivity and residual selection … a parameter-independent admissible decay rate; constants and chart windows may
depend on the strip"). Plan: `research/agents/cyl_end_data/image_end/survey/PLAN.md`.

**Statements only; nothing here is proved and nothing is assumed.** `Assembly.lean` proves the action and the weight
cap from the package statements below with proved theorems only.

## Shape (the model is `FalseEnd/Interfaces.lean`)

Every height with the image-end hypotheses, every collar, every end family with visits, every weight with an
explicit weight property; residual in `p`; a separate weight-cap statement. No height selector is invoked.

## How the analysis is organised (why the final frame)

The seed of `(insert edge s, true)` is the Cayley path from `J₀` to `Φ_*J₀` with the height Hamiltonian; it is time
dependent near its chords, so the round compatible core of `mixed-regularity` and the autonomous tail theorems do not
apply, and transporting the pair by `Φ⁻¹` moves the vertex brane. The manifold-generic fixed-boundary engines
(`Pairwise/CobordismFixedBoundary*`: zero Hamiltonian, **time-dependent** compatible structure, Lagrangian embeddings
`j₀`, `j₁` of any manifold with an ambient embedding, families frozen off a closed set) apply verbatim to the exact
final-frame transport `chordFinalFrameData (Q.data p i)` of the same equation, between the moved vertex brane
`movedVertexEmbedding` and the unchanged image brane `imageUpperEmbedding` (`Embeddings.lean`). The regularity
conclusion is transported back to the original strip (package FT).

## Statements

* `SpherePhysicalSections`: the physical-section data of one final-frame strip (frame, end readout jets at one rate,
  bounded matrix derivative, compact tube, Fredholm weighted sections below one window) — the conclusion of
  `exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm` on the sphere product (copy of the field list
  of `MixedStageCobordismFamilyPhysicalSections`, which is typed to the cobordism target).
* `ImageEndWeight Q δ`: `0 < δ` and, at every stage, a rate `r` and a window `η` with `δ < η ≤ r` such that every
  final-frame strip of every member has `SpherePhysicalSections` at `(r, η)`.
* `ImageEndRegular`, `ImageEndResidualRegularity` (the action), `ImageEndWeightCap` (cap from the height and the
  collar, for every end family).
* Packages: SA `ImageUniformSections`, JC `ImageJointCentres`, RR `ImageFinalResidual`, FT `ImageFrameTransport`,
  CT `ImageChordTransport` (proved in `Embeddings.lean`).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CylindricalEndData.ImageEnd

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
open JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
open JainFirst.Unconditional.CylindricalEndData.Escape

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "Λ" => HilbertParameters
local notation "ι" => cobordismFixedBoundary_sphereProductInclusion D
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint

local instance : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩

/-! ## Physical sections of one final-frame strip (sphere product) -/

section Sections

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- The physical-section data of one strip `u` between chords of `range j₀` and `range j₁` on the sphere product
(the field list of `MixedStageCobordismFamilyPhysicalSections`, `MixedStageCobordismRelativeFamilyUniformSections.lean:61`,
with the sphere-product inclusion): an ambient frame of `u`, end readout jets at the rate `rate` toward both constant
end faces, a bound on the frame-matrix derivative, the generic compact tube, and at every weight `0 ≤ δ < η` a weighted
section of that tube, realized at `u`, with Fredholm derivative. -/
structure SpherePhysicalSections (j₀ : SmoothEmbedding I₀ Iₛ ∞ N₀ Pt) (j₁ : SmoothEmbedding I₁ Iₛ ∞ N₁ Pt)
    {A : StripData σ}
    {x y : HamiltonianChord A (range (j₀ : N₀ → Pt)) (range (j₁ : N₁ → Pt))}
    (u : Strip A x y) (rate η : ℝ) where
  frame : CobordismFixedBoundaryAmbientFrame ι u.map
  endReadouts : ∀ d : Bool, CobordismFixedBoundaryEndReadoutJets Iₛ (stripMap u.map)
    (u.map (side d, mid)) (!d) rate
  matrixBound : ∃ B ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
    ‖fderivWithin ℝ (stripMap frame.matrix) Floer.closedStrip z‖ ≤ B
  tube : CobordismFixedBoundaryCompactTube (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁) ι j₀ j₁ u.map
    frame.matrix
  weighted : ∀ δ : ℝ, 0 ≤ δ → δ < η →
    ∃ C : CobordismFixedBoundarySpatialSectionData A tube δ
        (cobordismFixedBoundaryTracePlanes (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁) j₀ j₁ u.map frame.frame
          u.atLower u.atUpper),
      C.S.map 0 = u.map ∧ C.sectionMap 0 = 0 ∧
        HasFDerivAt C.sectionMap C.linearization 0 ∧ C.linearization.IsFredholm

/-- **A joint centre at one final-frame strip.** For the family `B` and the parameter `p`, at a strip `v` of
`B p` with a weighted section `C` in a compact tube: the parameter section `P₀` through the section at the centre,
its derivative `L`, the certified normed joint section of `C` and the family (frozen off `K`, margin `1`), and onto
joint derivative. The conclusion shape of the cross-strip package X1 (`Cross/JointSection.lean:106`). -/
def ImageJointCentreAt (j₀ : SmoothEmbedding I₀ Iₛ ∞ N₀ Pt) (j₁ : SmoothEmbedding I₁ Iₛ ∞ N₁ Pt)
    (K : Set (ℝ × Pt)) (B : Λ → StripData σ) (p : Λ)
    {x y : HamiltonianChord (B p) (range (j₀ : N₀ → Pt)) (range (j₁ : N₁ → Pt))} (v : Strip (B p) x y)
    {F : CobordismFixedBoundaryAmbientFrame ι v.map}
    {T : CobordismFixedBoundaryCompactTube (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁) ι j₀ j₁ v.map F.matrix} {δ : ℝ}
    (C : CobordismFixedBoundarySpatialSectionData (B p) T δ
      (cobordismFixedBoundaryTracePlanes (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁) j₀ j₁ v.map F.frame
        v.atLower v.atUpper)) : Prop :=
  ∃ (P₀ : Λ → StripLp (E := Fibre) 4) (L : Λ →L[ℝ] StripLp (E := Fibre) 4),
    P₀ p = C.sectionMap 0 ∧
      Nonempty (CobordismFixedBoundaryNormedJointSection v C B p P₀ L K 1) ∧
      Surjective (C.linearization.coprod L)

end Sections

/-! ## The image ends at the manuscript structures -/

variable (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "hJ₀" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "P" => originalHeightData hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
local notation "IV" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex

/-- The final-frame datum of the image end of `Q(p)` at the stage `s`: the exact transport of the equation of
`Q.data p (insert edge s, true)` by its (height) flow (zero Hamiltonian, structure pulled back, lower brane moved). -/
def imageFinal {a : D → Vec3} {U : Set Pt} (Q : EndFamily hJ₀ Up hUp a U) (s : Finset E) (p : Λ) :
    StripData σ :=
  chordFinalFrameData (Q.data p (imageIndex edge s)) hσ

/-- The lower brane of the image-end final frame at the height `a`: the vertex brane moved by the height flow. -/
abbrev imageLower (a : D → Vec3) (s : Finset E) :
    SmoothEmbedding (nativeVertexModel V) Iₛ ∞ (V → TrineLevel) Pt :=
  movedVertexEmbedding G φ (P a (imageIndex edge s))

/-- The frozen set of the image-end final frames over the collar `U`: the final-frame points whose physical point
`(t, chordFlow 1 t x)` lies in the closure of the permitted region. Off it every final-frame member equals the
final-frame seed (`EndFamily.frozen`); the chord points avoid it (`EndCollar`). -/
def imageFrozenSet (a : D → Vec3) (U : Set Pt) : Set (ℝ × Pt) :=
  {q | (q.1, chordFlow (P a (∅, false)) 1 q.1 q.2) ∈ closure (endFreeRegion hJ₀ Up hUp a U)}

/-- **The weight property of the image ends.** `0 < δ`, and at every stage `s` there are a rate `r` and a window
`η` with `δ < η ≤ r` such that every final-frame strip of every member `Q(p)` at the image index of `s` has the
physical sections at `(r, η)`: end readout jets at the parameter-independent rate `r` and Fredholm weighted sections
below `η` (frames, tubes and constants depend on the strip). This is what `end-family-weight-cap` has to supply at
the retained `δ` for the image ends; `ImageEndWeightCap` is a cap depending on the height and the collar below
which it holds. -/
def ImageEndWeight (a : D → Vec3) (U : Set Pt) (Q : EndFamily hJ₀ Up hUp a U) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ s : Finset E, ∃ r η : ℝ, δ < η ∧ η ≤ r ∧
    ∀ (p : Λ) {x y : HamiltonianChord (imageFinal edge hR Q s p) (range (imageLower G φ edge hR a s))
        (range (imageUpperEmbedding hR edge s))}
      (v : Strip (imageFinal edge hR Q s p) x y),
      Nonempty (SpherePhysicalSections (imageLower G φ edge hR a s) (imageUpperEmbedding hR edge s) v r η)

/-- **Regularity of the image end of the member `Q(p)` at the stage `s`** at the weight `δ`: every nonstationary
strip of `Q.data p (insert edge s, true)` between end chords of the index (vertex brane to the outgoing-image brane
`range (nativeTraceEdgeEndMap ∘ nativeStageParam (insert edge s))`) is regular in a realized chart with the vertex
brane and the end brane (the conclusion shape of `CylindricalRegularity.EndDataRegular`). -/
def ImageEndRegular (a : D → Vec3) (U : Set Pt) (Q : EndFamily hJ₀ Up hUp a U) (p : Λ) (s : Finset E)
    (δ : ℝ) : Prop :=
  ∀ (x y : EndChord G edge hR (Q.data p (imageIndex edge s)) (imageIndex edge s))
    (u : Strip (Q.data p (imageIndex edge s)) x y), u.Nonstationary →
    ActualStripStateRegular B₀ (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (imageIndex edge s))
      δ u

/-- **The action `cylindrical-test-curves--image-end-residual-regularity`.** At a height with the endpoint
nondegeneracy and the finite chord carriers of the image seeds (the image part of the retained `hEnd`, `hFinite`),
for every collar `U` of the chord starts of all end indices (`EndCollar`), every end family `Q` over `U` at the
manuscript structures whose image members have the visits of the escape collar (`EndVisits`), and every weight `δ`
with `ImageEndWeight`: for every stage `s`, residually many parameters `p` make the image end of `Q(p)` at `s`
regular at `δ`. A new selection inside `Q`. -/
def ImageEndResidualRegularity : Prop :=
  ∀ (a : D → Vec3)
    (_hEnd : ∀ s : Finset E,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel (imageIndex edge s).1)
        (P a (imageIndex edge s)) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge (imageIndex edge s)))
    (_hFinite : ∀ s : Finset E, Finite (EndChord G edge hR (P a (imageIndex edge s)) (imageIndex edge s)))
    (U : Set Pt), EndCollar G edge hJ₀ Up hUp hR a U →
    ∀ Q : EndFamily hJ₀ Up hUp a U,
      (∀ (p : Λ) (s : Finset E),
        EndVisits G edge hJ₀ Up hUp hR a U (Q.data p (imageIndex edge s)) (imageIndex edge s)) →
      ∀ δ : ℝ, ImageEndWeight G φ edge hR a U Q δ →
        ∀ s : Finset E, ∀ᶠ p in residual Λ, ImageEndRegular G φ edge hR a U Q p s δ

/-- **The image part of the weight cap.** At a height with the image-end hypotheses and for every collar there is a
cap `ε > 0`, depending on the height and the collar only, below which every weight is an `ImageEndWeight` of every
end family over the collar. To be composed by `min` into the cap of `end-family-weight-cap` (after the collar is
fixed, before any regular selection). -/
def ImageEndWeightCap : Prop :=
  ∀ (a : D → Vec3)
    (_hEnd : ∀ s : Finset E,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel (imageIndex edge s).1)
        (P a (imageIndex edge s)) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge (imageIndex edge s)))
    (_hFinite : ∀ s : Finset E, Finite (EndChord G edge hR (P a (imageIndex edge s)) (imageIndex edge s)))
    (U : Set Pt), EndCollar G edge hJ₀ Up hUp hR a U →
    ∃ ε > (0 : ℝ), ∀ (Q : EndFamily hJ₀ Up hUp a U) (δ : ℝ), 0 < δ → δ < ε → ImageEndWeight G φ edge hR a U Q δ

/-! ## Packages -/

/-- **Package SA (uniform physical sections).** At a height with the image-end hypotheses, for every collar and
every stage, one rate `r > 0` and one window `0 < η ≤ r`, chosen before the end family, the parameter and the strip,
such that every final-frame strip of every member of every end family over the collar has the physical sections at
`(r, η)`. Proof: `exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm` applied to the family
`(Q, p) ↦ imageFinal Q s p` (zero Hamiltonian, frozen off `imageFrozenSet`, transverse constant chords), with the
certified sphere-product frames. -/
def ImageUniformSections : Prop :=
  ∀ (a : D → Vec3)
    (_hEnd : ∀ s : Finset E,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel (imageIndex edge s).1)
        (P a (imageIndex edge s)) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge (imageIndex edge s)))
    (_hFinite : ∀ s : Finset E, Finite (EndChord G edge hR (P a (imageIndex edge s)) (imageIndex edge s)))
    (U : Set Pt), EndCollar G edge hJ₀ Up hUp hR a U →
    ∀ s : Finset E, ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      ∀ (Q : EndFamily hJ₀ Up hUp a U) (p : Λ)
        {x y : HamiltonianChord (imageFinal edge hR Q s p) (range (imageLower G φ edge hR a s))
          (range (imageUpperEmbedding hR edge s))}
        (v : Strip (imageFinal edge hR Q s p) x y),
        Nonempty (SpherePhysicalSections (imageLower G φ edge hR a s) (imageUpperEmbedding hR edge s) v r η)

/-- **Package JC (joint centres: joint section and universal surjectivity at a visit).** For every collar, every
end family over it, every stage `s` and parameter `p` at which the image member has the visits of the escape collar,
every weight `δ > 0` and every nonstationary final-frame strip `v` of `imageFinal Q s p` with a Fredholm weighted
section `C` (in a compact tube, at the centre `v`): a joint centre of the final-frame family at `v`, frozen off
`imageFrozenSet a U`. Proof: `exists_cobordismFixedBoundary_normedJointSection_at` (generic) from the joint smoothness
of the final-frame family and its parameter section, and universal surjectivity by
`surjective_stripWeightedUniversal_of_hilbertWindow` (generic) with the final-frame conjugated ambient action. -/
def ImageJointCentres : Prop :=
  ∀ (a : D → Vec3) (U : Set Pt), EndCollar G edge hJ₀ Up hUp hR a U →
    ∀ (Q : EndFamily hJ₀ Up hUp a U) (s : Finset E) (p : Λ),
      EndVisits G edge hJ₀ Up hUp hR a U (Q.data p (imageIndex edge s)) (imageIndex edge s) →
      ∀ (δ : ℝ), 0 < δ →
      ∀ {x y : HamiltonianChord (imageFinal edge hR Q s p) (range (imageLower G φ edge hR a s))
          (range (imageUpperEmbedding hR edge s))}
        (v : Strip (imageFinal edge hR Q s p) x y)
        (F : CobordismFixedBoundaryAmbientFrame ι v.map)
        (T : CobordismFixedBoundaryCompactTube (I₀ := nativeVertexModel V) (N₀ := V → TrineLevel)
          (I₁ := nativeStageModel (imageIndex edge s).1) (N₁ := NativeStageCarrier (imageIndex edge s).1) ι
          (imageLower G φ edge hR a s) (imageUpperEmbedding hR edge s) v.map F.matrix)
        (C : CobordismFixedBoundarySpatialSectionData (imageFinal edge hR Q s p) T δ
          (cobordismFixedBoundaryTracePlanes (I₀ := nativeVertexModel V) (N₀ := V → TrineLevel)
            (I₁ := nativeStageModel (imageIndex edge s).1) (N₁ := NativeStageCarrier (imageIndex edge s).1)
            (imageLower G φ edge hR a s) (imageUpperEmbedding hR edge s) v.map F.frame v.atLower v.atUpper)),
        C.S.map 0 = v.map → C.sectionMap 0 = 0 → C.linearization.IsFredholm → v.Nonstationary →
        ImageJointCentreAt (imageLower G φ edge hR a s) (imageUpperEmbedding hR edge s)
          (imageFrozenSet edge hR a U) (imageFinal edge hR Q s) p v C

/-- **Package RR (residual selection in the final frame).** At a height with finite image chord carriers, for every
collar, every end family over it, every stage, every weight `δ`, rate `r` and window `η` with `0 < δ < η ≤ r`: if
every final-frame strip of every member has the physical sections at `(r, η)` and every nonstationary one with a
Fredholm section at `δ` has a joint centre, then residually many parameters make every nonstationary final-frame
strip of `imageFinal Q s p` regular in a realized chart with the two embedding branes. Proof (generic wiring, port of
`Cross.residual_cross_of_atlas`, `Cross/Main.lean:96`): strata = pairs of seed chords (finite),
`exists_cobordismFixedBoundary_recoveredNativeRegularity_of_jointSection_labels` (local bad sets),
`exists_cobordismFixedBoundary_denseRegularParameters_of_orderedEndCovers` and `residual_of_dense_Gδ`. -/
def ImageFinalResidual : Prop :=
  ∀ (a : D → Vec3)
    (_hFinite : ∀ s : Finset E, Finite (EndChord G edge hR (P a (imageIndex edge s)) (imageIndex edge s)))
    (U : Set Pt), EndCollar G edge hJ₀ Up hUp hR a U →
    ∀ (Q : EndFamily hJ₀ Up hUp a U) (s : Finset E) (δ r η : ℝ), 0 < δ → δ < η → η ≤ r →
      (∀ (p : Λ) {x y : HamiltonianChord (imageFinal edge hR Q s p) (range (imageLower G φ edge hR a s))
          (range (imageUpperEmbedding hR edge s))}
        (v : Strip (imageFinal edge hR Q s p) x y),
        Nonempty (SpherePhysicalSections (imageLower G φ edge hR a s) (imageUpperEmbedding hR edge s) v r η)) →
      (∀ (p : Λ) {x y : HamiltonianChord (imageFinal edge hR Q s p) (range (imageLower G φ edge hR a s))
          (range (imageUpperEmbedding hR edge s))}
        (v : Strip (imageFinal edge hR Q s p) x y)
        (F : CobordismFixedBoundaryAmbientFrame ι v.map)
        (T : CobordismFixedBoundaryCompactTube (I₀ := nativeVertexModel V) (N₀ := V → TrineLevel)
          (I₁ := nativeStageModel (imageIndex edge s).1) (N₁ := NativeStageCarrier (imageIndex edge s).1) ι
          (imageLower G φ edge hR a s) (imageUpperEmbedding hR edge s) v.map F.matrix)
        (C : CobordismFixedBoundarySpatialSectionData (imageFinal edge hR Q s p) T δ
          (cobordismFixedBoundaryTracePlanes (I₀ := nativeVertexModel V) (N₀ := V → TrineLevel)
            (I₁ := nativeStageModel (imageIndex edge s).1) (N₁ := NativeStageCarrier (imageIndex edge s).1)
            (imageLower G φ edge hR a s) (imageUpperEmbedding hR edge s) v.map F.frame v.atLower v.atUpper)),
        C.S.map 0 = v.map → C.sectionMap 0 = 0 → C.linearization.IsFredholm → v.Nonstationary →
        ImageJointCentreAt (imageLower G φ edge hR a s) (imageUpperEmbedding hR edge s)
          (imageFrozenSet edge hR a U) (imageFinal edge hR Q s) p v C) →
      ∀ᶠ p in residual Λ,
        ∀ {x y : HamiltonianChord (imageFinal edge hR Q s p) (range (imageLower G φ edge hR a s))
            (range (imageUpperEmbedding hR edge s))}
          (v : Strip (imageFinal edge hR Q s p) x y), v.Nonstationary →
          ActualStripStateRegular (cobordismFixedBoundary_embeddingBrane (imageLower G φ edge hR a s))
            (cobordismFixedBoundary_embeddingBrane (imageUpperEmbedding hR edge s)) δ v

/-- **Package FT (frame transport of regularity).** For every datum `A` with the height Hamiltonian of the image seed
and every strip `u` of `A` between end chords of the image index: if a final-frame strip of `chordFinalFrameData A`
with the map `chordToFinalMap A u.map` (between chords of the two embedding ranges) is regular in a realized chart
with the two embedding branes, then `u` is regular in a realized chart with the vertex brane and the image end brane.
Proof: compose the chart's maps with the inverse final-frame flow `chordFlow A 1 t`, its frames with the inverse flow
derivative; the section map is literally unchanged (the residual identity of the final frame); the height flow is a
product of rotations, so the frame-norm clause holds with the same constant (`norm_mvfderiv_sphereProductInclusion`). -/
def ImageFrameTransport : Prop :=
  ∀ (a : D → Vec3) (s : Finset E) (A : StripData σ), A.hamiltonian = (P a (imageIndex edge s)).hamiltonian →
    ∀ (δ : ℝ) {x y : EndChord G edge hR A (imageIndex edge s)} (u : Strip A x y),
      (∃ (x' y' : HamiltonianChord (chordFinalFrameData A hσ) (range (imageLower G φ edge hR a s))
          (range (imageUpperEmbedding hR edge s)))
        (v : Strip (chordFinalFrameData A hσ) x' y'),
        v.map = chordToFinalMap A (hσ).isNondegenerate u.map ∧
          ActualStripStateRegular (cobordismFixedBoundary_embeddingBrane (imageLower G φ edge hR a s))
            (cobordismFixedBoundary_embeddingBrane (imageUpperEmbedding hR edge s)) δ v) →
      ActualStripStateRegular B₀ (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (imageIndex edge s))
        δ u

/-- **Package CT (chord transport; proved, `exists_finalStrip_of_endStrip`).** Every strip of a datum with the
height Hamiltonian of the image seed between end chords of the image index has a final-frame strip between chords of
the two embedding ranges, with map `chordToFinalMap A u.map`, nonstationary when `u` is. -/
def ImageChordTransport : Prop :=
  ∀ (a : D → Vec3) (s : Finset E) (A : StripData σ), A.hamiltonian = (P a (imageIndex edge s)).hamiltonian →
    ∀ {x y : EndChord G edge hR A (imageIndex edge s)} (u : Strip A x y),
      ∃ (x' y' : HamiltonianChord (chordFinalFrameData A hσ) (range (imageLower G φ edge hR a s))
          (range (imageUpperEmbedding hR edge s)))
        (v : Strip (chordFinalFrameData A hσ) x' y'),
        v.map = chordToFinalMap A (hσ).isNondegenerate u.map ∧ (u.Nonstationary → v.Nonstationary)

end JainFirst.Unconditional.CylindricalEndData.ImageEnd
