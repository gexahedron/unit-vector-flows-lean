module

public import JainFirst.NativeInterface.V2.Milestones

/-!
# Vertex-block strip milestone with a variable compatible path

`VertexBlockJtDatum` keeps the Hamiltonian zero and fixes both endpoint structures
globally to the actual product structure `J₀`. The path also agrees with `J₀` on one
open neighbourhood of all actual corners. `PairData` already bundles a jointly smooth
compatible family depending only on strip time, so longitudinal translation invariance
is retained. No generic regularity theorem is asserted by this shape predicate.

`VertexBlockStripSliceAcceptanceJt` changes only the pair-datum constraint of the old
milestone and makes both disc-label equalities explicit. All native regularity, endpoint
disc, extraction, finiteness, compactification, gluing and weighted-count obligations
are retained for the chosen datum. It is an open proposition, not an assumed theory.
The constant-path sanity theorem proves only the shape constraints. The old milestone
implies this one, and the curved-square projection retains the actual disc potentials.

Sources: Sheridan, arXiv:1306.4143v5, §2.3, pp.21–23; Oh, *Symplectic topology and
Floer homology* II, Lemma 15.1.4 and Proposition 15.1.5, printed pp.114–115;
Floer–Hofer–Salamon, *Transversality in elliptic Morse theory*, Theorem 5.1(i) and
Remark 5.2, preprint p.16. The relative-support Lagrangian regularity adaptation remains
open; see the `V2 J_t revision` section of `prove2me/source_contracts.md`.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function MeasureTheory Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace JainFirst.NativeInterface.V2

private theorem vertexBlock_freezeSmooth_apply
    (A : PairData (form := Floer.sphereProductForm (Fin 3))) (τ : ℝ)
    (x : Fin 3 → UnitSphere) (v : TangentSpace (Floer.sphereProductModel (Fin 3)) x) :
    A.complexStructure.freezeSmooth τ x v =
      A.complexStructure.tangentEndomorphism (τ, x) v := by
  change (A.complexStructure.freezeSmooth τ).toEndomorphism x v = _
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
  exact A.complexStructure.freeze_apply τ x v

/-- Shape of the existential vertex-block pair datum. Its bundled family is jointly
smooth, compatible and independent of the longitudinal variable. Endpoint equalities
hold on the whole target; the corner condition holds uniformly for every strip time. -/
def VertexBlockJtDatum (t : ℝ)
    (A : PairData (form := Floer.sphereProductForm (Fin 3))) : Prop :=
  (∀ τ x, A.hamiltonian (τ, x) = 0) ∧
    A.complexStructure.freezeSmooth 0 = Floer.V4.potentialProductStructure (Fin 3) ∧
    A.complexStructure.freezeSmooth 1 = Floer.V4.potentialProductStructure (Fin 3) ∧
    ∃ U : Set (Fin 3 → UnitSphere), IsOpen U ∧
      TiltedTorus.vertexTorus t ∩ trine ⊆ U ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ U,
        A.complexStructure.tangentEndomorphism (τ, x) =
          (Floer.V4.potentialProductStructure (Fin 3)).toEndomorphism x

/-- Every time slice of the bundled pair family is compatible with the actual form.
This is already guaranteed by `PairData`, independently of its extra shape constraints. -/
theorem vertexBlock_pairData_compatible
    (A : PairData (form := Floer.sphereProductForm (Fin 3))) (τ : ℝ) :
    (Floer.sphereProductForm (Fin 3)).Compatible (A.complexStructure.freezeSmooth τ) := by
  refine ⟨SmoothTwoForm.invariant_iff.2 ?_, SmoothTwoForm.tames_iff.2 ?_⟩
  · intro x v w
    change (Floer.sphereProductForm (Fin 3)).eval₂ x
      (A.complexStructure.freezeSmooth τ x v) (A.complexStructure.freezeSmooth τ x w) = _
    rw [vertexBlock_freezeSmooth_apply, vertexBlock_freezeSmooth_apply]
    exact A.invariant τ x v w
  · intro x v hv
    change 0 < (Floer.sphereProductForm (Fin 3)).eval₂ x v
      (A.complexStructure.freezeSmooth τ x v)
    rw [vertexBlock_freezeSmooth_apply]
    exact A.tame τ x v hv

/-- The actual constant product path satisfies every datum constraint, for every tilt.
This proves non-vacuity of the shape predicate, without claiming strip regularity. -/
theorem vertexBlockJtDatum_stripData (t : ℝ) :
    VertexBlockJtDatum t Native.Slice.Block.stripData := by
  refine ⟨Native.Slice.Block.stripData_hamiltonian, ?_, ?_, univ, isOpen_univ,
    subset_univ _, ?_⟩
  · exact ContMDiffAlmostComplexStructureFamily.freezeSmooth_const _ 0
  · exact ContMDiffAlmostComplexStructureFamily.freezeSmooth_const _ 1
  · intro τ _ x _
    ext v
    exact Native.Slice.Block.stripData_complexStructure τ x v

private theorem vertexBlock_boundaryStructures_eq_product {t : ℝ}
    {D : Geometry (form := Floer.sphereProductForm (Fin 3)) (vertexBlockLabels t)}
    {J : Bool → SmoothAlmostComplexStructure (Floer.sphereProductModel (Fin 3))
      (Fin 3 → UnitSphere)}
    (hA : VertexBlockJtDatum t (D.pairData false true)) (hJ : BoundaryStructures D J) :
    J false = Floer.V4.potentialProductStructure (Fin 3) ∧
      J true = Floer.V4.potentialProductStructure (Fin 3) := by
  constructor
  · apply SmoothAlmostComplexStructure.ext
    intro x v
    change (J false).toEndomorphism x v = _
    rw [← hJ.1 false true x]
    exact (vertexBlock_freezeSmooth_apply (D.pairData false true) 0 x v).symm.trans
      (congrArg (fun K : SmoothAlmostComplexStructure
        (Floer.sphereProductModel (Fin 3)) (Fin 3 → UnitSphere) ↦ K x v) hA.2.1)
  · apply SmoothAlmostComplexStructure.ext
    intro x v
    change (J true).toEndomorphism x v = _
    rw [← hJ.2.1 false true x]
    exact (vertexBlock_freezeSmooth_apply (D.pairData false true) 1 x v).symm.trans
      (congrArg (fun K : SmoothAlmostComplexStructure
        (Floer.sphereProductModel (Fin 3)) (Fin 3 → UnitSphere) ↦ K x v) hA.2.2.1)

/-- The thin vertex-block milestone with an existential zero-Hamiltonian path.
Both disc-label structures are explicitly the global product structure. Every other
obligation is the literal old milestone obligation for this chosen geometry. -/
def VertexBlockStripSliceAcceptanceJt (t : ℝ)
    (χ : CohomologyTwo (ModuleCat.of ℤ (Additive Floer.Kˣ))
      (TopCat.of (Fin 3 → UnitSphere)))
    (β : ∀ a, BackgroundBrane
      (TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) (vertexBlockLabels t a))
      (ModuleCat.of ℤ (Additive Floer.Kˣ)) χ) : Prop :=
  t ≠ 0 ∧ t ^ 2 < 3 ∧
  ∃ (D : Geometry (form := Floer.sphereProductForm (Fin 3)) (vertexBlockLabels t))
    (J : Bool → SmoothAlmostComplexStructure (Floer.sphereProductModel (Fin 3))
      (Fin 3 → UnitSphere))
    (μ : ∀ a, Floer.DiscClass (vertexBlockLabels t a) →+ ℤ)
    (branes : Bool → BraneData (Floer.sphereProductModel (Fin 3)) (Fin 3 → UnitSphere))
    (p : ℝ≥0∞) (hp : AdmissibleExponent p),
    letI := exponentFact hp
    ∃ (δ : ℝ) (flow : ℝ → (Fin 3 → UnitSphere) → (Fin 3 → UnitSphere))
      (gap : D.Generators false true → ℝ),
      VertexBlockJtDatum t (D.pairData false true) ∧
      J false = Floer.V4.potentialProductStructure (Fin 3) ∧
      J true = Floer.V4.potentialProductStructure (Fin 3) ∧
      MatchesEnds D ∧ ZeroBoundaryForm D ∧ BoundaryStructures D J ∧
      MaslovRealization (vertexBlockLabels t) branes J μ ∧
      PairRegularityAcceptance (D.pairData false true)
        (Floer.sphereProductForm_isSymplectic (Fin 3)).isNondegenerate
        (branes false) (branes true) p δ flow gap ∧ UnaryStripRealization D false true ∧
      (∀ input output : D.Generators false true,
        DiscEndpointAcceptance (branes false) (J false) (μ false)
          ⟨output.val Floer.chordStart, output.property.1⟩ p ∧
        DiscEndpointAcceptance (branes true) (J true) (μ true)
          ⟨output.val Floer.chordFinish, output.property.2.1⟩ p ∧
        StableExtractionAcceptance D J ![false, true] (unaryInputs D false true input) output ∧
        FiniteRealizedClassesAcceptance D ![false, true] (unaryInputs D false true input) output ∧
        ∃ full : ∀ B : RelativeClass (vertexBlockLabels t),
          Floer.V2.StableCompactification D J (fun a ↦ μ a) ![false, true]
            (unaryInputs D false true input) output B → FullBuilding D J,
          CompactificationFibreAcceptance D J (fun a ↦ μ a) ![false, true]
            (unaryInputs D false true input) output full ∧
          ∀ B (face : {e : CodimensionOneFaces D J (fun a ↦ μ a) ![false, true]
            (unaryInputs D false true input) output //
              Floer.V2.stableEndClass D J (fun a ↦ μ a) ![false, true]
                (unaryInputs D false true input) output e = B}),
            NativeEndGluingAcceptance D J ![false, true] (unaryInputs D false true input)
              output B branes p δ (min (gap input) (gap output))
                (full B (compactificationFace D J (fun a ↦ μ a) ![false, true]
                  (unaryInputs D false true input) output B face))) ∧
      ∃ (finiteChords : Fintype (D.Generators false true))
        (finiteStrips : ∀ input output : D.Generators false true,
          Finite (D.Rigid ![false, true] (unaryInputs D false true input) output))
        (finiteLower : ∀ x : D.Generators false true, Finite
          (Floer.MaslovTwoEvaluationFiber (J false) (μ false)
            ⟨x.val Floer.chordStart, x.property.1⟩))
        (finiteUpper : ∀ x : D.Generators false true, Finite
          (Floer.MaslovTwoEvaluationFiber (J true) (μ true)
            ⟨x.val Floer.chordFinish, x.property.2.1⟩)) (W₀ W₁ : Floer.K),
        (letI := finiteLower
          ∀ x : D.Generators false true, Floer.discPotential (J false) (β false) (μ false)
            ⟨x.val Floer.chordStart, x.property.1⟩ = W₀) ∧
        (letI := finiteUpper
          ∀ x : D.Generators false true, Floer.discPotential (J true) (β true) (μ true)
            ⟨x.val Floer.chordFinish, x.property.2.1⟩ = W₁) ∧
        (letI := finiteChords
         letI := finiteStrips
         ∀ a : D.Generators false true →₀ Floer.K,
           nativeUnaryDifferential D β false true (nativeUnaryDifferential D β false true a) =
             (W₀ - W₁) • a)

variable {t : ℝ}
  {χ : CohomologyTwo (ModuleCat.of ℤ (Additive Floer.Kˣ))
    (TopCat.of (Fin 3 → UnitSphere))}
  {β : ∀ a, BackgroundBrane
    (TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) (vertexBlockLabels t a))
    (ModuleCat.of ℤ (Additive Floer.Kˣ)) χ}

/-- The fixed-product milestone is the constant-path special case of the revised one.
Its sole hypothesis is the complete old acceptance proposition. -/
theorem VertexBlockStripSliceAcceptance.toJt
    (h : VertexBlockStripSliceAcceptance t χ β) :
    VertexBlockStripSliceAcceptanceJt t χ β := by
  rcases h with ⟨ht, hsmall, D, J, μ, branes, p, hp, h⟩
  let := exponentFact hp
  rcases h with ⟨δ, flow, gap, hpair, hends, hzero, hboundary, hrest⟩
  have hshape : VertexBlockJtDatum t (D.pairData false true) := by
    rw [hpair]
    exact vertexBlockJtDatum_stripData t
  obtain ⟨h₀, h₁⟩ := vertexBlock_boundaryStructures_eq_product hshape hboundary
  exact ⟨ht, hsmall, D, J, μ, branes, p, hp, δ, flow, gap, hshape, h₀, h₁,
    hends, hzero, hboundary, hrest⟩

/-- Project the same actual weighted curved-square formula as in the old milestone.
The finite native carriers, both product disc structures and both actual endpoint
potentials are retained. The sole hypothesis is the complete revised acceptance. -/
theorem VertexBlockStripSliceAcceptanceJt.curvedSquare
    (h : VertexBlockStripSliceAcceptanceJt t χ β) :
    ∃ (D : Geometry (form := Floer.sphereProductForm (Fin 3)) (vertexBlockLabels t))
      (J : Bool → SmoothAlmostComplexStructure (Floer.sphereProductModel (Fin 3))
        (Fin 3 → UnitSphere))
      (μ : ∀ a, Floer.DiscClass (vertexBlockLabels t a) →+ ℤ),
      VertexBlockJtDatum t (D.pairData false true) ∧
      J false = Floer.V4.potentialProductStructure (Fin 3) ∧
      J true = Floer.V4.potentialProductStructure (Fin 3) ∧
      ∃ (finiteChords : Fintype (D.Generators false true))
        (finiteStrips : ∀ input output : D.Generators false true,
          Finite (D.Rigid ![false, true] (unaryInputs D false true input) output))
        (finiteLower : ∀ x : D.Generators false true, Finite
          (Floer.MaslovTwoEvaluationFiber (J false) (μ false)
            ⟨x.val Floer.chordStart, x.property.1⟩))
        (finiteUpper : ∀ x : D.Generators false true, Finite
          (Floer.MaslovTwoEvaluationFiber (J true) (μ true)
            ⟨x.val Floer.chordFinish, x.property.2.1⟩)) (W₀ W₁ : Floer.K),
        (letI := finiteLower
          ∀ x : D.Generators false true, Floer.discPotential (J false) (β false) (μ false)
            ⟨x.val Floer.chordStart, x.property.1⟩ = W₀) ∧
        (letI := finiteUpper
          ∀ x : D.Generators false true, Floer.discPotential (J true) (β true) (μ true)
            ⟨x.val Floer.chordFinish, x.property.2.1⟩ = W₁) ∧
        (letI := finiteChords
         letI := finiteStrips
         ∀ a : D.Generators false true →₀ Floer.K,
           nativeUnaryDifferential D β false true (nativeUnaryDifferential D β false true a) =
             (W₀ - W₁) • a) := by
  rcases h with ⟨_, _, D, J, μ, branes, p, hp, h⟩
  let := exponentFact hp
  rcases h with ⟨δ, flow, gap, hshape, h₀, h₁, _, _, _, _, _, _, _, hcounts⟩
  exact ⟨D, J, μ, hshape, h₀, h₁, hcounts⟩

end JainFirst.NativeInterface.V2

