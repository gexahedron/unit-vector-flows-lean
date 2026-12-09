module

public import JainFirst.Unconditional.Final.DirectAnalytic
public import JainFirst.PaperFaithful.FiniteSmithGeneration
public import JainFirst.FormalTorusComparison
public import JainFirst.PaperFaithful.ClosedOpenJet
public import JainFirst.Unconditional.PSS.ProductInfinitesimalStrips
public import JainFirst.Unconditional.PSS.MixedTrineStrips
public import JainFirst.GraphPolynomialFlow
public import JainFirst.TrineSphereRestriction
public import JainFirst.SquareGraphWeights
public import JainFirst.PaperFaithful.FiniteTorusCounts
public import JainFirst.Unconditional.PSS.SelectedForwardCaps
public import JainFirst.Unconditional.PSS.CyclicTrineStrips
public import JainFirst.PaperFaithful.VertexWeights
public import JainFirst.J0TriangleMarkedIsolation
public import JainFirst.Unconditional.PSS.SelfNonzeroReduction
import all JainFirst.Unconditional.Final.DirectAnalytic
import all JainFirst.PaperFaithful.CO.GraphMaps
import all JainFirst.PaperFaithful.ClassesGeometry
import all JainFirst.PaperFaithful.ClassesNative
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V4.GraphCountConstruction
import all JainFirst.Floer.V4.Cards.Algebra3RootWiring
import all JainFirst.Floer.V4.Envelope
import all JainFirst.PaperFaithful.Coefficients
import all JainFirst.PaperFaithful.RootNative

/-! # Jain's first conjecture from the revision 6 torus-generation witnesses

For each graph and its prescribed lifts, use the two even self classes from §§4–5,
the finite jet of the source closed–open count and direct comparisons on torus twists.
The existence of the geometric data in `WitnessConstruction` is open.
-/

public noncomputable section

open CategoryTheory TauCeti JainFirst.Floer JainFirst.Floer.V3 JainFirst.PaperFaithful
open JainFirst.Unconditional JainFirst.AInfinityCategory.OneSidedTwistedComplex
open scoped Classical

namespace JainFirst.Simplified

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048
set_option quotPrecheck false

/-- The local conclusions consumed on the selected source category. -/
@[expose] def EvenSelfClasses {k : Type} [Field k] [CharP k 2] {G : V2.Label → V2.Label → Type}
    {deg : ∀ X Y, G X Y → ZMod 2} (C : AInfinityCategory (FloerCountData.cochainQuiver (R := k) deg)) : Prop :=
  Nontrivial ((C.homComplex .vertex .vertex).homology 0) ∧
    Nontrivial ((C.homComplex .edge .edge).homology 0)

/-- Transport the detected split vertex class and an even edge class to the literal
source self complexes using the graded continuation equivalences. -/
theorem evenSelfClasses_of_strip_models {k : Type} [Field k] [CharP k 2]
    {G : V2.Label → V2.Label → Type} {deg : ∀ X Y, G X Y → ZMod 2}
    (C : AInfinityCategory (FloerCountData.cochainQuiver (R := k) deg))
    {V E : Unit → Unit → Type} [∀ X Y, Fintype (V X Y)]
    {dv : ∀ X Y, V X Y → ZMod 2} {de : ∀ X Y, E X Y → ZMod 2}
    (Cv : AInfinityCategory (FloerCountData.cochainQuiver (R := k) dv))
    (Ce : AInfinityCategory (FloerCountData.cochainQuiver (R := k) de))
    (hv : PSS.SelfSurvivingClass dv Cv ()) (he : ∀ g, de () () g = 0) (hne : Nonempty (E () ()))
    (tv : (Cv.homComplex () ()).homology 0 ≃ₗ[k] (C.homComplex .vertex .vertex).homology 0)
    (te : (Ce.homComplex () ()).homology 0 ≃ₗ[k] (C.homComplex .edge .edge).homology 0) :
    EvenSelfClasses C := by
  let := PSS.homComplex_homology_zero_nontrivial_of_survivingClass dv Cv () hv
  let := PSS.homComplex_homology_zero_nontrivial_of_even de Ce () he (Classical.choice hne)
  exact ⟨tv.injective.nontrivial, te.injective.nontrivial⟩

/-- Curvature of each trine factor at the fixed product complex structure,
for the graph's actual incident weights and any lift of their background. -/
theorem trinePotential_eq_zero (i : ClassesInput) (v : Fin (Fintype.card i.Vertex))
    (β : Lift trinePair (trineSphereBackground (vertexWeights i.graph i.cubic i.weight v)))
    (p : triangle) :
    discPotential (L := triangle) triangleProductStructure β (fun B ↦ trineRelativeMaslov B) p = 0 :=
  j0R5_triangle_discPotential_product_eq_zero p β
    (vertexWeights_inverse_sum i.graph i.cubic i.weight i.vertexWeights v)

/-- Product strips through the all-index-two generator, with a choice of local coefficient test. -/
@[expose] def SelectedSplitModels (i : ClassesInput) {G : V2.Label → V2.Label → Type}
    {deg : ∀ X Y, G X Y → ZMod 2} (C : AInfinityCategory (FloerCountData.cochainQuiver (R := K) deg))
    (factor : Fin (Fintype.card i.Vertex) → (Fin 4 → K) → (Fin 4 → K) → Prop) : Prop :=
  let V := Fin (Fintype.card i.Vertex)
  let E := Fin (Fintype.card i.Edge)
  ∃ (dv : (V → Fin 4) → ZMod 2) (de : (E → Fin 2) → ZMod 2)
    (Cv : AInfinityCategory (FloerCountData.cochainQuiver (R := K) (fun (_ _ : Unit) => dv)))
    (Ce : AInfinityCategory (FloerCountData.cochainQuiver (R := K) (fun (_ _ : Unit) => de)))
    (outgoing incoming : V → Fin 4 → K),
    (∀ v, factor v (outgoing v) (incoming v)) ∧
    PSS.SelectedProductStrips _ Cv () (Equiv.refl _) outgoing incoming ∧
    dv (fun _ => 2) = 0 ∧ (∀ x, de x = 0) ∧
    Nonempty ((Cv.homComplex () ()).homology 0 ≃ₗ[K] (C.homComplex .vertex .vertex).homology 0) ∧
    Nonempty ((Ce.homComplex () ()).homology 0 ≃ₗ[K] (C.homComplex .edge .edge).homology 0)

theorem evenSelfClasses_of_selectedSplitModels (i : ClassesInput) {G : V2.Label → V2.Label → Type}
    {deg : ∀ X Y, G X Y → ZMod 2} (C : AInfinityCategory (FloerCountData.cochainQuiver (R := K) deg))
    {factor} (h : SelectedSplitModels i C factor)
    (vanish : ∀ v out inc, factor v out inc → (∀ j, out j = 0) ∧ (∀ j, inc j = 0)) :
    EvenSelfClasses C := by
  obtain ⟨dv, de, Cv, Ce, outgoing, incoming, hfactor, hsplit, hv, he, ⟨tv⟩, ⟨te⟩⟩ := h
  apply evenSelfClasses_of_strip_models C Cv Ce _ he ⟨fun _ => 0⟩ tv te
  exact PSS.survivingClass_of_selectedTrineStrips _ Cv () (Equiv.refl _) outgoing incoming hsplit
    (fun v => vanish v _ _ (hfactor v)) hv

/-- Compatibility with the double-cover height comparison. -/
@[expose] def SplitStripModels (i : ClassesInput) {G : V2.Label → V2.Label → Type}
    {deg : ∀ X Y, G X Y → ZMod 2} (C : AInfinityCategory (FloerCountData.cochainQuiver (R := K) deg)) : Prop :=
  SelectedSplitModels i C fun v out inc =>
    ∃ (β : Lift trinePair (trineSphereBackground (vertexWeights i.graph i.cubic i.weight v))) (p : triangle),
      PSS.CyclicTrineStrips (discPotential (L := triangle) triangleProductStructure β trineRelativeMaslov p) out inc

theorem evenSelfClasses_of_splitStripModels (i : ClassesInput) {G : V2.Label → V2.Label → Type}
    {deg : ∀ X Y, G X Y → ZMod 2} (C : AInfinityCategory (FloerCountData.cochainQuiver (R := K) deg))
    (h : SplitStripModels i C) : EvenSelfClasses C := by
  apply evenSelfClasses_of_selectedSplitModels i C h
  rintro v out inc ⟨β, p, ht⟩
  exact ht.vanish (trinePotential_eq_zero i v β p)

/-- Mixed strips in each vertex factor, with ordinary coefficients on exactly the
row and column used by the product. Labels and curvature use the same local lift. -/
@[expose] def MixedSplitModels (i : ClassesInput) {G : V2.Label → V2.Label → Type}
    {deg : ∀ X Y, G X Y → ZMod 2} (C : AInfinityCategory (FloerCountData.cochainQuiver (R := K) deg)) : Prop :=
  SelectedSplitModels i C fun v out inc =>
    ∃ (β : Lift trinePair (trineSphereBackground (vertexWeights i.graph i.cubic i.weight v))) (p : triangle)
      (D : Module.End K (Fin 4 →₀ K)),
      PSS.MixedTrineStrips β (discPotential (L := triangle) triangleProductStructure β trineRelativeMaslov p) D ∧
      (∀ j, out j = D (Finsupp.single 2 1) j) ∧ (∀ j, inc j = D (Finsupp.single j 1) 2)

theorem evenSelfClasses_of_mixedSplitModels (i : ClassesInput) {G : V2.Label → V2.Label → Type}
    {deg : ∀ X Y, G X Y → ZMod 2} (C : AInfinityCategory (FloerCountData.cochainQuiver (R := K) deg))
    (h : MixedSplitModels i C) : EvenSelfClasses C := by
  apply evenSelfClasses_of_selectedSplitModels i C h
  rintro v out inc ⟨β, p, D, hm, hout, hin⟩
  have hz := PSS.MixedTrineStrips.differential_zero β hm (trinePotential_eq_zero i v β p)
  constructor <;> intro j <;> simp [hout, hin, hz]

/-- The factor complexes use the four ordered chords of the small Hamiltonian. -/
@[expose] def trineChordDegree (_ _ : Unit) (j : Fin 4) : ZMod 2 := j.val

/-- Count forward caps on the three low inputs and isolated product strips.
All factor coefficients and all continuation maps refer to these self complexes. -/
@[expose] def ForwardSplitModels (i : ClassesInput) {G : V2.Label → V2.Label → Type}
    {deg : ∀ X Y, G X Y → ZMod 2} (C : AInfinityCategory (FloerCountData.cochainQuiver (R := K) deg)) : Prop :=
  let V := Fin (Fintype.card i.Vertex)
  let E := Fin (Fintype.card i.Edge)
  ∃ (F : V → AInfinityCategory (FloerCountData.cochainQuiver (R := K) trineChordDegree))
    (dv : (V → Fin 4) → ZMod 2) (de : (E → Fin 2) → ZMod 2)
    (Cv : AInfinityCategory (FloerCountData.cochainQuiver (R := K) (fun (_ _ : Unit) => dv)))
    (Ce : AInfinityCategory (FloerCountData.cochainQuiver (R := K) (fun (_ _ : Unit) => de)))
    (gauge : (V → Fin 4) → Kˣ),
    (∀ v, ∃ β : Lift trinePair (trineSphereBackground (vertexWeights i.graph i.cubic i.weight v)),
      PSS.SelectedForwardCaps β (PSS.selfDifferential trineChordDegree (F v) ())) ∧
    (∀ x y, ((∀ v, x v = 0 ∨ x v = 2) ∨ (∀ v, y v = 0 ∨ y v = 2)) →
      PSS.selfDifferential _ Cv () (Finsupp.single x 1) y =
      (gauge x : K) * (gauge y : K)⁻¹ *
        PSS.splitCoeff (fun v j l => PSS.selfDifferential trineChordDegree (F v) () (PSS.trineChord j) l) x y) ∧
    (∀ x, (∀ v, x v = 0 ∨ x v = 2) → dv x = 0) ∧ (∀ x, de x = 0) ∧
    Nonempty ((Cv.homComplex () ()).homology 0 ≃ₗ[K] (C.homComplex .vertex .vertex).homology 0) ∧
    Nonempty ((Ce.homComplex () ()).homology 0 ≃ₗ[K] (C.homComplex .edge .edge).homology 0)

theorem evenSelfClasses_of_forwardSplitModels (i : ClassesInput) {G : V2.Label → V2.Label → Type}
    {deg : ∀ X Y, G X Y → ZMod 2} (C : AInfinityCategory (FloerCountData.cochainQuiver (R := K) deg))
    (h : ForwardSplitModels i C) : EvenSelfClasses C := by
  obtain ⟨F, dv, de, Cv, Ce, gauge, caps, split, grade, even, ⟨tv⟩, ⟨te⟩⟩ := h
  let D v := PSS.selfDifferential trineChordDegree (F v) ()
  choose β hβ using caps
  have det := fun v => PSS.evenDetector_of_threeCycles (D v) ((hβ v).threeCycles (β v)
      (vertexWeights_inverse_sum i.graph i.cubic i.weight i.vertexWeights v))
  choose c l hc hl hcl hs ht using det
  have hv := PSS.homComplex_homology_zero_nontrivial_of_split_on_support _ Cv () (Equiv.refl _) gauge
    (fun v j y => D v (PSS.trineChord j) y) c l (fun x y hxy => split x y
      (hxy.imp (fun hx v => hs v (x v) (hx v)) (fun hy v => ht v (y v) (hy v)))) hc hl hcl
    (fun x hx => grade x (fun v => hs v (x v) (hx v)))
  have he := PSS.homComplex_homology_zero_nontrivial_of_even _ Ce () even (fun _ => 0)
  exact ⟨tv.injective.nontrivial, te.injective.nontrivial⟩

/-- The vertex comparison is made directly on the full product with the graph's
prescribed lift. The all-even edge model and both graded continuations are retained. -/
@[expose] def ProductSelfModels (i : ClassesInput) {G : V2.Label → V2.Label → Type}
    {deg : ∀ X Y, G X Y → ZMod 2} (C : AInfinityCategory (FloerCountData.cochainQuiver (R := K) deg)) : Prop :=
  let V := Fin (Fintype.card i.Vertex)
  let E := Fin (Fintype.card i.Edge)
  ∃ (dv : (V → Fin 4) → ZMod 2) (de : (E → Fin 2) → ZMod 2)
    (Cv : AInfinityCategory (FloerCountData.cochainQuiver (R := K) (fun (_ _ : Unit) => dv)))
    (Ce : AInfinityCategory (FloerCountData.cochainQuiver (R := K) (fun (_ _ : Unit) => de))),
    PSS.ProductInfinitesimalStrips (n := 3)
      (fun B => (↑(Additive.toMul (i.vertexLift.evaluate B) : Kˣ) : K)) (PSS.selfDifferential _ Cv ()) ∧
    dv (fun _ => 0) = 0 ∧ (∀ x, de x = 0) ∧
    Nonempty ((Cv.homComplex () ()).homology 0 ≃ₗ[K] (C.homComplex .vertex .vertex).homology 0) ∧
    Nonempty ((Ce.homComplex () ()).homology 0 ≃ₗ[K] (C.homComplex .edge .edge).homology 0)

theorem evenSelfClasses_of_productSelfModels (i : ClassesInput) {G : V2.Label → V2.Label → Type}
    {deg : ∀ X Y, G X Y → ZMod 2} (C : AInfinityCategory (FloerCountData.cochainQuiver (R := K) deg))
    (h : ProductSelfModels i C) : EvenSelfClasses C := by
  obtain ⟨dv,de,Cv,Ce,mixed,hv,he,⟨tv⟩,⟨te⟩⟩ := h
  apply evenSelfClasses_of_strip_models C Cv Ce _ he ⟨fun _ => 0⟩ tv te
  apply PSS.survivingClass_of_generator _ Cv () _ hv <;> intros <;> simp [mixed.differential_zero]

section Graph

variable (i : ClassesInput)
  (D : FloerGeometry (form := sphereProductForm (Dart i.Edge)) (V2.decoratedLabels i.graph))
  (fG : ∀ X Y, Fintype (D.Generators X Y))
  (fS : PositiveRigidFiniteness (V2.pullbackGeometry D (some : V2.Label → Option V2.Label)))

local notation "G" => i.graph
local notation "q" => i.weight
local notation "βV" => i.vertexLift
local notation "βE" => i.edgeLift
local notation "S" => V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
local notation "χ" => CO.sourceCharacter G q βV βE

@[expose] def graphPair : Bool → V2.Label
  | false => .vertex
  | true => .edge

/-- The vertex-product strip comparison, raw source jet and direct matrices of finite
torus twists all use the chosen source category and its prescribed weights. -/
@[expose] def WitnessesAt : Prop :=
  letI := fG
  letI : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y => fG (some X) (some Y)
  ∃ pole : Dart i.Edge → UnitSphere, ∀ (hd : CountParity S fS) (hb : WeightedBoundary S fS χ),
    let C := monotoneCategory S fS χ hd hb
    ProductSelfModels i C ∧ CountedGeneration S (CO.quantumIncidence pole) ∅ χ C .torus
      (SourceClosedOpenJet (fun j => (q j : K)) (criticalRoots q)) ∧
      DirectTorusModel C .torus (Fintype.card (Dart i.Edge))

/-- The torus split-generates by its counted closed–open jet. The two graph
retracts then have a nonzero formal matrix corner, giving an intersection. -/
theorem intersection_of_witnessesAt
    (hg : V2.BubbleInclusiveGluing (S) (fun _ ↦ V4.potentialProductStructure (Dart i.Edge))
      (pullbackSourceMaslov G i.cubic))
    (hd : CountParity S fS) (hzero : V4.DisjointPairHamiltonian G D)
    (h : WitnessesAt i D fG fS) :
    (i.graph.vertexConstraint ∩ Graph.edgeConstraint i.Edge).Nonempty := by
  let := fG
  let : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y => fG (some X) (some Y)
  let : ∀ X (p : (V2.decoratedLabels G ∘ some) X),
      Finite (MaslovTwoEvaluationFiber (V4.potentialProductStructure (Dart i.Edge))
        (pullbackSourceMaslov G i.cubic X) p) := by
    intro X p
    convert sourceDiscFinite G i.cubic X (sourcePointOriginal G X p) using 1; rfl
  have zero (X : V2.Label) (p : (V2.decoratedLabels G ∘ some) X) :
      ringEndpointPotential (fun _ ↦ V4.potentialProductStructure (Dart i.Edge))
        (pullbackSourceMaslov G i.cubic) (sourceWeight G q βV βE) X p = 0 := by
    convert sourceEndpointPotential_zero G i.cubic q i.vertexWeights βV βE X
      (sourcePointOriginal G X p) using 1; rfl
  have hb : WeightedBoundary S fS χ := ringWeightedBoundary_of_gluing S fS
    (fun _ ↦ V4.potentialProductStructure (Dart i.Edge)) (pullbackSourceMaslov G i.cubic)
    (sourceWeight G q βV βE) hg (fun X Y z ↦ (zero X ⟨z.val chordStart, z.property.1⟩).trans
      (zero Y ⟨z.val chordFinish, z.property.2.1⟩).symm)
  let C := monotoneCategory S fS χ hd hb
  obtain ⟨pole, hrest⟩ := h
  obtain ⟨hlocal, hcount, hmodel⟩ := hrest hd hb
  obtain ⟨U, hgen⟩ := splitGenerates_of_countedGeneration S (CO.quantumIncidence pole) ∅ χ C .torus _
    (fun F => sourceClosedOpenJet_injective _ _ F (criticalRoots_sq q)) hcount
  obtain ⟨hv, he⟩ := evenSelfClasses_of_productSelfModels i C hlocal
  have hmixed := mixed_of_direct_formal_retracts C .torus _ graphPair U hgen hmodel (by
      intro b
      cases b
      · let := hv
        exact (C.homComplexHomologyEquiv .vertex .vertex 0).injective.nontrivial
      · let := he
        exact (C.homComplexHomologyEquiv .edge .edge 0).injective.nontrivial)
  by_contra hn
  exact hn (intersection_of_nontrivial S fS χ hd hb .vertex .edge (hzero hn) hmixed)

end Graph

/-- Geometry is needed only for square weights coming from one finite circulation.
The prescribed graph lifts and every native operation use that same background. -/
@[expose] def WitnessConstruction : Prop :=
  ∀ i : ClassesInput,
    (∃ f : i.Edge → (Graph.WeightField i.Edge)ˣ,
      (∀ v, i.graph.divergence (fun e => (f e : Graph.WeightField i.Edge)) v = 0) ∧
      i.weight = Graph.graphSquare f) →
    ∃ (D : FloerGeometry (form := sphereProductForm (Dart i.Edge)) (V2.decoratedLabels i.graph))
      (fG : ∀ X Y, Fintype (D.Generators X Y)),
      let S := V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
      ∃ hS : ConsumedCompactificationAcceptance S (fun _ => V4.potentialProductStructure (Dart i.Edge))
          (pullbackSourceMaslov i.graph i.cubic),
        let fS := positiveRigidFiniteness_of_consumedCompactification _ _ _ hS
        CountParity S fS ∧ V4.DisjointPairHamiltonian i.graph D ∧ WitnessesAt i D fG fS

/-- The conditional v2 endpoint with the original multigraph target. -/
theorem jainFirstConjecture_of_witnesses (h : WitnessConstruction) : JainFirstConjecture := by
  apply jainFirst_of_small
  intro V E _ _ G hb
  apply G.exists_unitFlow_of_cubic hb
  intro V E fV fE G hlo hc hbridge
  cases isEmpty_or_nonempty E with
  | inl hE =>
    let := hE
    exact ⟨fun e => isEmptyElim e, fun e => isEmptyElim e, fun _ => by simp [Graph.divergence]⟩
  | inr hE =>
    let := hE
    obtain ⟨f, hf⟩ := G.exists_finite_weightFlow hbridge
    let q := Graph.graphSquare f
    have hedge (e : E) : q (e, false) = q (e, true) := rfl
    have hv (v : V) : letI := Fintype.ofFinite (G.Incident v)
        ∑ d : G.Incident v, ((q d.val : K)⁻¹) = 0 := by
      let := Fintype.ofFinite (G.Incident v)
      exact G.graphSquare_vertex f hf v
    obtain ⟨⟨βV⟩, ⟨βE⟩, _⟩ := exists_graph_lifts G hc q hedge hv
    let i : ClassesInput := ⟨V, E, fV, fE, hE, G, hlo, hc, q, hedge, hv, βV, βE⟩
    obtain ⟨D, fG, hS, hd, hzero, hw⟩ := h i ⟨f, hf, rfl⟩
    exact G.sphereIntersection_iff.mp (intersection_of_witnessesAt i D fG _
      (bubbleInclusive_of_consumedCompactification _ _ _ hS) hd hzero hw)

end JainFirst.Simplified
