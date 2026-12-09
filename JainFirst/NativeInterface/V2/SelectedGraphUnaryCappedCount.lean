module

public import JainFirst.NativeInterface.V2.MonotoneUnaryCappedCount
public import JainFirst.NativeInterface.V2.SelectedGraphUnaryRealization
public import JainFirst.PaperFaithful.Pearl.GraphSourceSelfDiscCount

/-! Read the selected global source differential in the actual capped
isolated-strip moduli and the original source chord gauge. -/

public noncomputable section

open TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer SplitProduct PaperFaithful PaperFaithful.Pearl

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

set_option allowUnsafeReducibility true in
attribute [local reducible] FloerCountData.cochainQuiver ParityLinearQuiver.ofHom

variable {V E : Type} [Fintype V] [Fintype E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (q : Dart E → Kˣ) (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
  (pair : Option Floer.V2.Label → Option Floer.V2.Label →
    StripData (sphereProductForm (Dart E)))
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hJ : (sphereProductForm (Dart E)).Compatible J)
  (degree : ∀ a b, HamiltonianChord (pair a b)
    (Floer.V2.decoratedLabels G a) (Floer.V2.decoratedLabels G b) → ZMod 2)
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  (η : ℕ → A → ℂ → (Dart E → UnitSphere) → ℂ →L[ℝ] ℝ)
  (hη : ∀ r v, ContMDiff (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod (sphereProductModel (Dart E)))) 𝓘(ℝ) ∞
    (fun b : A × ℂ × (Dart E → UnitSphere) ↦ η r b.1 b.2.1 b.2.2 v))
  (parameter : A)

local notation "O" => Floer.V2.Label
local notation "L" => (Floer.V2.decoratedLabels G ∘ (some : O → Option O))
local notation "Selected" =>
  blockSeedParameterGeometry η hη (blockFloerGeometry pair J hJ degree) parameter
local notation "S" => Floer.V2.pullbackGeometry (Selected) (some : O → Option O)
local notation "χ" => V4.pinnedSourceWeight G q βV βE (criticalLift G q)

/-- The actual Hom differential of the selected source has the capped
physical isolated-strip count with the original relative-brane evaluation. -/
theorem selectedGraph_sourceHomComplex_unary_entry_cappedStripCount
    (fG : ∀ a b, Fintype ((Selected).Generators a b))
    (fS : Floer.V3.PositiveRigidFiniteness (S)) (hdegree : Floer.V3.CountParity (S) fS) :
    let : ∀ a b, Fintype ((S).Generators a b) := fun a b ↦ fG (some a) (some b)
    ∀ (hboundary : Floer.V3.WeightedBoundary (S) fS χ)
      (a : O) (input output : (S).Generators a a) {p : ZMod 2}
      (hp : (S).degree a a input = p),
      let C := Floer.V3.monotoneCategory (S) fS χ hdegree hboundary
      let caps := graphSourceSelfChordReferenceCap G φ (Selected) a
      let h := selectedGraph_sourceUnaryStripRealization G φ pair J hJ degree η hη parameter a a
      let := positiveRigidFiniteness_selfStrip (S) fS a input output h
      let c := selfIsolatedStripCappedClass ((S).pairData a a) (L a) caps input output
      let e : ((FloerCountData.cochainQuiver (R := K) (S).degree).grading a a).piece p :=
        ⟨Finsupp.single input 1, Finsupp.single_mem_supported K 1
          (show input ∈ {g | (S).degree a a g = p} from hp)⟩
      (show ((FloerCountData.cochainQuiver (R := K) (S).degree).grading a a).piece (p + 1) from
        (C.homComplex a a).d p (p + 1) e).val output =
        weightedCount (fun u ↦ transportDiscClass (congrFun (V4.decoratedLabels_some G) a) (c u))
          (characterValue ((Floer.V2.sourceLifts G q βV βE (criticalLift G q) a).evaluate.toAddMonoidHom)) *
          (characterValue χ ((caps input).polygonClass L a) *
            (characterValue χ ((caps output).polygonClass L a))⁻¹) := by
  dsimp only
  intro hboundary a input output p hp
  let : ∀ a b, Fintype ((S).Generators a b) := fun a b ↦ fG (some a) (some b)
  let caps := graphSourceSelfChordReferenceCap G φ (Selected) a
  have h := selectedGraph_sourceUnaryStripRealization G φ pair J hJ degree η hη parameter a a
  let := positiveRigidFiniteness_selfStrip (S) fS a input output h
  let c := selfIsolatedStripCappedClass ((S).pairData a a) (L a) caps input output
  have hCount := monotoneCategory_homComplex_unary_entry_cappedStripCount (S) fS χ
    hdegree hboundary a caps input output h hp
  exact hCount.trans (congrArg (fun s : K ↦ s * (characterValue χ ((caps input).polygonClass L a) *
    (characterValue χ ((caps output).polygonClass L a))⁻¹))
    (graphSourceSelfDisc_weightedCount G a q βV βE c))

end JainFirst.NativeInterface.V2
