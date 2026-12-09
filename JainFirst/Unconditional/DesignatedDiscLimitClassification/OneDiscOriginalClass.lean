module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning
public import JainFirst.Unconditional.DiscFaceBuildings.Data
public import JainFirst.NativeInterface.V2.NormalizedActualUnaryStripConversion
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.NativeInterface.V2.UnaryMarkedDataReadback

/-! The one-disc shape carries the integral class of its actual disc.
The proof works before the outgoing-root carrier correction, and does
not identify quotients with differently rooted components. -/

@[expose] public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer Floer.UnaryStrip JainFirst.NativeInterface.V2
open JainFirst.Unconditional.DiscFaceBuildings JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

theorem NativeOneDiscShape.class_eq_original_disc
    {B : ParametrizedBuilding D J} {a b k : O}
    {d : HolomorphicDisc I (L k) (J k)} {vDisc : Fin (B.val.edges+1)}
    (A : NativeOneDiscShape B a b k d vDisc) (hData : UnaryMarkedStripData D) :
    B.class D J = JainFirst.PolygonClass.disc (X := TopCat.of M) L k d.val.relClass := by
  let R := A.strip
  have hState :
      ((⟨UnaryStrip.polygonData (D.pairData a b) R.domain,
          explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) R.domain)⟩,
        (![b,a],unaryEndPaths R.input R.output)) : LabelState (form := form) O R.domain) =
      (unaryMarkedData D ![a,b] R.domain,
        (FloerGeometry.sideLabels ![a,b],D.endPaths ![a,b] (unaryInputs D a b R.input) R.output)) :=
    Prod.ext (hData a b R.domain).symm
      (Prod.ext (unary_sideLabels_eq a b).symm (unary_endPaths_eq D a b R.input R.output).symm)
  obtain ⟨_,hE,hClass⟩ := labelCarrier_cast (L := L) hState.symm R.filled
  have hE₀ : R.filled.solution.energy = 0 := R.energy.symm.trans A.main_energy_zero
  have h₀ : R.filled.normalizedPolygonClassWithLabels L (FloerGeometry.sideLabels ![a,b]) = 0 :=
    hClass.symm.trans
      (normalizedActualUnaryClass_eq_zero_of_zeroEnergy D a b R.domain _ (hE.trans hE₀))
  rw [A.unchanged_integral_class, R.actual, A.disc_component]
  change R.filled.normalizedPolygonClassWithLabels L (FloerGeometry.sideLabels ![a,b]) + _ = _
  rw [h₀,zero_add]; rfl

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape.class_eq_original_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape.class_eq_original_disc
