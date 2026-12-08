module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.OrbitChain
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.PositiveFaceReadback
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.V2.Rigid
import all JainFirst.Unconditional.NativeStripConvergence.FaceBuilding

/-! Equality in the full native geometric quotient, for the same two
literal index-one representatives, not a new extraction of a nearby face. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction
open JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {a b : O}

/-- The literal two-level limit is equal in the native geometric quotient
to the canonical positive face of its actual two rigid orbits. -/
theorem native_canonical_positive_face_of_two_configurations
    (μ : ∀ a, DiscClass (L a) → ℤ) (hU : UnaryComponentStable D J)
    (hD : UnaryMarkedStripData D) {input output middle : D.Generators a b}
    (outer : D.Configurations ![a,b] (unaryInputs D a b middle) output)
    (inner : D.Configurations ![a,b] (unaryInputs D a b input) middle)
    (hOuter : IsOpen (Set.singleton (moduliPoint D ![a,b] (unaryInputs D a b middle) output outer)))
    (hInner : IsOpen (Set.singleton (moduliPoint D ![a,b] (unaryInputs D a b input) middle inner)))
    {T : FullBuilding D J} (B : ParametrizedBuilding D J) (hB : Quotient.mk _ B = T)
    (hEdges : B.val.edges = 1)
    (h₀ : B.val.component 0 = configComponent D J outer)
    (h₁ : B.val.component ⟨1,by omega⟩ = configComponent D J inner)
    (hParent : ∀ e, B.val.parent e = e.castSucc)
    (hLink : ∀ e, B.val.link e = .breaking 1 0) :
    ∃ f : Floer.V2.PositiveBroken D ![a,b] (unaryInputs D a b input) output,
      f.2.1.val = middle.val ∧
      T = positiveFaceBuilding D J ![a,b] (unaryInputs D a b input) output hU f ∧
      FaceRealization D J μ ![a,b] (unaryInputs D a b input) output (.inl f) T := by
  let p : D.Rigid ![a,b] (unaryInputs D a b input) middle := ⟨_,hInner⟩
  let q : D.Rigid ![a,b] (unaryInputs D a b middle) output := ⟨_,hOuter⟩
  let f := unaryFace middle p q
  let y : Fin 3 → D.Generators a b := ![output,middle,input]
  have hC : B = stripChainBuilding D J hU (N := 1) y (faceLevels outer inner) := by
    apply eq_stripChainBuilding_of_components hU y (faceLevels outer inner) B hEdges ?_ hParent hLink
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
  have hQ : T = positiveFaceBuilding D J ![a,b] (unaryInputs D a b input) output hU f := by
    dsimp only [f]
    rw [positiveFaceBuilding_unaryFace D J hU middle p q, ← hB, hC]
    apply stripChainBuilding_quotient_eq_of_orbits hU hD y
    intro i
    fin_cases i
    · exact (moduliPoint_orbitRep D (rigidPoint D _ _ _ q)).symm
    · exact (moduliPoint_orbitRep D (rigidPoint D _ _ _ p)).symm
  refine ⟨f,rfl,hQ,?_⟩
  rw [hQ]
  exact positiveFace_faceRealization D J ![a,b] (unaryInputs D a b input) output μ hU f

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.native_canonical_positive_face_of_two_configurations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.native_canonical_positive_face_of_two_configurations
