module

public import JainFirst.Unconditional.NativeStripConvergence.FaceBuilding
public import JainFirst.NativeInterface.V2.UnaryStripRealizationGeometry
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.NativeInterface.V2.UnaryStripRealizationGeometry
import all JainFirst.NativeInterface.V2.UnaryConfigurationStripTopology
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.NativeInterface.V2.Rigid
import all JainFirst.Unconditional.NativeStripConvergence.FaceBuilding

/-! Read the *same* two actual native configurations as a contributing
positive face. The rigid points are their original orbit points,
not a new representative from an existential extraction. -/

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

private theorem represents_rigidTransport
    {X X' : Fin 2 → O} (hX : X = X')
    {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {x' : ∀ i : Fin 1, D.Generators (X' i.castSucc) (X' i.succ)}
    {z : D.Generators (X 0) (X (Fin.last 1))}
    {z' : D.Generators (X' 0) (X' (Fin.last 1))}
    (hx : HEq x x') (hz : HEq z z') (q : D.Rigid X x z)
    {c : BuildingComponent D J} (h : RepresentsOrbit D J X x z q.val c) :
    RepresentsOrbit D J X' x' z' (rigidTransport hX hx hz q).val c := by
  subst X'
  have heX := eq_of_heq hx
  subst x'
  have heZ := eq_of_heq hz
  subst z'
  exact h

/-- The output native moduli point of an actual unary configuration is
rigid if the actual corresponding physical strip class is isolated. -/
theorem native_config_rigid_of_strip_isolation
    {x z : D.Generators a b}
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a,b] d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    (d : PolygonDomain 1) (ha : IsClosed (L a)) (hb : IsClosed (L b))
    (u : D.Configurations ![a,b] (unaryInputs D a b x) z)
    (hi : IsOpen (Set.singleton (stripPoint (D.pairData a b) x z (unaryConfigurationStrip D a b x z hData u)))) :
    IsOpen (Set.singleton (moduliPoint D ![a,b] (unaryInputs D a b x) z u)) := by
  let e := unaryConfigurationModuliHomeomorph D a b x z hData d ha hb
  let q := moduliPoint D ![a,b] (unaryInputs D a b x) z u
  have he : e q = stripPoint (D.pairData a b) x z (unaryConfigurationStrip D a b x z hData u) := rfl
  have hEq : e ⁻¹' ({e q} : Set (Floer.StripModuli x z)) = {q} := by
    ext x'
    simp only [mem_preimage,mem_singleton_iff,e.injective.eq_iff]
  have heIso : IsOpen ({e q} : Set (Floer.StripModuli x z)) := he.symm ▸ hi
  exact Eq.mp (congrArg IsOpen hEq) (e.continuous.isOpen_preimage _ heIso)

/-- Exact realization of the positive native face by the two literal
components of the supplied building, including the original middle
chord and both original rigid orbit points. -/
theorem native_positive_face_realization_of_two_configurations
    (μ : ∀ a, DiscClass (L a) → ℤ)
    {input output middle : D.Generators a b}
    (outer : D.Configurations ![a,b] (unaryInputs D a b middle) output)
    (inner : D.Configurations ![a,b] (unaryInputs D a b input) middle)
    (hOuter : IsOpen (Set.singleton (moduliPoint D ![a,b] (unaryInputs D a b middle) output outer)))
    (hInner : IsOpen (Set.singleton (moduliPoint D ![a,b] (unaryInputs D a b input) middle inner)))
    {T : FullBuilding D J} (B : ParametrizedBuilding D J) (hB : Quotient.mk _ B = T)
    (hEdges : B.val.edges = 1)
    (h₀ : B.val.component 0 = configComponent D J outer)
    (h₁ : B.val.component ⟨1,by omega⟩ = configComponent D J inner) :
    ∃ f : Floer.V2.PositiveBroken D ![a,b] (unaryInputs D a b input) output,
      f.2.1.val = middle.val ∧
      FaceRealization D J μ ![a,b] (unaryInputs D a b input) output (.inl f) T := by
  let p : D.Rigid ![a,b] (unaryInputs D a b input) middle := ⟨_,hInner⟩
  let q : D.Rigid ![a,b] (unaryInputs D a b middle) output := ⟨_,hOuter⟩
  let v : Fin (B.val.edges+1) := ⟨1,by omega⟩
  let f := unaryFace middle p q
  have hp : RepresentsOrbit D J ![a,b] (unaryInputs D a b input) middle p.val
      (B.val.component v) := ⟨inner,rfl,h₁⟩
  have hq : RepresentsOrbit D J ![a,b] (unaryInputs D a b middle) output q.val
      (B.val.component 0) := ⟨outer,rfl,h₀⟩
  refine ⟨f,rfl,⟨B,hB,hEdges,v,0,fun h ↦ ?_,?_,?_⟩⟩
  · have hh := congrArg Fin.val h
    change (1:ℕ) = 0 at hh
    omega
  · exact represents_rigidTransport (unaryBlock_innerPath a b).symm
      (unaryBlock_innerTuple_heq input).symm HEq.rfl p hp
  · exact represents_rigidTransport (unaryBlock_outerPath a b).symm
      (unaryBlock_replaceTuple_heq input middle).symm (unaryBlock_outerOutput_heq output).symm q hq

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.native_config_rigid_of_strip_isolation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.native_config_rigid_of_strip_isolation

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.native_positive_face_realization_of_two_configurations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.native_positive_face_realization_of_two_configurations
