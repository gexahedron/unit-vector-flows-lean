module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.PositiveFaceReadback
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.UnaryPresentation

/-! Feed the two literal presented components into the native positive
face realization, with only casts along the proved full-chord
identities. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction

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

private def castConfiguration {i o i' o' : D.Generators a b}
    (hi : i = i') (ho : o = o')
    (u : D.Configurations ![a,b] (unaryInputs D a b i) o) :
    D.Configurations ![a,b] (unaryInputs D a b i') o' := hi ▸ ho ▸ u

private theorem castConfiguration_properties {i o i' o' : D.Generators a b}
    (hi : i = i') (ho : o = o')
    (u : D.Configurations ![a,b] (unaryInputs D a b i) o)
    (hu : IsOpen (Set.singleton (moduliPoint D ![a,b] (unaryInputs D a b i) o u))) :
    configComponent D J (castConfiguration hi ho u) = configComponent D J u ∧
      IsOpen (Set.singleton (moduliPoint D ![a,b] (unaryInputs D a b i') o'
        (castConfiguration hi ho u))) := by
  subst i' o'
  exact ⟨rfl,hu⟩

/-- The presented, oriented two-level building realizes its exact
positive face. The middle chord is the literal incoming chord of the
outer level, equal to the full outgoing chord of the inner level. -/
theorem native_positive_face_of_two_presented_levels
    (μ : ∀ a, DiscClass (L a) → ℤ)
    {input output : D.Generators a b}
    {T : FullBuilding D J} (B : ParametrizedBuilding D J) (hT : Quotient.mk _ B = T)
    (hN : B.val.edges = 1)
    (C : ∀ i,UnaryComponentPresentation a b (B.val.component i))
    (hOut : output = (C 0).output)
    (hIn : (C (Fin.last B.val.edges)).input = input)
    (hMatch : ∀ e : Fin B.val.edges,(C e.castSucc).input = (C e.succ).output)
    (hRigid : ∀ i,IsOpen (Set.singleton (moduliPoint D ![a,b] (unaryInputs D a b (C i).input)
      (C i).output (C i).configuration))) :
    ∃ f : Floer.V2.PositiveBroken D ![a,b] (unaryInputs D a b input) output,
      f.2.1.val = (C 0).input.val ∧
      FaceRealization D J μ ![a,b] (unaryInputs D a b input) output (.inl f) T := by
  let e : Fin B.val.edges := ⟨0,by omega⟩
  let v : Fin (B.val.edges+1) := ⟨1,by omega⟩
  have hv : v = Fin.last B.val.edges := Fin.ext hN.symm
  have hI : (C v).input = input := by rw [hv,hIn]
  have hM : (C 0).input = (C v).output := hMatch e
  let outer := castConfiguration rfl hOut.symm (C 0).configuration
  let inner := castConfiguration hI hM.symm (C v).configuration
  obtain ⟨hO,ho⟩ := castConfiguration_properties (J := J) rfl hOut.symm
    (C 0).configuration (hRigid 0)
  obtain ⟨hR,hr⟩ := castConfiguration_properties (J := J) hI hM.symm
    (C v).configuration (hRigid v)
  exact native_positive_face_realization_of_two_configurations μ outer inner ho hr B hT hN
    ((C 0).exact_component.trans hO.symm) ((C v).exact_component.trans hR.symm)

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.native_positive_face_of_two_presented_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.native_positive_face_of_two_presented_levels
