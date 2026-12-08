module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.OrbitGauge
public import JainFirst.Unconditional.NativeStripConvergence.FaceBuilding
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Unconditional.Extraction.StripChain

/-! Descend the literal componentwise native orbit gauges to the geometry
of the entire rooted ordered chain. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {a b : O}

/-- Equal native unary strip orbits produce exactly equal full
buildings, using their geometric gauges on the literal ordered chain. -/
theorem stripChainBuilding_quotient_eq_of_orbits
    (hU : UnaryComponentStable D J) (hD : UnaryMarkedStripData D) {N : ℕ}
    (y : Fin (N+2) → D.Generators a b) (u v : ChainLevels D y)
    (h : ∀ i, moduliPoint D ![a,b] (unaryInputs D a b (y i.succ)) (y i.castSucc) (u i) =
      moduliPoint D ![a,b] (unaryInputs D a b (y i.succ)) (y i.castSucc) (v i)) :
    Quotient.mk (buildingSetoid D J) (stripChainBuilding D J hU y u) =
      Quotient.mk (buildingSetoid D J) (stripChainBuilding D J hU y v) := by
  let g (i : Fin (N+1)) : NativeUnaryOrbitGauge (configComponent D J (u i))
      (configComponent D J (v i)) :=
    Classical.choice (nativeUnaryOrbitGauge_of_relation hD (u i) (v i) (Quotient.exact (h i)))
  apply Quotient.sound
  change Relation.EqvGen (BuildingReparametrizes D J) _ _
  apply Relation.EqvGen.rel
  refine ⟨Equiv.refl _,fun i ↦ (g i).gauge,rfl,fun i ↦ (g i).source,
    fun i ↦ (g i).map,fun i ↦ (g i).side,fun i ↦ (g i).ends,
    fun i ↦ (g i).endPoint,fun i ↦ (g i).equation,fun i ↦ ⟨i,rfl,rfl,rfl,rfl⟩,?_,?_⟩
  · exact Finset.sum_congr rfl fun i _ ↦ (g i).energy
  · exact Finset.sum_congr rfl fun i _ ↦ (g i).class_eq

/-- The given native parametrized building is the actual chain once
its real components and flags are known. No representative is changed. -/
theorem eq_stripChainBuilding_of_components
    (hU : UnaryComponentStable D J) {N : ℕ}
    (y : Fin (N+2) → D.Generators a b) (v : ChainLevels D y)
    (B : ParametrizedBuilding D J) (hN : B.val.edges = N)
    (hComponents : ∀ i : Fin (N+1), B.val.component (Fin.cast (congrArg Nat.succ hN).symm i) =
      configComponent D J (v i))
    (hParent : ∀ e, B.val.parent e = e.castSucc)
    (hLink : ∀ e, B.val.link e = .breaking 1 0) : B = stripChainBuilding D J hU y v := by
  rcases B with ⟨⟨n,comps,parents,links⟩,hValid⟩
  dsimp only at hN hComponents hParent hLink
  subst n
  have hc : comps = fun i ↦ configComponent D J (v i) := funext fun i ↦ hComponents i
  have hp : parents = Fin.castSucc := funext hParent
  have hl : links = fun _ ↦ .breaking 1 0 := funext hLink
  apply Subtype.ext
  change FullBuildingData.mk N comps parents links = _
  rw [hc,hp,hl]; rfl

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.stripChainBuilding_quotient_eq_of_orbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.stripChainBuilding_quotient_eq_of_orbits
