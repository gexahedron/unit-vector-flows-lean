module

public import JainFirst.Unconditional.EquationData.ConsumerFit

/-!
# Axiom audit of action `equation-convergence--physical-data`

Every public theorem of `Translation.lean`, `Main.lean` and `ConsumerFit.lean` depends only on the
three standard axioms. The `example`s confirm that each interface statement of `Interfaces.lean` is
proved with exactly that statement and no further hypothesis.
-/

/--
info: 'JainFirst.Unconditional.EquationData.tendstoUniformlyOn_of_forall_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationData.tendstoUniformlyOn_of_forall_eqOn

/--
info: 'JainFirst.Unconditional.EquationData.levelGaugeInvariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationData.levelGaugeInvariant

/--
info: 'JainFirst.Unconditional.EquationData.levelGaugeDataConverges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationData.levelGaugeDataConverges

/--
info: 'JainFirst.Unconditional.EquationData.principalWindowDataConverges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationData.principalWindowDataConverges

/--
info: 'JainFirst.Unconditional.EquationData.stripReadingDataConverges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationData.stripReadingDataConverges

/--
info: 'JainFirst.Unconditional.EquationData.memberChartStructureConverges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationData.memberChartStructureConverges

/--
info: 'JainFirst.Unconditional.EquationData.smoothBuildingLocus_subset_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationData.smoothBuildingLocus_subset_surface

/--
info: 'JainFirst.Unconditional.EquationData.principalVertex_equationConverges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationData.principalVertex_equationConverges

/--
info: 'JainFirst.Unconditional.EquationData.memberStripSmallEnergy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationData.memberStripSmallEnergy

namespace JainFirst.Unconditional.EquationData

open TauCeti JainFirst.Floer JainFirst.Pairwise JainFirst.Unconditional.OrdinaryStage
open scoped ContDiff Manifold

set_option autoImplicit false

section General

variable {Em Hm M : Type} [NormedAddCommGroup Em] [NormedSpace ℝ Em] [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ Em Hm} [MetricSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

example (A : StripData form) : LevelGaugeInvariant A := levelGaugeInvariant A

example (A : StripData form) : LevelGaugeDataConverges (I := I) A := levelGaugeDataConverges A

end General

section Members

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)

example : PrincipalWindowDataConverges G φ a F aL := principalWindowDataConverges G φ a F aL

example : StripReadingDataConverges G φ a F aL := stripReadingDataConverges G φ a F aL

end Members

end JainFirst.Unconditional.EquationData
