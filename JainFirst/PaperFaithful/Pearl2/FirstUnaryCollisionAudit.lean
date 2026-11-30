module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionSelection
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionGauge
public import JainFirst.PaperFaithful.Pearl2.JointSmoothConvergence
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionSphereGauge
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryBoundarySelection
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionRootDomain
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionConvergence

/-! Axiom guards for the actual two-marked collision target and binary/nullary pieces. -/

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.TwoMarkedStableDisc.evalSecond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.TwoMarkedStableDisc.evalSecond

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.MinimumY.node_eq_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.MinimumY.node_eq_minimum

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.MinimumY.centerDisc_relClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.MinimumY.centerDisc_relClass

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.target' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.target

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.target_relClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.target_relClass

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.target_energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.target_energy_eq

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.target_eval_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.target_eval_minimum

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.target_components' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.target_components

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.target_nodes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.target_nodes

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.target_ray_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.target_ray_data

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collision_forward_ray_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collision_forward_ray_tendsto

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collision_backward_ray_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collision_backward_ray_eq

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.selectedNullaryEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.selectedNullaryEquiv

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.selectedNullaryEquiv_relClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.selectedNullaryEquiv_relClass

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.selectedNullaryOther_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.selectedNullaryOther_isEmpty

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.selectedNullary_realization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.selectedNullary_realization

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.toCollisionBroken' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.toCollisionBroken

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.toCollisionBroken_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.toCollisionBroken_class

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.toCollisionBroken_matches_target_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.toCollisionBroken_matches_target_class

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.toCollisionBroken_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.toCollisionBroken_injective

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.selected_collision_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.selected_collision_count

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collisionGauge_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collisionGauge_apply

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collisionGauge_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collisionGauge_inv

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collisionGauge_tendstoUniformlyOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collisionGauge_tendstoUniformlyOn

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collisionPhase_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collisionPhase_tendsto

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collisionPhase_pullback_marks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collisionPhase_pullback_marks

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.joint_smooth_iteratedFDerivWithin_tendstoUniformlyOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.joint_smooth_iteratedFDerivWithin_tendstoUniformlyOn

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collisionSphereGauge_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collisionSphereGauge_inv

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collisionSphereGauge_disc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collisionSphereGauge_disc

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collisionSphereGauge_image_disc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collisionSphereGauge_image_disc

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collisionSphereGauge_collapses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collisionSphereGauge_collapses

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.toMorseBroken' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.toMorseBroken

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.toMorseBroken_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.toMorseBroken_class

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.toMorseBroken_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.toMorseBroken_injective

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.toLocalUnaryBroken' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.toLocalUnaryBroken

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.toLocalUnaryBroken_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.toLocalUnaryBroken_class

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.toLocalUnaryBroken_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.toLocalUnaryBroken_injective

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.selected_local_unary_end_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.selected_local_unary_end_count

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collisionRootDomain_puncture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collisionRootDomain_puncture

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.orderedCollisionRootGauge_marks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.orderedCollisionRootGauge_marks

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.orderedCollisionRootGauge_preserves_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.orderedCollisionRootGauge_preserves_map

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collision_maps_tendstoLocallyUniformlyOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collision_maps_tendstoLocallyUniformlyOn

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collision_derivatives_tendstoUniformlyOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collision_derivatives_tendstoUniformlyOn

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.actual_collision_gromov_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.actual_collision_gromov_limit

/--
info: 'JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collision_forward_curves_compactOpen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.collision_forward_curves_compactOpen
