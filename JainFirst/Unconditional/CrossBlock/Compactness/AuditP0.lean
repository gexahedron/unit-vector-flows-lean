module

public import JainFirst.Unconditional.CrossBlock.Compactness.Basic

/-!
# Axiom audit of package P0 (basic confinement lemmas)

Package P0 of `research/agents/cross_block_bubbles/compactness/PLAN.md`: confinement of strip values and of their
longitudinal shifts, closedness of locally uniform limits, finiteness of the intersection from finitely many
zero-Hamiltonian chords, and the product embedding of the Riemann sphere times the target. Each depends at most on
the three standard axioms.
-/

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.Strip.complexMap_mem_of_range_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.Strip.complexMap_mem_of_range_subset

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.Strip.range_longitudinalShift_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.Strip.range_longitudinalShift_subset

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.mem_of_tendstoLocallyUniformlyOn_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.mem_of_tendstoLocallyUniformlyOn_of_mem

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.finite_inter_of_finite_chords' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.finite_inter_of_finite_chords

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_onePoint_prod_embedding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_onePoint_prod_embedding
