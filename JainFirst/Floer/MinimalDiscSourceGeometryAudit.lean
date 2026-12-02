module

import JainFirst.Floer.MinimalDiscSourceGeometry

/-! Kernel axiom checks for the native simple-disc source geometry. -/

/-- info: 'JainFirst.Floer.Disc.interiorInjectivePoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.Disc.interiorInjectivePoints

/-- info: 'JainFirst.Floer.Disc.Simple.dense_interiorInjectivePoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.Disc.Simple.dense_interiorInjectivePoints

/-- info: 'JainFirst.Floer.Disc.Simple.nonconstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.Disc.Simple.nonconstant

/-- info: 'JainFirst.Floer.Disc.Simple.eqOn_id_of_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.Disc.Simple.eqOn_id_of_preserves

/-- info: 'JainFirst.Floer.Disc.exists_interior_outside_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.Disc.exists_interior_outside_of_closed

/-- info: 'JainFirst.Floer.Disc.continuous_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.Disc.continuous_interior

/-- info: 'JainFirst.Floer.Disc.Simple.exists_interiorInjectivePoint_outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.Disc.Simple.exists_interiorInjectivePoint_outside

/-- info: 'JainFirst.Floer.Disc.comap_nhds_le_of_interiorInjectivePoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.Disc.comap_nhds_le_of_interiorInjectivePoint
