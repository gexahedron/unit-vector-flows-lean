module

import JainFirst.Floer.MovingHamiltonianGaugeTransport

/-! Axiom checks for the moving coefficient transport and actual sewing-region derivatives. -/

/-- info: 'JainFirst.Floer.PolygonDomain.isOpen_totalSurfaceWithinClosedDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.PolygonDomain.isOpen_totalSurfaceWithinClosedDisc

/-- info: 'JainFirst.Floer.PolygonDomain.eventually_compact_subset_movingSurface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.PolygonDomain.eventually_compact_subset_movingSurface

/-- info: 'JainFirst.NativeInterface.SewingPatch.eventually_compact_subset_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.SewingPatch.eventually_compact_subset_region

/-- info: 'JainFirst.NativeInterface.SewingPatch.embed_fderivWithin_eq_of_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.SewingPatch.embed_fderivWithin_eq_of_gauge

/-- info: 'JainFirst.Floer.V4.componentHamiltonian_tendsto_of_moving_compact_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.componentHamiltonian_tendsto_of_moving_compact_agreement
