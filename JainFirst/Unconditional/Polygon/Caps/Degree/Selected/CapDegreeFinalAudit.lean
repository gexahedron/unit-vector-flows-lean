module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Selected.CapDegreeFinal

/-!
# Axiom audit of the closing statements of node `cap-degree`

The closing statements CD-1 … CD-4 and the exports of the four packages they rest on (host transports,
gluing identity, Maslov values, strip parity, degree identification) depend only on the three standard axioms.
-/

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.baseCap_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.baseCap_index

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.inCap_add_outCap_index_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.inCap_add_outCap_index_closed

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.inCap_index_eq_strip_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.inCap_index_eq_strip_closed

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.inCap_index_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.inCap_index_parity

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outCap_index_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outCap_index_parity

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.selectedInputCap_index_mod_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.selectedInputCap_index_mod_two

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.selectedOutputCap_index_mod_two'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.selectedOutputCap_index_mod_two'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.selectedOutputCap_index_mod_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.selectedOutputCap_index_mod_two

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzIdentity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzIdentity

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.transportK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.transportK

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.transportOut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.transportOut

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.transportFibre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.transportFibre

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzLoop_maslovIndex_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzLoop_maslovIndex_base

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzLoop_maslovIndex_even_iff_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzLoop_maslovIndex_even_iff_det

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.selectedEndChord_endPaths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.selectedEndChord_endPaths

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.selectedInput_degree_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.selectedInput_degree_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.selectedOutput_degree_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.selectedOutput_degree_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.zOperator_index_mod_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.zOperator_index_mod_two
