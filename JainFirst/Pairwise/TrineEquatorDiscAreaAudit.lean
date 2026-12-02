module

public import JainFirst.Pairwise.TrineEquatorDiscArea

/-! # Public checks for the actual native equator-disc area threshold -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.globalEquatorDisc_area_eq_nativeRelativeArea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.globalEquatorDisc_area_eq_nativeRelativeArea

/-- info: 'JainFirst.Pairwise.TrineAmbient.globalEquatorDisc_area_mem_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.globalEquatorDisc_area_mem_two_pi

/-- info: 'JainFirst.Pairwise.TrineAmbient.globalEquatorTame_two_pi_le_disc_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.globalEquatorTame_two_pi_le_disc_area
