module

import JainFirst.Floer.MinimalDiscLocalizedVariation

/-! Kernel axiom checks for supported compatible variations of native discs. -/

/-- info: 'JainFirst.Floer.openDiscVolume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.openDiscVolume

/-- info: 'JainFirst.Floer.Disc.Simple.exists_compatibleVariation_integral_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.Disc.Simple.exists_compatibleVariation_integral_pos

/-- info: 'JainFirst.Floer.Disc.Simple.eq_zero_outside_frozen_of_annihilates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.Disc.Simple.eq_zero_outside_frozen_of_annihilates
