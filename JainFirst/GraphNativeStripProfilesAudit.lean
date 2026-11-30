module

public import JainFirst.GraphNativeStripProfiles

/-! # Public checks for synchronized actual ordered strip profiles -/

/-- info: 'JainFirst.Floer.V4.GraphNativeStripProfile.subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.GraphNativeStripProfile.subsequence

/-- info: 'JainFirst.Floer.V4.exists_roundGraphRelative_ordered_strip_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphRelative_ordered_strip_profiles
