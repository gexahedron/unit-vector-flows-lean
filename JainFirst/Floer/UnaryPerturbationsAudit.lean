module

public import JainFirst.Floer.UnaryStripPerturbations
public import JainFirst.Floer.UnaryStripBoundaryLabels

/-!
# Axiom checks for the actual unary perturbations

Pair endpoint boundary structures and full higher-arity coherence are separate.
-/

/--
info: 'JainFirst.Floer.UnaryStrip.unaryStripCoordinate_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.unaryStripCoordinate_chart

/--
info: 'JainFirst.Floer.UnaryStrip.unaryStripChart_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.unaryStripChart_coordinate

/--
info: 'JainFirst.Floer.UnaryStrip.unaryStripCoordinate_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.unaryStripCoordinate_contDiffAt

/--
info: 'JainFirst.Floer.UnaryStrip.unaryTime_family_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.unaryTime_family_contDiffAt

/--
info: 'JainFirst.Floer.UnaryStrip.polygonData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.polygonData

/--
info: 'JainFirst.Floer.UnaryStrip.polygonData_fullStrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.polygonData_fullStrip

/--
info: 'JainFirst.Floer.UnaryStrip.polygonData_matchesEnds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.polygonData_matchesEnds

/--
info: 'JainFirst.Floer.UnaryStrip.polygonData_zeroBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.polygonData_zeroBoundary

/--
info: 'JainFirst.Floer.UnaryStrip.polygonData_automorphism' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.polygonData_automorphism

/--
info: 'JainFirst.Floer.UnaryStrip.polygonData_family_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.polygonData_family_smooth

/--
info: 'JainFirst.Floer.UnaryStrip.unaryTime_onSide_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.unaryTime_onSide_one

/--
info: 'JainFirst.Floer.UnaryStrip.unaryTime_onSide_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.unaryTime_onSide_zero

/--
info: 'JainFirst.Floer.UnaryStrip.polygonData_boundaryStructure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.polygonData_boundaryStructure
