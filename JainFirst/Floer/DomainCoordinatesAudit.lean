module

public import JainFirst.Floer.PolygonCalculus
public import JainFirst.Floer.UnaryStripCharts
public import JainFirst.Floer.UnaryStripTransport
public import JainFirst.Floer.UnaryStripSmooth
public import JainFirst.Floer.V4.RelativeRescaling

/-!
# Constructed domain coordinates and their axiom dependencies

The unary charts and stable relative comparison below are actual constructions
and theorems. They supply parts of the coherent-domain problem, not a full
plumbing atlas or a perturbation datum on every marked domain.
-/

#check JainFirst.Floer.PolygonDomain.uniqueDiffOn_surface
#check JainFirst.Floer.PolygonDomain.iteratedFDerivWithin_surface
#check JainFirst.Floer.UnaryStrip.fullStripChart_bijOn
#check JainFirst.Floer.UnaryStrip.canonicalEndChart
#check JainFirst.Floer.UnaryStrip.canonicalEndChart_separated
#check JainFirst.Floer.UnaryStrip.canonicalFullStrip_equivariant
#check JainFirst.Floer.UnaryStrip.canonicalEndChart_germ
#check JainFirst.Floer.V4.relativeComponentRescalings_tendsto_id

/--
info: 'JainFirst.Floer.PolygonDomain.uniqueDiffOn_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.PolygonDomain.uniqueDiffOn_surface
/--
info: 'JainFirst.Floer.PolygonDomain.iteratedFDerivWithin_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.PolygonDomain.iteratedFDerivWithin_surface
/--
info: 'JainFirst.Floer.UnaryStrip.fullStripChart_bijOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.fullStripChart_bijOn
/--
info: 'JainFirst.Floer.UnaryStrip.canonicalEndChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.canonicalEndChart
/--
info: 'JainFirst.Floer.UnaryStrip.canonicalEndChart_separated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.canonicalEndChart_separated
/--
info: 'JainFirst.Floer.UnaryStrip.canonicalFullStrip_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.canonicalFullStrip_equivariant
/--
info: 'JainFirst.Floer.UnaryStrip.canonicalEndChart_germ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.canonicalEndChart_germ
/--
info: 'JainFirst.Floer.V4.discAutomorphism_tendsto_jets_of_three_matches' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.discAutomorphism_tendsto_jets_of_three_matches
/--
info: 'JainFirst.Floer.V4.polygonDomain_puncture_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.polygonDomain_puncture_injective
/--
info: 'JainFirst.Floer.V4.relativeComponentRescalings_tendsto_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.relativeComponentRescalings_tendsto_id

#check JainFirst.Floer.UnaryStrip.translateDisc_cayley

/--
info: 'JainFirst.Floer.UnaryStrip.translateDisc_cayley' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.translateDisc_cayley

#check JainFirst.Floer.UnaryStrip.normalizeUnaryDomain_puncture

/--
info: 'JainFirst.Floer.UnaryStrip.normalizeUnaryDomain_puncture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.normalizeUnaryDomain_puncture

#check JainFirst.Floer.UnaryStrip.unaryFullStripChart_bijOn

/--
info: 'JainFirst.Floer.UnaryStrip.unaryFullStripChart_bijOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.unaryFullStripChart_bijOn

#check JainFirst.Floer.UnaryStrip.unaryEndChart

/--
info: 'JainFirst.Floer.UnaryStrip.unaryEndChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.unaryEndChart

#check JainFirst.Floer.UnaryStrip.unaryEndChart_separated

/--
info: 'JainFirst.Floer.UnaryStrip.unaryEndChart_separated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.unaryEndChart_separated

#check JainFirst.Floer.UnaryStrip.unaryFullStripChart_equivariant

/--
info: 'JainFirst.Floer.UnaryStrip.unaryFullStripChart_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.unaryFullStripChart_equivariant

#check JainFirst.Floer.UnaryStrip.unaryEndChart_germ

/--
info: 'JainFirst.Floer.UnaryStrip.unaryEndChart_germ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.unaryEndChart_germ

#check JainFirst.Floer.V4.stripEndGermEquivariance_of_unaryEndCharts

/--
info: 'JainFirst.Floer.V4.stripEndGermEquivariance_of_unaryEndCharts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.stripEndGermEquivariance_of_unaryEndCharts

#check JainFirst.Floer.UnaryStrip.unaryEndChart_contDiffOn

/--
info: 'JainFirst.Floer.UnaryStrip.unaryEndChart_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.UnaryStrip.unaryEndChart_contDiffOn
