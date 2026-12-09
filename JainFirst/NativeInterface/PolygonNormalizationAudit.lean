module

public import JainFirst.NativeInterface.PolygonCylindricalResidual
public import JainFirst.NativeInterface.PolygonSurfaceLp
public import JainFirst.NativeInterface.PolygonDiscScaleObstruction
public import JainFirst.NativeInterface.PolygonEndJet
public import JainFirst.NativeInterface.PolygonSourceFrame

/-! Axiom guards for the actual cylindrical polygon normalization. -/

/-- info: 'JainFirst.Floer.crDirectionChange_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.crDirectionChange_injective

/-- info: 'JainFirst.Floer.PolygonData.residualAlong_eq_crDirectionChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.PolygonData.residualAlong_eq_crDirectionChange

/-- info: 'JainFirst.Floer.PolygonData.residualAlong_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.PolygonData.residualAlong_eq_zero_iff

/-- info: 'JainFirst.NativeInterface.polygonSourceDirection_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.polygonSourceDirection_ne_zero

/-- info: 'JainFirst.NativeInterface.cylindricalPolygonResidual_eq_zero_iff_perturbedCR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.cylindricalPolygonResidual_eq_zero_iff_perturbedCR

/-- info: 'JainFirst.NativeInterface.cylindricalPolygonResidual_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.cylindricalPolygonResidual_end

/-- info: 'JainFirst.NativeInterface.polygonSurfaceJet_smoothCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.polygonSurfaceJet_smoothCore

/-- info: 'JainFirst.NativeInterface.measurePreserving_polygonEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.measurePreserving_polygonEnd

/-- info: 'JainFirst.Floer.StripLikeEnd.eventually_norm_deriv_output_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.StripLikeEnd.eventually_norm_deriv_output_le

/-- info: 'JainFirst.Floer.StripLikeEnd.not_bounded_discResidualConversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.StripLikeEnd.not_bounded_discResidualConversion

/-- info: 'JainFirst.NativeInterface.weightedJet_eq_polygonEndJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.weightedJet_eq_polygonEndJet

/-- info: 'JainFirst.NativeInterface.eLpNorm_weightedJet_end_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.eLpNorm_weightedJet_end_eq

/-- info: 'JainFirst.NativeInterface.polygonPartnerCoordinates_eq_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.polygonPartnerCoordinates_eq_second

/-- info: 'JainFirst.NativeInterface.linear_apply_polygonPartnerCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.linear_apply_polygonPartnerCoordinates
