module

public import JainFirst.Unconditional.Polygon.Close.StripClose
public import JainFirst.Unconditional.Polygon.Close.SliceValueClose
public import JainFirst.Unconditional.Polygon.Close.QuasilinearClose
public import JainFirst.Unconditional.Polygon.Close.NativeRepresent

/-!
# Axiom audit for the gate2-close packages

CLOSE-strip: native convergence gives weighted chart convergence (unbroken case, from
`PairRegularityAcceptance`), and the uniform quasilinear absorption (small continuous values
of a slice zero force it into the Newton ball).
-/

/--
info: 'JainFirst.Unconditional.Polygon.Close.exists_stripChart_tendsto_sliceZero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Close.exists_stripChart_tendsto_sliceZero

/--
info: 'JainFirst.Unconditional.Polygon.Close.exists_stripChart_tendsto_sliceZero_of_tendsto_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Close.exists_stripChart_tendsto_sliceZero_of_tendsto_map

/--
info: 'JainFirst.Unconditional.Polygon.Close.norm_le_of_zero_of_apriori' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Close.norm_le_of_zero_of_apriori

/--
info: 'JainFirst.Unconditional.Polygon.Close.norm_le_of_zero_mem_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Close.norm_le_of_zero_mem_range

/--
info: 'JainFirst.Unconditional.Polygon.Close.eq_of_zero_mem_range_of_remainder_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Close.eq_of_zero_mem_range_of_remainder_value

/--
info: 'JainFirst.Unconditional.Polygon.Close.norm_spatialRemainder_le_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Close.norm_spatialRemainder_le_value

/--
info: 'JainFirst.Unconditional.Polygon.Close.exists_spatialOffsetSection_zero_unique_of_value_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Close.exists_spatialOffsetSection_zero_unique_of_value_le

/--
info: 'JainFirst.Unconditional.Polygon.Close.hasFDerivAt_quasilinearFeature' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Close.hasFDerivAt_quasilinearFeature

/--
info: 'JainFirst.Unconditional.Polygon.Close.exists_norm_sub_le_of_quasilinearFeature_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Close.exists_norm_sub_le_of_quasilinearFeature_zero

/--
info: 'JainFirst.Unconditional.Polygon.Close.tendsto_of_quasilinearFeature_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Close.tendsto_of_quasilinearFeature_zero

/--
info: 'JainFirst.Unconditional.Polygon.Close.exists_zeroRepresent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Close.exists_zeroRepresent
