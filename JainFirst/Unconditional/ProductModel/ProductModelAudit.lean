module

public import JainFirst.Unconditional.ProductModel.ProductMorse
public import JainFirst.Unconditional.ProductModel.WeinsteinCharts
public import JainFirst.Unconditional.ProductModel.ProductHamiltonian

/-!
# Axiom audit for the node `local-product-data`: product Morse functions (step 1a) and Weinstein
charts (step 1b), small product Hamiltonians, chords and caps (step 1c)
-/

/-- info: 'JainFirst.Unconditional.ProductModel.sigNeg_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.sigNeg_pi

/-- info: 'JainFirst.Unconditional.ProductModel.fderiv_sum_comp_apply_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.fderiv_sum_comp_apply_eq_zero_iff

/-- info: 'JainFirst.Unconditional.ProductModel.fderiv_fderiv_sum_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.fderiv_fderiv_sum_apply

/-- info: 'JainFirst.Unconditional.ProductModel.hessianQuadraticForm_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.hessianQuadraticForm_sum

/-- info: 'JainFirst.Unconditional.ProductModel.morseIndex_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.morseIndex_sum

/-- info: 'JainFirst.Unconditional.ProductModel.isNondegenerateCriticalPoint_sum_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.isNondegenerateCriticalPoint_sum_iff

/-- info: 'JainFirst.Unconditional.ProductModel.mem_criticalPoints_piSum_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.mem_criticalPoints_piSum_iff

/-- info: 'JainFirst.Unconditional.ProductModel.isManifoldNondegenerateCriticalPoint_piSum_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.isManifoldNondegenerateCriticalPoint_piSum_iff

/-- info: 'JainFirst.Unconditional.ProductModel.isMorse_piSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.isMorse_piSum

/-- info: 'JainFirst.Unconditional.ProductModel.manifoldMorseIndex_piSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.manifoldMorseIndex_piSum

/-- info: 'JainFirst.Unconditional.ProductModel.trineMorseCriticalPoint_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.trineMorseCriticalPoint_injective

/-- info: 'JainFirst.Unconditional.ProductModel.isMorse_vertexProductMorse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.isMorse_vertexProductMorse

/-- info: 'JainFirst.Unconditional.ProductModel.criticalPoints_vertexProductMorse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.criticalPoints_vertexProductMorse

/-- info: 'JainFirst.Unconditional.ProductModel.vertexCriticalEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.vertexCriticalEquiv

/-- info: 'JainFirst.Unconditional.ProductModel.manifoldMorseIndex_vertexMorseCritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.manifoldMorseIndex_vertexMorseCritical

/-- info: 'JainFirst.Unconditional.ProductModel.manifoldMorseIndex_vertexMorseCritical_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.manifoldMorseIndex_vertexMorseCritical_eq_zero_iff

/-- info: 'JainFirst.Unconditional.ProductModel.isMorse_edgeProductMorse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.isMorse_edgeProductMorse

/-- info: 'JainFirst.Unconditional.ProductModel.criticalPoints_edgeProductMorse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.criticalPoints_edgeProductMorse

/-- info: 'JainFirst.Unconditional.ProductModel.edgeCriticalEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.edgeCriticalEquiv

/-- info: 'JainFirst.Unconditional.ProductModel.manifoldMorseIndex_edgeMorseCritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.manifoldMorseIndex_edgeMorseCritical

/-- info: 'JainFirst.Unconditional.ProductModel.even_manifoldMorseIndex_edgeMorseCritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.even_manifoldMorseIndex_edgeMorseCritical

/-! ### Step 1b: Weinstein charts (McDuff–Salamon, Theorem 3.4.13 / Corollary 3.4.14) -/

/-- info: 'JainFirst.Unconditional.ProductModel.compatibleMetric_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.compatibleMetric_inner

/-- info: 'JainFirst.Unconditional.ProductModel.eval₂_normalRepresentative_normalRepresentative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.eval₂_normalRepresentative_normalRepresentative

/-- info: 'JainFirst.Unconditional.ProductModel.mfderiv_zeroSection_of_fiberwise_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.mfderiv_zeroSection_of_fiberwise_linear

/-- info: 'JainFirst.Unconditional.ProductModel.eval₂_add_normalRepresentative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.eval₂_add_normalRepresentative

/-- info: 'JainFirst.Unconditional.ProductModel.weinsteinModel_zeroSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.weinsteinModel_zeroSection

/-- info: 'JainFirst.Unconditional.ProductModel.mfderiv_weinsteinModel_zeroSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.mfderiv_weinsteinModel_zeroSection

/-- info: 'JainFirst.Unconditional.ProductModel.eval₂_mfderiv_weinsteinModel_zeroSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.eval₂_mfderiv_weinsteinModel_zeroSection

/-- info: 'JainFirst.Unconditional.ProductModel.exists_weinsteinChart_of_firstOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.exists_weinsteinChart_of_firstOrder

/-- info: 'JainFirst.Unconditional.ProductModel.exists_weinsteinChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.exists_weinsteinChart

/-- info: 'JainFirst.Unconditional.ProductModel.symplecticForm_eval₂_eq_cotangentPairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.symplecticForm_eval₂_eq_cotangentPairing

/-- info: 'JainFirst.Unconditional.ProductModel.nonempty_weinsteinChart_of_isLagrangianEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.nonempty_weinsteinChart_of_isLagrangianEmbedding

/-- info: 'JainFirst.Unconditional.ProductModel.nonempty_vertexWeinsteinChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.nonempty_vertexWeinsteinChart

/-- info: 'JainFirst.Unconditional.ProductModel.nonempty_edgeWeinsteinChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.nonempty_edgeWeinsteinChart

/-! ### Step 1c: small collar Hamiltonians, constant chords, constant caps -/

/-- info: 'JainFirst.Unconditional.ProductModel.WeinsteinChart.mfderiv_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.WeinsteinChart.mfderiv_injective

/-- info: 'JainFirst.Unconditional.ProductModel.WeinsteinChart.isLocalDiffeomorphOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.WeinsteinChart.isLocalDiffeomorphOn

/-- info: 'JainFirst.Unconditional.ProductModel.WeinsteinChart.nonempty_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.WeinsteinChart.nonempty_collar

/-- info: 'JainFirst.Unconditional.ProductModel.WeinsteinChart.exists_isCollarProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.WeinsteinChart.exists_isCollarProfile

/-- info: 'JainFirst.Unconditional.ProductModel.exists_bound_hamiltonianVectorField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.exists_bound_hamiltonianVectorField

/-- info: 'JainFirst.Unconditional.ProductModel.smallProfileHamiltonian_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.smallProfileHamiltonian_of_bound

/-- info: 'JainFirst.Unconditional.ProductModel.hamiltonianVectorField_weinstein_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.hamiltonianVectorField_weinstein_eq

/-- info: 'JainFirst.Unconditional.ProductModel.hasMFDerivAt_weinsteinCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.hasMFDerivAt_weinsteinCurve

/-- info: 'JainFirst.Unconditional.ProductModel.continuous_fibreShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.continuous_fibreShift

/-- info: 'JainFirst.Unconditional.ProductModel.exists_chord_eq_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.exists_chord_eq_const

/-- info: 'JainFirst.Unconditional.ProductModel.constCap_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.constCap_map

/-- info: 'JainFirst.Unconditional.ProductModel.exists_collarProfile_smallHamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.exists_collarProfile_smallHamiltonian

/-- info: 'JainFirst.Unconditional.ProductModel.constJ₀_tangentEndomorphism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.constJ₀_tangentEndomorphism

/-- info: 'JainFirst.Unconditional.ProductModel.vertexSupport_eq_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.vertexSupport_eq_range

/-- info: 'JainFirst.Unconditional.ProductModel.edgeSupport_eq_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.edgeSupport_eq_range

/-- info: 'JainFirst.Unconditional.ProductModel.vertex_smallHamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.vertex_smallHamiltonian

/-- info: 'JainFirst.Unconditional.ProductModel.edge_smallHamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ProductModel.edge_smallHamiltonian
