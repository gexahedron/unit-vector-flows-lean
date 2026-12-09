module

public import JainFirst.Unconditional.Extraction.StripChainExtraction

/-! # Axiom checks for the strip-chain modules (`StripGauge`, `StripChain`,
`StripChainConvergence`, `JetPrecomposition`, `LevelChartConvergence`, `StripChainExtraction`) -/

/-- info: 'JainFirst.Unconditional.Extraction.levelGauge_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.levelGauge_chart

/-- info: 'JainFirst.Unconditional.Extraction.levelGauge_puncture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.levelGauge_puncture

/-- info: 'JainFirst.Unconditional.Extraction.levelGauge_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.levelGauge_symm_apply

/-- info: 'JainFirst.Unconditional.Extraction.collapses_levelGauge_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.collapses_levelGauge_atTop

/-- info: 'JainFirst.Unconditional.Extraction.collapses_levelGauge_atBot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.collapses_levelGauge_atBot

/-- info: 'JainFirst.Unconditional.Extraction.unaryTime_differential_affineRead_levelGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.unaryTime_differential_affineRead_levelGauge

/-- info: 'JainFirst.Unconditional.Extraction.affineRead_levelGauge_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.affineRead_levelGauge_side

/-- info: 'JainFirst.Unconditional.Extraction.stripChainData_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.stripChainData_valid

/-- info: 'JainFirst.Unconditional.Extraction.equationConverges_levelGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.equationConverges_levelGauge

/-- info: 'JainFirst.Unconditional.Extraction.parametrizedConverges_stripChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.parametrizedConverges_stripChain

/-- info: 'JainFirst.Unconditional.Extraction.tendstoUniformlyOn_iteratedFDerivWithin_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.tendstoUniformlyOn_iteratedFDerivWithin_comp

/-- info: 'JainFirst.Unconditional.Extraction.uniqueDiffOn_preimage_affineRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.uniqueDiffOn_preimage_affineRead

/-- info: 'JainFirst.Unconditional.Extraction.allChartMapConverges_of_stripJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.allChartMapConverges_of_stripJet

/-- info: 'JainFirst.Unconditional.Extraction.parametrizedConverges_stripChain_of_stripJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.parametrizedConverges_stripChain_of_stripJet

/-- info: 'JainFirst.Unconditional.Extraction.fullConverges_stripChain_of_stripJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.fullConverges_stripChain_of_stripJet

/-- info: 'JainFirst.Unconditional.Extraction.parametrizedConverges_const_stripChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.parametrizedConverges_const_stripChain
