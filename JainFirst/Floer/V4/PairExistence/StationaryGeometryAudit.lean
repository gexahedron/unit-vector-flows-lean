module

import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts
import JainFirst.Floer.V4.PairExistence.StationaryStripJets
import JainFirst.Floer.V4.PairExistence.StationaryStripCompactification
import JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import JainFirst.Floer.V4.PairExistence.StationaryStripTrace
import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import JainFirst.Floer.V4.PairExistence.StationaryBlockAdaptedChart
import JainFirst.Floer.V4.PairExistence.StationaryRoundGraphAdaptedChart
import JainFirst.Floer.V4.PairExistence.StationaryStripTube
import JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import JainFirst.Floer.V4.PairExistence.StationaryChordFlowTangents
import JainFirst.Floer.V4.PairExistence.StationaryStripFrameBounds
import JainFirst.Floer.V4.PairExistence.StationaryBlockTube
import JainFirst.Floer.V4.PairExistence.StationaryRoundGraphTube
import JainFirst.Floer.V4.PairExistence.StationaryAdaptedSymplecticPlanes

/-- info: 'JainFirst.Floer.V4.exists_normalized_partialChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms JainFirst.Floer.V4.exists_normalized_partialChart

/-- info: 'JainFirst.Floer.V4.adaptedChart_frame_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms JainFirst.Floer.V4.adaptedChart_frame_tangent

/-- info: 'JainFirst.NativeInterface.V2.stripComplexJets_raw_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms JainFirst.NativeInterface.V2.stripComplexJets_raw_iff

/-- info: 'JainFirst.NativeInterface.V2.exists_stripValueCompactification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms JainFirst.NativeInterface.V2.exists_stripValueCompactification

/-- info: 'JainFirst.NativeInterface.V2.exists_growingStrip_value_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms JainFirst.NativeInterface.V2.exists_growingStrip_value_bound

/-- info: 'JainFirst.NativeInterface.V2.denseRange_representedInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms JainFirst.NativeInterface.V2.denseRange_representedInclusion

/-- info: 'JainFirst.NativeInterface.V2.exists_growingStrip_vanishingRepresentative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms JainFirst.NativeInterface.V2.exists_growingStrip_vanishingRepresentative

/-- info: 'JainFirst.NativeInterface.V2.strip_growing_trace_acceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms JainFirst.NativeInterface.V2.strip_growing_trace_acceptance

/-- info: 'JainFirst.Floer.V4.norm_mvfderiv_sphereProductInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms JainFirst.Floer.V4.norm_mvfderiv_sphereProductInclusion

/-- info: 'JainFirst.Floer.V4.exists_norm_bounds_of_compact_injective_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms JainFirst.Floer.V4.exists_norm_bounds_of_compact_injective_family

/-- info: 'JainFirst.Native.Slice.Block.exists_normalized_blockCornerChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms JainFirst.Native.Slice.Block.exists_normalized_blockCornerChart

/-- info: 'JainFirst.Native.Slice.Block.adaptedChart_frame_mem_tangentAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms JainFirst.Native.Slice.Block.adaptedChart_frame_mem_tangentAt

/-- info: 'JainFirst.Floer.V4.exists_normalized_roundGraphHeightChordChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms JainFirst.Floer.V4.exists_normalized_roundGraphHeightChordChart

/-- info: 'JainFirst.NativeInterface.V2.StripValueTube.hasMFDerivAt_map_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms JainFirst.NativeInterface.V2.StripValueTube.hasMFDerivAt_map_variation

/-- info: 'JainFirst.NativeInterface.V2.StripValueTube.tubularChartRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms JainFirst.NativeInterface.V2.StripValueTube.tubularChartRealization

/-- info: 'JainFirst.Floer.V4.chordFlowChartTubeFrame_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms JainFirst.Floer.V4.chordFlowChartTubeFrame_symm

/-- info: 'JainFirst.Floer.V4.stripValueTubeOfChordFlowChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms JainFirst.Floer.V4.stripValueTubeOfChordFlowChart

/-- info: 'JainFirst.Floer.V4.chordFlowChartTubeFrame_lower_mem_tangentAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms JainFirst.Floer.V4.chordFlowChartTubeFrame_lower_mem_tangentAt

/-- info: 'JainFirst.Floer.V4.chordFlowChartTubeFrame_upper_mem_tangentAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms JainFirst.Floer.V4.chordFlowChartTubeFrame_upper_mem_tangentAt

/-- info: 'JainFirst.Floer.V4.exists_chordFlowChartTube_frameNormBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms JainFirst.Floer.V4.exists_chordFlowChartTube_frameNormBounds

/-- info: 'JainFirst.Native.Slice.Block.exists_block_stationaryStripTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms JainFirst.Native.Slice.Block.exists_block_stationaryStripTube

/-- info: 'JainFirst.Floer.V4.exists_roundGraphHeight_stationaryStripTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms JainFirst.Floer.V4.exists_roundGraphHeight_stationaryStripTube

/-- info: 'JainFirst.Floer.V4.adaptedChart_complementary_lagrangian_planes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms JainFirst.Floer.V4.adaptedChart_complementary_lagrangian_planes
