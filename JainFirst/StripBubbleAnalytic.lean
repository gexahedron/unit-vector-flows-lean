module

public import JainFirst.StripBubbleAtlas
public import JainFirst.StripBubbleGraphCharts
public import JainFirst.StripBubbleAccounting
public import JainFirst.StripBubbleIteration
public import JainFirst.StripBubbleFreezing
public import JainFirst.HigherJetDiscBounds
public import JainFirst.StableExtraction3ClosedExtraction
public import JainFirst.StripCompactnessHigherConvergence

/-!
# Strip bubble ingredients

This entry collects native finite boundary atlases, corrected Hamiltonian graph
charts, native coefficient freezing, a uniform cost for actual sphere and disc
bubbles, source-footprint energy accounting, and finite energy-consuming
iteration. The existing disc extraction and higher-convergence interfaces are
also available here.

Extraction of normalized solutions at every native strip concentration point,
construction of their disjoint energy footprints, and realization of higher
convergence for native strip sequences remain separate analytic obligations.
This module does not assert strip Gromov compactness.
-/
