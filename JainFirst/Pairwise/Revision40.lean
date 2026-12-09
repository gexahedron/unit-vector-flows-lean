module

public import JainFirst.Pairwise.Revision39
public import JainFirst.Native.StripReversalFixedEnds
public import JainFirst.Pairwise.GraphCompletedInsertion
public import JainFirst.Pairwise.LaurentCoefficientUnits
public import JainFirst.Pairwise.NativeHeightCompletedReversal
public import JainFirst.Pairwise.NativeHeightCompletedSwap
public import JainFirst.Pairwise.NativeHeightLaurentSwap
public import JainFirst.Pairwise.NativeVertexAntipodalCharacter
public import JainFirst.Pairwise.NativeVertexAntipodalDegrees
public import JainFirst.Pairwise.NativeVertexCompletedCharacter
public import JainFirst.Pairwise.NativeVertexLaurentCount
public import JainFirst.Pairwise.TrineHeightParityAcceptance
public import JainFirst.Pairwise.TrineSpatialHeightAbsoluteParity
public import JainFirst.Pairwise.TrineSpatialHeightBoundaryIndex
public import JainFirst.Pairwise.TrineSpatialHeightCommonWeight
public import JainFirst.Pairwise.TrineSpatialHeightPhysicalFrames


public import JainFirst.Floer.RoundTrineDiscEndpointAcceptance

/-!
# Revision 40: completed characters and actual geometric comparisons

The Laurent variable is absorbed into the existing edge units. The same
field-valued character comparisons now transport full monomials, and hence
complete native counts, without separate degree-shift hypotheses. Actual
antipodal reversal cancels its full paired-end count; actual factor swap gives
the semilinear count identity; graph insertion preserves complete local zeros.

The actual first-height nonlinear derivative has the prescribed absolute
parity on one interval of weights chosen before every strip of the fixed
datum. The exact native parity acceptance contract is constructed. The complete
standalone round-trine disc endpoint is now supplied upstream; it subsumes
the provisional disc bridges and their specified-chart refactors.

The unconditional graph-count witness is not constructed. Symmetric
regularity and full quotient coverage, global degree/area support estimates,
bounded-energy compactification and gluing, and proper continuation comparisons
remain explicit geometric obligations.
-/
