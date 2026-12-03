module

public import JainFirst.Pairwise.Revision40
public import JainFirst.Analysis.ContinuousActionPhase
public import JainFirst.Native.StripActualPhaseQuotient
public import JainFirst.Pairwise.FiniteLaurentFamilies
public import JainFirst.Pairwise.GraphNativeLaurentCount
public import JainFirst.Pairwise.NativeTorusDegreeArea
public import JainFirst.Pairwise.NativeVertexDegreeArea
public import JainFirst.Pairwise.NativeHeightDegreeSupport

public import JainFirst.Floer.RoundDiscProductTrineEquatorNativeMarked
public import JainFirst.Pairwise.CobordismFixedBoundaryActualKernelCertificate
public import JainFirst.Pairwise.MixedStageRelativeNativeMaslovLoop

/-!
# Revision 41: actual local support and complete product assembly

The canonical native degree computes area on every closed labelled vertex
class. On the entire first-height strip quotient it gives the exact affine
energy formula, so nonnegative energy bounds the degree below and
bounded-energy finiteness supplies the finite coefficient fibres.

The existing exact isolated product-carrier equivalence, with its endpoint-only
inactive-openness predicate, transfers the complete local summable families to
the actual graph carrier. It proves graph support and the zero base matrix
without an additional product regularity, index, stationary-isolation, or
graph compactness hypothesis. The same Laurent completion is used throughout.

A phase is constructed for the actual continuous translation action at every
nonstationary native strip. It gives an open chart on the full nearby native
quotient. Identification with a smooth Fredholm slice and the regularity needed
to infer index one from isolation remain separate analytic tasks.

The imported upstream results add the literal native marked trine-equator
product, actual cylindrical translation-kernel certificates, and same-ended
relative geometric Maslov frames. These are preserved without claiming the
remaining analytic product endpoints, global compactification/gluing, or the
unconditional graph-count witness.
-/
