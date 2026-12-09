# Independent source review: retained native geometric data

Reviewer: root (not the implementation author). This is a source/contract
review only; fresh Lean and complete axiom audit acceptance are separate.
The inspected files are bound by the adjacent SHA-256 inventory.

## Finding

PASS for the two explicitly stated producer strengthenings. Neither theorem
asserts geometry for an arbitrary already erased chart. The final theorem
constructs a native chart at every supplied original selected-family strip,
at the same parameter and positive packet weight, and returns its geometry.

## Exact maintained-constructor comparison

A direct textual comparison of the maintained moving regularity producer body
with the strengthened body has only three substantive differences: previously
discarded tuple components receive names; the original returned structure is
named `chart`; and these components are returned as an additional certificate.
Every original structure field remains identical, including the state and
parameter derivatives, coefficients, actual source/target domains, physical
residual, core recovery, joint surjectivity, and the same zero homeomorphism.
There is no new independently selected Fredholm index witness.

The geometry predicate binds its actual compact frame and tube to `C.planes`,
`C.tube`, and `C.coefficients`, retaining radius bounds, origin-frame readback,
postcomposed physical gauge, background jets, physical readout and product
rotation data. It has no assumed Maslov or index equality, and does not infer
an analytic conjugacy from a homeomorphism of solution sets.

The selected producer retains the original datum, ordered Hamiltonian chords,
full selected family and parameter. Full end jets for every member, the two
signed spectral/weight inputs and the free-visit construction follow the
maintained selected proof and use the same OriginalPacketCylindricalWeight.
The native centre map and parameter identities are retained in the output.

## Practical limit

Downstream selection must keep this certificate alongside the chart it selects.
A previous `Classical.choose` from a weaker predicate cannot acquire this
certificate by inspecting the producer's proof. These files alone do not
upgrade a previously erased native regularity witness or close the original
blueprint action. The original action remains Open.
