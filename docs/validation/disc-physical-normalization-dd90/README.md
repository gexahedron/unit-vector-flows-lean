# Original physical disc normalizations

Action: `face-pregluing--disc-physical-normalization`.

**Publication status: final compiler and evidence acceptance pending.** The
complete original mathematical contract has independent source review. This
draft report does not promote the action; final receipts and acceptance will
be attached before publication.

## Construction on the original family

The implementation retains the originally selected local trine datum,
the same `W`, original marked representatives, full ends, weight and
measured source and target norms. It covers the complete original face
carrier, any fixed attaching-node assignment and every positive scale.

One smooth compact reference cutoff is chosen inside the insertion core
for each side and node. Dilation about that node by `ε / (1 + ε)` makes
its support follow the shrinking disc and remain in the original core.
The two clock fields use the same cutoff. They are the actual node and
scale derivatives of the original preglue, read through the original
tube differential and each multiplied by `ε`.

The normalization rows are compact moments against these fields. A fixed
injective continuous linear map into a Hilbert product supplies the
pairing without changing the original source norm. The physical phase
is evaluated on the unique continuous inverse field in the original
full tube. Its domain is a domain of physical maps with such an inverse,
rather than a supplied completed-source preimage. The physical map of
every state in the original region belongs to this domain, and the phase
has exactly the selected continuous linear pullback there.

The original disc has nonzero area. Holomorphic unique continuation
provides a regular point in every nonempty open core window, where the
two actual clock directions are independent. The compact Gram form is
positive, and the unchanged measured source contains smooth compact
lifts of both fields. Thus the rows are onto without assuming rank or
a Floer inverse.

Joint continuity on a common compact support gives operator-norm
continuity of the observations. The retained `W` source maps transfer
this to the original local source identifications. A finite-dimensional
right inverse for the two normalization rows then yields continuous
local projections onto their exact kernels. This is local at every
positive base scale, without a uniform-control assertion at scale zero.

## Consumer interface

All names are in `JainFirst.Unconditional.DiscPhysicalNormalization`.
The [main application](../../../JainFirst/Unconditional/DiscPhysicalNormalization/Main.lean)
uses these same selected definitions throughout.

| Definition or theorem | Supplied object or result |
| --- | --- |
| `trinePhysicalNormalization` | The normalization of an actual physical map in the original tube domain. |
| `trineNormalization` | Its exact continuous linear pullback to the original measured source. |
| `trineNormalizationKernel` | The closed kernel of that same selected pullback. |
| `trineTransportedNormalization` | The row family expressed using the original retained source maps near a positive base scale. |
| `trineNormalization_kernels_continuous` | Continuous local projections onto the transported kernels, fixing every kernel vector. |
| `original_disc_physical_normalizations` | The complete original-carrier application for all positive scales and original regional states. |

The physical domain and exact regional pullback are included in the
result. Continuity under the original source identifications is proved.
The optional generic `physicalPhase_continuous` lemma requires a uniform
inverse estimate and is not used to claim continuity on the entire
physical-map domain in an ambient map topology.

## Analytic obligations retained

`face-pregluing--disc-slice-inverse` still requires the actual centre
derivative restricted to these kernels to be an isomorphism onto the
original measured target, with a common included-inverse bound
`M(ε) ≥ 1` satisfying `M(ε)² √ε → 0`. The finite-dimensional right inverse
of the normalization rows does not supply that Floer inverse.

`collar-coverage--disc-slice-normalization` still requires translations
and positive scales of approaching strips for which this same physical
normalization vanishes. Exact coordinates and quantitative entry retain
their original producers and hypotheses. No approaching-strip gauge or
PDE inverse is assumed in the normalization application.

## Verification records

The [contribution manifest](../../../ci/lean/contributions/disc-physical-normalization-20261211-dd90.json)
contains 16 implementation roots and one audit root. The audit checks
every declaration by actual implementation origin, including private
and generated declarations, and requires 158 public heads with their
expected declaration kinds. Its allowed recursive axioms are exactly
`propext`, `Classical.choice` and `Quot.sound`.

The [original contract review](contract-review.md) preserves the exact
action and scope. The separate [independent review](independent-review.md)
reviews the complete construction and manuscript synchronization. Final
fresh compiler and original raw-evidence acceptance remain pending.

The scoped manuscript edit describes the compact-moment construction
while retaining the open restricted Floer inverse/growth and
approaching-strip gauge/coordinate/rate requirements. The rebuilt
manuscript has 87 pages. All 88 existing reading searches, eight needed
page-reference adjustments and the new normalization reference on page
18 have independent checks.
