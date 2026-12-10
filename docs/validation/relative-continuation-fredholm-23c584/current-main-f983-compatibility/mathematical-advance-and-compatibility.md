# Current-paper and current-main compatibility

**The original Fredholm action is unchanged; the contribution remains mathematically consistent with the newer paper. Compiler acceptance is pending.**

This review compares proof source `f66bbe0ce2429ab27d00c86a27c86a46d8e9bf97` with current main `f983ea012673ad8cb7857c61e0e7ad12d7efe39e`, and verifies their integration at `e4ca1f30a3e0445efbc53e262721bf5f4af73b12`.

## The mathematical advance

Fix one of the paper's original relative continuation problems, its two retained comparison members, its complete ordered chord paths, and its original admissible exponential weight \(\delta\). At an actual solution \(u\), use the existing chart in which \(u\) is represented by state zero. Write its native residual section as \(\mathcal F(\xi,\tau,c)\).

The state space is the retained weighted \(W^{1,4}\) completion with the actual Lagrangian boundary-plane conditions:
\[
 X_\delta=\operatorname{StripW1p}(\delta,\mathrm{planes},4).
\]
Its target is the retained \(\operatorname{StripLp}(4)\) space \(Y\). The coordinate section represents the actual framed physical residual multiplied by \(e^{\delta|s|}\) in that \(L^4\) target. These state spaces are Banach spaces; the Hilbert spaces in the construction are the auxiliary perturbation-parameter spaces.

At \(p_0=(\tau_0,c_0)\), the contribution supplies Fredholmness of
\[
 \begin{aligned}
 L&=D_\xi\mathcal F(0,\tau_0,c_0):X_\delta\longrightarrow Y,\\
 \widehat L
 &=D_{(\xi,\tau)}
      [\mathcal F(\xi,\tau,c_0)]_{(0,\tau_0)}
      :X_\delta\times\mathbb R\longrightarrow Y .
 \end{aligned}
\]
Thus both operators have finite-dimensional kernel and cokernel and closed range. The auxiliary Hilbert parameter \(c_0\) stays fixed. In the moving case, this fixes both coordinates \(c_+,c_-\), while the original selected members \(b_+,b_-\) also stay fixed.

The substantive work is identifying the actual native derivative and its full signed-end models, including the zeroth-order coefficient and moving boundary variation. The parameter column is read back from the same physical family, so
\(\widehat L(\xi,a)=L\xi+B_\tau a\) uses the genuine derivative in the neck direction. Only after proving Fredholmness of that actual \(L\) does the proof use the known finite-dimensional parameter-extension theorem.

The selected reference, completion, coefficients, section and state operator are kept together. The active `NativeSectionChosen` factory now constructs its Fredholm field in both branches. The identity branch transfers the original certified identity operator; the generic branch uses the actual signed-end proof for the section built at the same reference. The separately found indexed-zero constructor transfers the same original certificate. There is no assumption that the missing relative state operator is already Fredholm and no equality asserted with an independently selected reference.

## All nine original end cases

The original case map is unchanged.

| Paper constructor | Retained case |
|---|---|
| `ordinary` | Ordinary graph-stage round trips |
| `compactPhysical` | Original physical cylindrical end data |
| `compactFinal` | Literal final-time compact data and its own lower brane |
| `ordinaryToIncoming` | Ordinary to original incoming data |
| `incomingToOrdinary` | Original incoming to ordinary data |
| `selectedCompact` | Selected compact endpoint data |
| `ordinaryToSelectedIncoming` | Ordinary to selected incoming data |
| `selectedIncomingToOrdinary` | Selected incoming to ordinary data |
| `selectedMoving` | Selected moving boundaries, in both orientations |

The compact adapters quantify the original intermediate datum and both chosen family members. The incoming adapters preserve the full chord maps and use the established carrier equality; they do not replace the endpoint geometry. The compact result allows nonzero endpoint Hamiltonians. In the moving result, zero-H information applies to the original endpoint datum and does not replace the relative operator.

## Hypotheses and neighboring work

The input remains the paper's original geometric and endpoint packets: admissible comparison families, fixed selected members, the original common weight and endpoint spectral/rate certificates, and an actual solution with the prescribed full chord paths. The selected wrappers derive the required full end jets and Lagrangian geometry from those original suppliers. The simultaneous identity-regular selector additionally uses its existing selected-stage regularity, selection windows and incoming-stage side condition.

This is a reduction of the missing actual-operator attachment to established end/Fredholm analysis. It does not construct an actual solution, choose a generic perturbation, prove positive-neck surjectivity, or establish Fredholmness after allowing all infinite-dimensional Hilbert parameter directions to vary.

The compact wrapper includes the algebraic one-real-column index shift. This does not identify the state index with the full geometric Maslov formula or prove the paper's low-index broken-configuration classification. Those require their own index, regularity, compactness and gluing inputs. Global native/weighted chart coverage and parameterized collars also remain separate.

In current main, the target action is Open, `parameter-sections` is Open, ordinary continuation `fredholm` is Formalized, and `identity-face-regularity` and `parameter-universal-onto` are Conditional. The source contribution keeps the identity-onto conclusion attached to the same active section but does not silently promote those neighboring actions.

## Exact current-paper checks

The complete target JSON at current main is identical to the previously reviewed target, including status, statement, assumptions, dependencies and witnesses. Its canonical sorted-JSON SHA-256 remains
`331d0f7e6150f5c4ad565a79922117ab629b7706b2b25e209be6f103b4512096`.

The manuscript changed from blob `e3e8e195aaad7acdf6435d6756e567a9e123a809` to `f45cc5b957231a1cbf03122d6fd88180cb00fda1`. The complete diff has 61 hunks. The 2,830-byte block defining the actual \(H_{T,c}\), retaining \(b_\pm\), and describing compact relative round trips is literally unchanged; its SHA-256 is
`04e7976295df814fcf13e7d3245091a21560a92a7b9d95f955817e4dada7d8b1`.

The new low-index paragraph distinguishes fixed-neck state index from the additional real parameter, as this contribution does. The corrected-composition paragraph explicitly uses the same positive weighted \(W^{1,4}\) completion, full chords, caps and weight. New weak/native recovery and moving-boundary straightening text retains the full residual and actual displacement. Their later gluing conclusions are outside this action.

The wider revision replaces unnecessary global homology/square-zero use with finite strip-operator kernel-image identities; the local vertex square calculation remains. It also makes extra hypotheses for prescribed rotations explicit. These peer changes are preserved. This review checks their compatibility with the Fredholm action; it does not certify every new global manuscript assertion.

No relevant mismatch or paper amendment was found for this contribution.

## Integration and publication boundary

Complete Git-tree comparisons verify both directions of integration e4ca:

- Relative to f66, its only changes are the exact 58 current-main paths, with identical old/new blobs.
- Relative to f983, its only changes are the exact 62 contribution paths, again with identical blobs.
- The two path sets are disjoint.
- All 50 guarded Lean/configuration/controller/manifest entries remain identical to f66.

The new peer manuscript, blueprint reduction, generated metadata and layout bytes therefore remain intact. Future publication must use this current-main state, or a separately reviewed later state, with fresh metadata and layout preimage pins. It must not restore the historical blueprint tree held on a preparation branch.

The current compiler diagnostics are being repaired separately. This addendum provides source, contract and integration review only: it does not accept a Lean build, publish evidence or change any action status.
