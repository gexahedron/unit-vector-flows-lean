# Endpoint and Hamiltonian convention review

## Finding

The manuscript and native count code deliberately use opposite input-end
conventions. This is already represented by explicit existing source; it is
not a new geometric gap. The manuscript's increasing-longitudinal arrows
read a strip from its negative end to its positive end. `Floer.Strip` calls
the positive end `input` and the negative end `output`, and native matrices
use output rows and input columns. With the same geometric strips and the
same weights, the matrices are transposes.

A short explicit convention paragraph is the minimal safe paper change.
Globally changing the paper's end names would also require changing its
labelled-boundary and gauge formulas, so it is unnecessary. No native theorem,
selected witness, signed class, count definition, or graph action needs to
change.

## Exact existing source correspondence

`JainFirst/Floer/StripCore.lean` defines `atOutput` at `chordStart` and
`atInput` at `chordFinish`. `NativeHeightFiniteVertex.lean` defines the
actual finite matrix with rows indexed by outputs and columns by inputs.

The correspondence is explicit in the existing code:

- `JainFirst/Pairwise/VertexCounts.lean`, `VertexStrips.reverseEnds`, uses
  exactly the same strips, finite carriers, exponents, and marks with the
  two endpoint indices exchanged.
- `VertexStrips.count_reverseEnds` proves that its matrix is the transpose
  of the original matrix by `rfl`.
- `VertexEndOrder.count_zero` transfers vanishing between native and
  increasing-longitudinal conventions by transposing twice.
- `JainFirst/Pairwise/VertexParametricCount.lean` explicitly documents the
  increasing paper arrows and defines their native strip arguments in
  reverse order. `vertexParametricStrip_atSource` uses native `atOutput`;
  `vertexParametricStrip_atTarget` uses native `atInput`.

These are existing correspondence results. This review does not revive the
older marked-count proof route or claim any new completion of its geometric
premises. It uses the actual endpoint and transpose definitions to verify
the conventions.

## Downstream audit

| Object or identity | Effect of exchanging the input-end convention |
| --- | --- |
| A physical strip and its Floer equation | None: the same map is retained; no source reflection occurs |
| Oriented labelled class and scalar weight | None: the oriented surface is unchanged, so the weight is not inverted |
| Matrix | Transpose in the basis of the same complete finite chord set |
| Curvature identity | `(D^T)^2 = (D^2)^T`, so the scalar multiple of the identity is unchanged |
| Zero matrix | Equivalent to zero of its transpose |
| Floer complex | The algebraic dual finite complex, in the dual generator basis |
| Acyclicity and nonvanishing | Preserved by finite-dimensional vector-space duality |
| Continuation map | Transpose, with its source and target complexes exchanged |
| Composition | Order reverses: `(AB)^T = B^T A^T` |
| Chain-map and chain-homotopy equations | Transpose to the corresponding equations on the dual complexes |
| Fredholm index and expected dimension | Unchanged: the physical map and linearized operator are unchanged |
| Mod-two endpoint parity | Unchanged by reversing the two endpoint labels |
| Triangular two-block complex | Becomes lower triangular; exchanging the two dual blocks returns the displayed upper-triangular form |

The manuscript counts moving continuation strips in both directions and
constructs inverse maps up to chain homotopy. These properties persist after
dualizing and reversing the order of composition. Its two-of-three
acyclicity conclusion is symmetric in the two end blocks, so no geometric
ordering assertion is lost. The phrase "in an appropriate order" in the
two-block decomposition already allows the corresponding block order.

The paper's relative-index identity compares two physical operators at the
same fixed ordered ends. No endpoint grading is redefined in that identity.
For the local parity calculation, the grading is modulo two; exchanging the
endpoints preserves a difference of one modulo two. The expected dimensions
one, zero, and minus one used for ordinary strips, continuation maps, and
homotopies refer to the unchanged physical operators.

The paper's existing formula
`boundary[u:x -> y] = e_y - e_x` and its gauge factor
`g_x g_y^{-1}` are correct in its increasing-longitudinal convention and
should remain together. Relabelling input/output alone does not justify
changing either signed class or weight.

## Minimal proposed manuscript addition

Immediately after the sentence specifying negative-to-positive arrows and
row/output, column/input ordering, insert:

```tex
Taking the positive end as input instead gives the transpose matrix
on the dual finite-dimensional complex. This changes neither the
oriented strip class nor its weight or Fredholm index. It reverses
the direction of continuation maps and the order of composition;
the curvature identity, vanishing of the differential and acyclicity
are preserved. We use the increasing-longitudinal convention
throughout.
```

This names the convention and its exact relationship without introducing
formalization-specific terminology into the mathematical exposition. The
paper's geometric formulas and all native source definitions can remain as
they are.

## The independent Hamiltonian sign convention also matches explicitly

The manuscript defines `i_X omega = -dH`; Tau Ceti uses
`omega(X_H,v) = dH(v)`. The same physical Hamiltonian vector field is
therefore represented by

```
H_native = -H_paper.
```

This is not inferred merely from energy inequalities:

- `JainFirst/Pairwise/BalancedNativeData.lean` explicitly defines the negative
  native Hamiltonian, proves its actual vector field, and proves the same
  physical Floer residual.
- For the current selected height datum,
  `JainFirst/Pairwise/TrineEndpointHessian.lean` defines
  `firstSphereHeightHamiltonian epsilon x := -epsilon * sphereCoordinate 0 x.1`,
  precisely the negative of the manuscript's positive first-sphere height.
- `JainFirst/Floer/ContinuationEnds.lean`,
  `ContinuationStrip.energy_eq_of_area_limit`, gives native energy
  `A + Hplus(input) - Hminus(output) - integral curvature`.
  Substituting `H_native=-H_paper` yields exactly the manuscript's
  `A - Hplus(x_plus) + Hminus(x_minus) + integral partial_s H`.
- The already accepted
  `blueprint/evidence/native-relative-continuation-curvature.md` records this
  precise convention comparison and the invariance of the absolute
  curvature estimate.

Thus neither a global Hamiltonian sign change in the manuscript nor a
reflection of the native strips is warranted. The endpoint transpose and
the Hamiltonian sign conversion are independent conventions, both already
accounted for in the existing source.

## Finite-energy dependency in the disc-jet layout

The analytic upgrade from uniform map convergence to higher-jet convergence
uses the local smooth equation and boundary elliptic estimates; total finite
energy is not an extra local elliptic premise. However, the original active
disc-jet contract concerns the same **native** recoveries, whose `Strip`
record includes finite energy. Its original dependency through the smoothing
and native-assembly actions already included that field. On retiring those
intermediates, preserve the finite-energy dependency for the unchanged native
contract. A drawing-order issue does not justify deleting it. Any adjustment
of affected layout positions should preserve the full mathematical edge.
