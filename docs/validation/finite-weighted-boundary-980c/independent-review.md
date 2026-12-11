# Independent acceptance of the generic finite weighted boundary module

Reviewer: agent `proof_reduction`, 11 December 2026. This is a separate read-only review of the source and final fresh compiler evidence produced by `blueprint_audit`. I did not implement the module or its audit. The decision below accepts the generic mathematical declarations only. It does not promote or retire any native blueprint action, establish a geometric compactification, or claim a whole-project build.

## Decision and exact reviewed files

**PASS for the generic module, its public contract, and its fresh strict evidence.**

The final reviewed source hashes are:

| File | SHA-256 |
| --- | --- |
| `JainFirst/Pairwise/FiniteWeightedBoundary.lean` | `0c2847b182d51f35ebf21a2f6a1fc7b20ff57ad62ab18a51d4903edfb6a7d94b` |
| `JainFirst/Pairwise/FiniteWeightedBoundaryAudit.lean` | `d0650c8d52e76f42b2737093ad648de4128fd2398061e04ebdab52be1542e91c` |

The contribution manifest names the implementation root and its exhaustive audit explicitly. Its action field is an ownership label; this review does not treat it as native-action acceptance.

## Fresh compiler evidence independently checked

Final run: `.lean-ci/runs/1796953780404110302`.

I inspected `summary.json`, `strict-results.json`, `strict-inherited.json`, the entire source and audit source, and the actual generated audit records in `logs/JainFirst.Pairwise.FiniteWeightedBoundaryAudit.log`. The earlier 22-head run is superseded by this final run, which includes the endpoint-coordinate transport lemmas.

Both owned roots have a fresh strict command with `-DwarningAsError=true`, exit code zero, `status=passed` and stable inputs. The strict inherited receipt contains no borrowed roots. The compiler is Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; the compiler binary SHA-256 is `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`.

I independently recomputed the two current source hashes, both log hashes, the compiler hash, and EVERY recorded direct-import and strict-output artifact hash. All matched, with no missing artifact or mismatch. The audit imports the freshly checked implementation artifacts from this exact run, not an earlier cached implementation. The implementation log is empty. The audit log SHA-256 is `4be8ed796f75230c936bc767b33c07f420defb5ec91f9df3d3d7ddaedb1e8595`.

The run plan's source commit is baseline `bb4df67c3a8c4d4aa726b09c281c45eec1db7e19`, with the two new source contents identified by their hashes. Publication must retain these exact contents or supply fresh evidence after a source change. This is local compiler evidence, not a hosted CI result and not whole-project validation.

## Exhaustive origin and public-contract audit

The audit enumerates declarations by Lean's actual module index in the full imported environment. It does not use a namespace-prefix approximation. The implementation is both a direct public import and a direct import-all. The required public declarations are checked in both full and exporting environments, checked nonprivate, checked for actual owner and kind, and checked to have closed elaborated types.

The final generated log has:

- 38 distinct actual-origin declarations, including two private declarations;
- 29 distinct required public heads: 20 theorems and nine definitions/abbreviations;
- all 29 full elaborated public types, with no omission marker;
- all nine full definition bodies, with no omission marker;
- 38 recursive axiom records, covering every actual-origin declaration;
- no axiom outside `propext`, `Classical.choice`, and `Quot.sound`.

The generated types contain 166142 characters and the expanded definition bodies 13001 characters. I checked the record inventories and the source signatures/bodies against the final source hashes. The generated contract bodies have no `sorryAx`, admitted term, or omitted term. The auditor rejects duplicate owners/heads, wrong owners/kinds, missing or nonexported required heads, open elaborated terms, omitted renderings, and any extra recursive axiom.

## Mathematical contract review

### Counts on distinct complete carriers

For `F : I -> O -> Type*` with each fibre finite and its supplied weight `w`, the definition is literally

`countMatrix F w o i = sum (u : F i o), w i o u`.

The source is the column index and the target the row index. `countLinearMap` is the `Matrix.mulVecLin` of exactly that matrix, rather than a separately supplied operator. I and O may be different types. There is no diagonal/off-diagonal omission, selected finite subcarrier, quotient replacement, class truncation, or independent generator enumeration in either definition.

`countMatrix_eq_of_fibreEquiv` uses a full weight-preserving equivalence of the supplied fibres. `countMatrix_eq_one_of_identity_fibres` derives the identity matrix from empty off-diagonal fibres and an actual unique diagonal element of weight one. Thus the later native identity-count application need not assume the target matrix normalization as an extra geometric hypothesis.

### Ordered pairs and the chain equation

`PairFibre A B i o` is exactly `Sigma m, A i m × B m o`, over the entire intermediate generator type. `pairWeight` is the later weight times the earlier weight. `pair_sum` identifies its full finite sum with the `(o,i)` entry of `countMatrix B wB * countMatrix A wA`.

`ChainBoundary` is the tagged sum of `PairFibre RIn C` and `PairFibre C ROut`. Its weight and sum use those exact fibres. The matrix theorem takes the vanishing weighted sum and concludes

`countMatrix C wC * countMatrix RIn wIn = countMatrix ROut wOut * countMatrix C wC`.

The linear-map theorem is obtained from the same matrices. The boundary-equivalence version requires a complete original boundary type, its weight, a full equivalence with this two-tag sum, exact pointwise preservation of weight, and the original boundary's vanishing weighted sum. These are appropriate geometric hypotheses; the theorem does not prove or disguise any of them.

Only characteristic two is used to turn the sum of the two terms into equality. The source does not assume that either endpoint operator squares to zero, does not require `HomologicalComplex`, and does not posit the target chain equation.

### Four tagged homotopy faces

`HomotopyBoundary` is literally

`IdF i j + (PairFibre Inc Proj i j + (PairFibre H D i j + PairFibre D H i j))`.

The exact finite sum is the `(j,i)` coefficient of the identity-fibre count plus `Proj*Inc + (D*H + H*D)`. Assuming the actual identity-fibre count is the identity matrix and that the full weighted boundary sum vanishes, the matrix and linear-map theorems conclude the required formula for the SAME supplied counts. The boundary-equivalence version performs the full finite reindexing. There is no separately assumed homotopy operator or chain retract, no filtered boundary, and no square-zero premise.

### Endpoint reversal and displayed coordinates

`countMatrix_reverse` is a definitional transpose, valid for rectangular matrices. `chainMap_matrix_transpose` transposes both endpoint differentials and the continuation matrix. `homotopy_matrix_transpose` also reverses the order of the paired comparison maps and exchanges the two end-breaking terms. Thus the statements do not silently transpose only one operator.

The final version includes the previously missing generic coordinate transport. `transportMap e0 e1 a` is exactly `e1.symm.toLinearMap.comp (a.comp e0.toLinearMap)`, where the supplied equivalences point from displayed coordinates to native carriers. Its composition, sum and identity formulas are proved. `transportMap_eq_of_intertwines` identifies it with an originally supplied displayed operator from the exact intertwining equation. `chainMap_conjugate` transports the two-carrier chain equation. `homotopy_conjugate` transports the paired maps and homotopy together, cancelling the SAME intermediate equivalence in the composition term.

This algebra is proved for arbitrary modules over the supplied commutative ring; no additional native or analytic hypothesis occurs. Actual endpoint equivalences and their intertwining must still be supplied by the existing end-block theorem in the separate application review.

## Scope of acceptance

This module resolves the previously identified generic algebra defects: distinct endpoint carriers, complete weighted pair products, the actual four homotopy tags, identity-fibre normalization, reversal of all conventions together, and exact conjugation through supplied endpoint equivalences. The final compiler/audit evidence supports these claims for the exact hashes above.

The native applications remain separate mathematical reviews. They must identify the original entire fibres, their finiteness, the installed character, actual geometric boundary equivalences and weights, the compact boundary-sum theorem, the chosen K/H members, and the original endpoint equivalences. Nothing in this acceptance substitutes for those inputs. The supporting-code PR can therefore carry this generic acceptance without changing any active blueprint status.

## Published source checkpoint and second fresh reconciliation

The exact implementation and audit were subsequently published at commit `df10b372642e28193d5f7fc3a905cbc499e6d057` on `codex/finite-weighted-boundary-980c`. The fresh post-publication run is `.lean-ci/runs/1796953917483035425`; its plan records this exact source commit. The inspected local HEAD is that commit.

I independently repeated the receipt reconciliation for this new run. Both owned roots were freshly strict checked with warnings treated as errors, exit code zero and stable inputs. There are again no borrowed owned roots. The implementation and audit source hashes equal the two accepted hashes in the opening table. The compiler hash, all recorded direct-import hashes, all strict-output hashes, both logs and all three configuration-file hashes match the actual files. There is no missing artifact or mismatch.

The second audit log has exactly the same hash `4be8ed796f75230c936bc767b33c07f420defb5ec91f9df3d3d7ddaedb1e8595`, and its parsed records again contain 38 actual-origin declarations, two private declarations, 29 complete public types, nine complete definition bodies and only the three permitted axioms. No omissions or admitted terms occur. This reconciles the generic-only acceptance to the published source checkpoint. Receipt/acceptance documentation can be committed separately without changing this source acceptance; any later implementation or audit edit requires fresh reconciliation.
