# Independent patched-parent restoration review

Reviewed in full: `JainFirst/Unconditional/ContinuationLevelClass/PatchedParentJunctionRestoration.lean`, blob `016c02c16bc4aaade0770e24a00db072ecdc91d7`, 182 lines and three public heads. The exact existing restoration theorem was independently fetched at frozen source 92ddb586935cd4cd0b05a08ec44e80a5bcb5b068: `OriginalWholeMarkConvergence.lean`, blob `f13454b619414efa254301de70dd3a593c0a773c`.

## Result

The mathematical contracts and quantifier structure pass independent source review. No correction is requested.

The first theorem converts convergence of every strict exterior probe sequence into eventual uniform control on one fixed source neighborhood for each target neighborhood. Its contradiction proof produces bad points within radius 1/(k+1), with arbitrarily large original indices. The recursive lower bound forces the chosen original indices to be strictly increasing. Every selected bad point is in S and satisfies the original index-dependent exterior predicate. The shrinking radius gives convergence to q, while the assumed probe convergence contradicts persistent exclusion from the target neighborhood. The exterior need not be open or closed. The source metric assumption is the appropriate sequential/diagonal hypothesis; the target need only be topological.

The second theorem controls a finite family of actual cap regions. Finiteness is used exactly to obtain one eventual index for their shrinking bounds. Continuity of the parent at q supplies a tolerance for parent values at nearby attachment sites. If a point lies both near q and in a sufficiently small cap around its site, the triangle inequality puts that site in the parent continuity neighborhood. The uniform vanishing cap error then gives the desired target distance by a second triangle inequality. The sites are required to lie in S; they need not all equal q, and no false equality of distinct attachment sites is inferred.

The final theorem combines the same complement v on both regions. Outside all cuts, v is within the stated vanishing error of the original map u; inside a cut, its value is within the same error of the matching parent value. The original strict-probe result supplies the exterior neighborhood estimate. The two radii are intersected, and the two eventual estimates are combined. This gives exactly the existing restoration theorem's whole-neighborhood hypothesis on S at each point of the closed exception set F. The existing locally uniform convergence away from F and continuous parent then yield locally uniform convergence on all S.

There is no PDE, energy identity or maximality premise on v. The original map u remains distinct from v, and original probe control is not silently transferred to a modified equation. The quantitative cap-image and exterior-error estimates remain explicit construction inputs; the theorem does not claim to produce those estimates or assume the final whole-domain convergence.

## Applicability and status

This is the appropriate topological assembly consumer after actual original junction estimates and actual cap estimates have been constructed. Its strict-probe hypothesis quantifies over every selector, its neighborhood radius may depend on the target neighborhood, and its eventual index is not asserted uniform over every radius or cut choice.

The three heads are isolated source drafts outside frozen15. This is a source contract review, not compiler evidence. It does not by itself close the finite-forest class conservation action.
