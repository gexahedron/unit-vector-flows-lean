# Independent new-main manuscript compatibility review

Status: source and mathematical-scope review passed. This is not a claim that the entire manuscript or the open class-conservation action is formalized.

## Exact material inspected

Repository: gexahedron/unit-vector-flows-lean.

The root preservation report is Git blob `4353f1d024f3862fbc771817173b5ed235c47abb`. The paper file is `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, before blob `2525db4a4ac10a6e47f89027f1e264013f0d13ad`, after blob `e3e8e195aaad7acdf6435d6756e567a9e123a809` on new main `4a68d2bbb058137d194c295cb57c5d95852e0bf2`.

I read all eleven reported hunks and fetched both complete primary paper blobs. Every removed and added line matches its reported original location, and the unchanged segments between the hunks and after the last hunk match exactly. Thus these eleven hunks account for the complete primary delta: 333 added lines and 18 removed lines. I also read the current labelled-class definition and the unchanged continuation class-conservation action record.

## Effect of the eleven changes

| New paper location | Change | Effect on this contribution |
| --- | --- | --- |
| 389–390 | Separates the fixed-index energy bound from compactness and regularity used for finiteness. | No class-contract change. |
| 482 and 1266 | Renames the Biran–Cornea discussion as a cobordism comparison. | No mathematical input or output change here. |
| 638–641 | Explicitly distinguishes degree-two chains modulo boundaries from closed labelled homology classes. | This agrees exactly with the existing PolygonClass implementation and strengthens the need to retain full endpoint chains. |
| 796–805 | Describes tagged stable configurations, literal collars, Hausdorffness, compactness and boundary-side/marked-disc retention. | Consistent with the original-data requirement of our leaf excision theorems; it does not supply their remaining finite assembly by itself. |
| 815–821 | Explains the alternative end convention by transposing finite matrices and reversing composition. | The paper retains its displayed original end convention. Our exact lower/upper signs and endpoint paths should remain unchanged. |
| 855–856 | Says the stationary strip has Fredholm index zero and energy zero. | Consistent with the stationary contribution used in local class identities. |
| 911 | Writes Fredholm index −1 explicitly. | No class-contract change. |
| 940–1144 | Expands continuity of correction families, disc-gluing class stability and the cofinal proper-ray construction. | These are additional analytic/topological explanations, discussed below; they do not justify weakening an original-map class statement. |
| 1665–1666 | Again makes the Fredholm index −1 convention explicit. | No class-contract change. |
| 1672–1769 | Expands continuation compactification, glued-family energy convergence, cofinal collars, the boundary atlas and weighted boundary cancellation. | Uses general energy/class conservation and exact chosen families; it does not discharge our open conservation obligation by a scalar evaluation. |

## Exact class and boundary-label fidelity

The updated paper defines the mapping-cone group as degree-two chains modulo degree-three boundaries and calls its zero-boundary elements closed labelled classes. In `JainFirst/RelativeEvaluationCore.lean`, blob `bd0bb2257d6534ed9ae069edb0be5d0c8f4d26ef`, PolygonClass is `(polygonComplex X L).opcycles 2`; the accompanying boundary map retains ambient end chains and labelled endpoints. Therefore the manuscript clarification matches the code. It would be inaccurate to describe every open-strip PolygonClass as an ordinary homology class, or replace equality in this quotient by agreement of area or Maslov evaluations.

The current paper still fixes the moving lower coefficient label to the entire `ℂ × P′` at lines 1469–1476. This agrees with our actual moving-coefficient retract construction. No narrowing to an analytic graph track is licensed by the update.

The action record remains unchanged: the source class must equal the sum of the same matched levels and actual extracted bubble trees after one further selection, with actual frozen boundary data and retained moving collars/caps. Its status remains Open. The six listed prerequisite statuses remain proved.

## New gluing and compactification paragraphs

The disc-gluing paragraph retains the original tube, original correction norm, full chord paths and literal marked disc. It states uniform closeness of the corrected and preglued maps and a common class-stability radius for the fixed marked-disc family. These statements fit the local class-stability/surgery direction of our current work. They are not a replacement for proving the necessary closeness or for finite simultaneous neck/attachment accounting in an arbitrary extracted forest.

The cofinal-ray construction selects literal original corrected strips at physical neck parameters. Its selector need not be continuous; all derivative estimates remain in the original coordinates and scale. This is consistent with preserving original certificates on strict refinements and with not transferring a Floer equation to patched complements. The added argument does not change a lower or upper disc orientation convention.

The final energy-convergence arguments explicitly invoke general compactness and conservation of energy (and earlier class/index identities). They identify the prescribed components through actual local convergence and, for an end breaking, the exhausted positive-energy window. Consequently these paragraphs cannot be used circularly as a new proof of our open whole-forest class-conservation action. They do not assert that a vanishing scalar neck energy alone determines the integral PolygonClass.

## Conclusion and limits

I found no mismatch between this exact manuscript delta and the current 28-origin continuation-class contracts. No manuscript edit is requested by this review. All eleven parallel changes should be preserved at integration.

The remaining attachment/junction and finite class-assembly work still concerns an unproved Lean producer/consumer bridge, rather than a contradiction newly introduced in the paper. Whole-mark uniform control is a sufficient route for recursive convergence; other exact relative-class cutting routes would also require their own genuine residual-neck argument. Neither route is completed merely by the manuscript expansion.

The fresh 710923 compiler driver has been reported successful, but its lossless 55-head/one-definition audit packet is a separate acceptance check and was not yet supplied when this manuscript review was written.
