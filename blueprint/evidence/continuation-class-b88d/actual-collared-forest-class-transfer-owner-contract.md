# Exact coefficient-to-outgoing collared conservation transfer

Status: implemented source only; independent review and strict compilation remain pending.

Source: JainFirst/Unconditional/ContinuationLevelClass/ActualCollaredForestClassTransfer.lean.
Final source blob37325955c7c6b12248d62dc8d831564965c86adb,225lines,2public theorems.
Direct mathematical sources: CoefficientCollarClassTransport7e18b1514117b698b6fcb78e5f86ae842a5dfc5a and FrozenGraphClassTransport54fed01b465a169acf3f42bd85df19e9dcc1c518.
The collar source has independent review53a02d3c9e8d8c97f4e8c72ed922a6c073598230. The same-frozen-node source is separately queued for independent review.

## Public contract

The pointwise theorem uses the original sequence u, an actual original packing P of u, and the same supplied T on P. Its frozen root datum uses the supplied original data, point, continuous graph profile and filled attachment, with the actual unchanged upper support. Each node in both class sums is indexed by the same Fin N.

The finite nonempty level chain keeps every component's original continuation datum, lower profile clock, full input/output chord, and square. Its hypotheses explicitly retain:
- the complete matching inner chord paths;
- matching inner finish/start clock values;
- the complete original output path identified with the first level output;
- the complete original input path identified with the last level input;
- the corresponding original/first output clock equality;
- the corresponding original/last input clock equality.

All six matching hypotheses are explicitly included in the public section contracts. No endpoint-chain vanishing, closed-opcycle restriction, replacement strip or graph-label equality is asserted.

The source concludes an equivalence: the original coefficient conservation identity holds exactly when the outgoing collared conservation identity holds, with the same frozen-node outgoing representatives. The eventual corollary takes only the eventual coefficient identity as its algebraic premise and preserves the caller's selector literally. It does not assume the desired outgoing equality and chooses no further selector.

## Proof

For the original strip and the complete finite chain, the two proved collar formulas retain input-minus-output end-correction squares. Full outer path and clock readbacks identify the remaining two chain corrections with those of the original strip; the previously proved finite telescope cancels all inner corrections.

Each outgoing node's inclusion image is its literal T.coefficientNodeClass by the same-frozen-payload readback. Consequently the difference between the two sides of coefficient conservation is exactly the image of the difference between the two sides of outgoing collared conservation.

The literal outgoing-graph coefficient inclusion is injective on all PolygonClass opcycles. Applying this injectivity gives the forward direction; functoriality gives the reverse direction. All arguments use integral classes, with no scalar evaluation or modified-map PDE.

## Connection to the completed-forest sewing output

The current completed-forest sewing theorem358a expresses the same raw identity using signedSquareClass on the original square and the actual level squares. The existing coefficientView_class_readback identifies these literally with the coefficient classes used here; boundary membership proofs do not alter the class. Its selector P.subsequence o sigma o tau is supplied unchanged to this corollary. A later actual matched-level adapter must provide the already retained full chord and clock readbacks and identify each level square with its original continuation member.

No whole-action closure or executable acceptance is claimed in this source-only checkpoint.
