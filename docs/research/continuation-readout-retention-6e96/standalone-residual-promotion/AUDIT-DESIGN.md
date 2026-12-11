# Prospective two-owner residual-reader audit

**UNCOMPILED SOURCE DESIGN. The audit has not been executed. No mathematical or compiler acceptance is claimed by this design.**

The three proposed roots are the unchanged general Hamiltonian residual correction, the reader coefficient module with its one unused research import deleted, and this new audit. The implementation sources are frozen in checkpoint `a2757dca`. They retain the independent source reviews recorded in SOURCE-REVISION.json.

The explicit inventory contains seven public theorem types and two public definition types. It prints the complete actual bodies of preglueOutputReader and preglueReaderResidualCoefficient. There are no declared structure contracts or explicitly private theorem contracts in these two sources. Local instances, their generated constants, and all other private/generated declarations still enter the exhaustive actual-origin scan; their counts are deliberately unspecified before Lean executes.

Each owned module is directly publicly imported and directly imported with import-all. Ownership is resolved from Lean's getModuleIdxFor? and module table. Namespace prefixes do not decide ownership. Every actual-origin constant is visited once; required public heads and body contracts are reconciled with that complete scan.

The checker rejects owned axioms, unsafe/partial constants, free/metavariable/loose-bound-variable terms in types and stored bodies, missing stored bodies for theorem/definition/opaque constants, and open recursor rule right-hand sides. Recursive axiom dependencies may use only propext, Classical.choice, and Quot.sound. Full rendering enables proof terms and binder/let types, raises the printer step bound, and rejects all three ellipsis spellings.

The checker is a mechanical specialization of source-reviewed ten-core audit `3764d98b`. Inventory arrays, expected counts, labels, and comments are specialized. The origin scan, allowed-axiom policy, full body/recursor checks, public/private visibility checks, and rendering controls are retained. Empty structure/private-contract arrays preserve the same checked code without requiring contracts that these sources do not declare.

The prospective contribution file is stored under this research directory only. It names exactly two implementation roots and one audit root. It is not placed into the active repository contribution directory, and no workflow or compiler was started.

The expected public statements bind the exact nonzero-residual product rule, original compact reader carrier, original-ball coefficient germ, actual ambient residual, quantifiers before all framed centres and necks, and both signed endpoint decay conclusions. Passing a future audit would still require interpreting the printed types/bodies and fresh compiler evidence; the full sliced-inverse action remains Open.

Exact hashes and the complete nine-head owner/kind inventory are in AUDIT-INVENTORY.json. This file asserts no counts for generated declarations and no accepted equation, inverse, or whole splice-defect comparison.
