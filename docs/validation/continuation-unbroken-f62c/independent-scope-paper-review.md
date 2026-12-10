# Independent scope and manuscript review

Reviewer: root, distinct from the Fibre author. Date: 2026-12-10.
Status: source review only; compiler and executable evidence are pending.

## Retained fibre identification

The newest Fibre source is e7c54b6790575c1a2bfa66297c2870b82696335d,
blob 82bf9a636266300a3b08b90bdef302e61d5dbc69. Root read that exact source.

The new theorem retainedIndex_iff_index_of_nativeRegularAt_and_readback correctly identifies existential retained-state index-k membership with a caller's pre-existing index-k predicate, under NativeRegularAt and readback of that same index from every retained witness. The forward proof reverses the readback and composes it with the witness's index equality. The reverse proof obtains the exact chart/state data from NativeRegularAt and composes its readback with the caller's index equality.

This is conditional identification. The same-operator readback, including independence from the chosen retained chart where required, is not proved by the theorem. The source now consistently calls the carrier the retained regular-witness index fibre. At k=1 its clauses match the existing ContinuationClassLocalConstancy.HasRetainedIndexOneWitness; the induced topology uses the same literal native map. No extra import or geometric assumption is hidden.

The exhaustive Audit enumerates every actual originating declaration in Fibre, so the new theorem is included automatically. The previously reviewed nhds_induced/tendsto_comap_iff tactic repair remains present.

## Manuscript scope

Root inspected the original manuscript at baseline 717b24503cb7d36351ad7780c12c8680666de581:
paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex.

The fixed-index energy paragraph in sec:intersection and the end of the proof of prop:cone in subsec:cobordism use energy bounds and compact target windows to obtain compactness up to breaking and finite regular zero-dimensional moduli. The blueprint's unbroken-limit action expands the implicit no-breaking/no-concentration convergence step. There is no separate manuscript lemma bearing that blueprint action name.

The source's energy bound, residual-window clause, matched central level and lack of concentration are the corresponding upstream outputs. The new uniform-tail proof keeps the same original extraction and upgrades its local uniform convergence to whole-square convergence. It treats a fixed continuation datum K; varying round-trip H_(T,c) families remain outside this action. Selected regularity is needed for the retained-witness fibre conclusions.

Native endpoint names have the convention output at minus infinity and input at plus infinity. They correspond to the paper's negative and positive complete chord paths respectively. Source proofs retain that convention consistently.

No mathematical contradiction or manuscript amendment was found. The remaining index-provider and carrier-identification obligations are formalization boundaries, not completed geometric constructions. The original action remains Open with its original seven prerequisite arrows.
