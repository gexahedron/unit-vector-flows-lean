# Complete emitted-Audit review for composition pregluing

## Status and scope

This packet prepares a read-only check of **one complete execution of the seven-origin, 54-public-head Audit**. It is not executed Lean evidence. The checker always leaves final acceptance pending: a zero checker exit code means only that the supplied log is structurally complete and internally consistent with the pinned inventory.

The immutable expected sources are Generic 0f39ec88, Tracks e4584593, Selected 8b18948e, Main 3d65019b, NativeFiniteness 2ad8e173, SelectedLimits 5a23f67d, Application df127960, and Audit 10a15b91. Full Git and SHA256 identities appear in executed-audit-expectations.json. Contribution manifest 927b3a54 contains exactly the seven implementation roots and one Audit root for continuation-homotopies--composition-preglue.

The old four-origin source630/standby0ec diagnostic does not satisfy this inventory. The current checker must reject such a log as incomplete for this scope.

## Files

- executed-audit-expectations.json: exact public heads, owners, kinds, full-definition inventory, source and manifest bindings, inherited standard controller pins, manual mathematical checklist, and explicitly unresolved execution gates.
- check_executed_audit.py: a Python 3.11+ standard-library-only reader. It reads a plain UTF-8 or gzip log, writes a JSON report to stdout, and does not compile Lean, restore caches, change repository files or call a network endpoint.
- test_check_executed_audit.py: sixteen synthetic integrity tests. Their fixtures contain invented type/body text and are explicitly not Lean proof evidence.
- This note: the external acceptance gates that the structural checker cannot resolve.

The complete readable type/body fields also reject both exact Lean pretty-printer error prefixes: `failed to pretty print expression` and `[Error pretty printing expression:`. The two added targeted tests each exercise all four readable emission sites. Raw expressions, recursive axiom checks and the complete row inventories remain unchanged.

The checker pins the exact expectation-file SHA256. A changed implementation, Audit or manifest requires an independently reviewed update to the expectations and that pin.

## Run the structural checker

Keep these three Python/JSON files in the same reviewer directory. First run the synthetic tests:

    python3 docs/validation/homotopy-composition-preglue-9bf8/reviewer/test_check_executed_audit.py

Then supply the complete raw compiler log for the successful fresh Audit execution:

    python3 docs/validation/homotopy-composition-preglue-9bf8/reviewer/check_executed_audit.py \
      --expectations docs/validation/homotopy-composition-preglue-9bf8/reviewer/executed-audit-expectations.json \
      --log /path/to/complete-fresh-audit.log.gz

Preserve the resulting JSON report together with the original complete log and its authenticated run receipt. A caller may redirect stdout to a new reviewer-owned report file.

Use one execution log. Do not concatenate incremental and fresh runs, filter out generated declarations, remove diagnostics, trim long fields, or retain only selected rows. The reader accepts either raw row lines or the exact GitHub UTC timestamp prefix. A different transport prefix fails closed and needs inspection of the actual transport before any parser change.

The default limits are 1 GiB encoded input, 4 GiB uncompressed input and 256 MiB per line. A limit hit is a failed check, never a successful truncated result. The command can raise these read-only resource bounds within its documented upper limits; doing so changes no declaration, proof option or mathematical acceptance requirement.

## What is checked exhaustively

The checker processes every tagged row and rejects malformed JSON, duplicate keys, unknown fields, unsupported Audit prefixes, repeated declarations, compiler diagnostics and mixed executions. It requires the final TOTAL row and rejects any later Audit row. It hashes the entire supplied file before and after the read to detect a changed input.

For PUBLIC rows, it requires all 54 exact names at the expected seven owners and declaration kinds: 26 theorems, 16 definitions/abbreviations, six structure types and six constructors. Complete readable and raw type fields must be present. Their content digests and compiler fingerprints must agree with the corresponding actual-origin rows.

For CONTRACT rows, it requires exactly one complete body row for every actual-origin definition. This includes all 16 explicit definitions and every generated or private definition reported by the pinned Audit. An explicit/generated marker mismatch, a missing generated body, an extra body, an owner mismatch or a visible pretty-print omission fails.

For AXIOMS rows, it consumes the complete actual-origin inventory, including names outside the public namespace. It rejects a new originating axiom, unsafe/partial flags, missing required public membership and every recursive axiom outside propext, Classical.choice and Quot.sound. Required public heads must actually be exported and non-private.

All seven ORIGIN summaries are recomputed from the complete parsed declaration inventories. Every declaration/private/export/public-kind/explicit-definition count and distinct-axiom set must agree. TOTAL is independently recomputed across all seven origins and checked against the exact 54/26/16/6/6/16 explicit inventory.

The output includes complete public, actual-origin and definition-body name inventories, with SHA256 digests of every complete type/body representation and row. It does not duplicate the large raw expressions. The authenticated original log remains the source for inspecting those expressions.

These checks do not independently reconstruct a Lean environment from text. Completeness of the emitted actual-origin list rests on executing the pinned Audit, whose compiler-origin enumeration was independently source-reviewed. The checker catches missing or inconsistent transported rows; authenticated source, process and artifact bindings must still establish that the text came from that execution.

## External execution gates remain unresolved

Before any mathematical or blueprint acceptance, review all of the following against actual provider and controller receipts:

1. Bind the submitted source commit and actual checkout/merge commit, including the relevant parent relationship. Verify the eight exact owned source bytes and the contribution manifest at that checkout.
2. Authenticate the provider repository, workflow, run, attempt and job, along with complete logs/artifacts and their transport hashes. A successful selective cache transfer is not compiler or proof acceptance.
3. Review the actual workflow wrapper and unchanged standard ci.py/lean_gate.py/configuration pins. Verify that contribution discovery selected exactly this owned scope and enabled the standard fresh stage.
4. Require the current standard Lake recipe result, the complete fresh owned-root scope, a successful fresh Audit compiler exit, and a direct hash binding from this checker input to that fresh receipt. Historical imported cache provenance and local diagnostic passes are distinct evidence.
5. Execute this checker on the complete fresh Audit log. Reconcile all PUBLIC/CONTRACT/AXIOMS/ORIGIN/TOTAL rows and preserve its complete report.
6. Review the actual emitted public types, structure/constructor field contracts and complete predicate/definition bodies against the paper contract. The source review alone does not establish those elaborated statements.
7. Confirm every executed recursive-axiom row is within Std3 and every safety/partiality flag is false. Do not infer this from a source guard, a partial streamed log or a process interruption.
8. Only after these steps may the parent reviewer make an explicit final acceptance decision and publish any conditional blueprint update.

The checker deliberately reports these gates with null/unresolved values and final_acceptance=false. Even if its structural_status is passed, acceptance_status remains PENDING_EXTERNAL_EXECUTION_AND_MATHEMATICAL_REVIEW.

## Mathematical acceptance checklist

Review the complete emitted statements and contract bodies for the following relationships:

- The carriers contain the original full outer and intermediate Hamiltonian chords and both complete native zero-index component fibres. No sample, cutoff or translation quotient replaces them.
- Kleft/Kright, cLeft/cRight, stage, direction and the fixed original Fredholm weight remain the same. Full end paths and boundary tracks are retained.
- The original action starts with the already selected regular members. Match the accepted original regularity producer at its original Jet model and canonical instances, same retained K/c/weight and branes. The regularity field itself is not a producer and does not authorize selecting a new parameter.
- OriginalRegularIndexAt selects exactly the chart/state witness from the actual original regularity proof. The identical represented fixed-parameter derivative index agrees with the fixed geometric index at every native strip.
- The energy bound covers the whole original zero-index fibre before the sequence. Extraction thresholds are derived before any chord pair, sequence or budget.
- The selected ordered packet retains the complete original extraction data and all count, central, energy-budget and residual fields. Exclusion and convergence use the same packet and its strict subsequence.
- Native isolation uses the same zeroHomeomorph at the identical parameter. Finiteness is derived from the actual same-subtype limit. The final application does not assume Finite or sequential compactness.
- Opposite-direction chord helpers retain the entire .val path and change only endpoint-membership proofs.
- The existential neck threshold precedes every full outer/middle chord and matched zero-index pair and every larger neck.
- Both entire translated coefficient windows, original lower/upper boundaries, complete outer ends and the same autonomous middle region remain in the output. The relative perturbation assertion is exactly its residual identity.
- The remaining suppliers are the existing actual-index-attachment, fixed-index-energy, index-zero-single-level and unbroken-limit-convergence obligations. Preserve the three surviving direct blueprint needs and do not restore the retired finite-counts ID.

A structurally valid Audit can still expose a wrong mathematical statement. Any such mismatch blocks acceptance and must be reported before a status change.

The Application df127960 candidate additionally expands the literal original movingEndBrane body and imports its existing public continuationGaugeImage constructor. Its theorem statements and the 54-head inventory are unchanged; new current-recipe/fresh execution remains required. Source review: 4224e083f0fbe1b72d3d9e9928517ace0510bdbe. The checker code changes only its exact expectation-file pin for this revision; all 16 synthetic-test results and the fail-closed guard review remain applicable to the unchanged logic.


The subsequent candidate bc60230c113b2c88cc644b4ee37a4ec546089d7f changes only the spelling of the original-height constant to its exact fully qualified NativeCylindricalOriginalEnds name. The same definition is present byte-for-byte at the accepted original regularity proof and at a328. Source review: ec6c643ae5425d3e590c1f2611232115cbc583ec. All source contracts, inventory and checker logic remain unchanged; this is a candidate pin refresh, not an execution or acceptance result.


The next candidate cce77658fae7cc8abd4d701748f769ea6e9f896b changes only the two intended window projections in the same lower-brane quotation to ordinary, fully qualified NativeCylindricalTestWindow.H WB and NativeCylindricalTestWindow.C WB applications. The original buffered window and profile parameters are identical to the accepted canonical-brane producer. Source review: 47b234ff330901a8c9f92b2e7657a68afdda694f. Inventory, guards and execution requirements remain unchanged; this additional scalar pin refresh supplies no Lean/Audit acceptance.


The next candidate 315bd721b9e4b92b3f66d30fbf291e7b3b50df4c supplies exactly the original canonical cylindrical-trace atlas/manifold instances used by the accepted regularity producer and makes the same endpoint/index arguments explicit in the two finite calls. Review: 3671c46989fee65c57342ca6cf79f6660538ac46. The 54 required heads, seven origins and 16 explicit contract definitions are unchanged; the actual-origin Audit inventory and definition-body checks must include both new local instances. Application source-check anchors are now 183 and 225. This scalar checker-pin refresh has not been run through Python load_expectations because the executor is offline. Its bytes and reversible delta were checked in JavaScript; fresh CLI execution remains required when an actual Audit log is received. No Lean/Audit acceptance is claimed.
