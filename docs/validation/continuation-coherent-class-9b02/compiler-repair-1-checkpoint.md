# First compiler repair after the seeded hosted build

The source at `45a4f693bb4f4fbaa43fffe2c6ad87969d58892d` reached Lean
in hosted run 48405221761, attempt 1, job 148665497886. The authenticated
baseline restore and swap reservation succeeded. Eleven unchanged
prerequisites built, and the incremental stage then reported concrete
elaboration errors in the owned Implementation. The complete failure log,
provider provenance, exact source binding and independent packet verification
are preserved in `hosted-48405221761-1/`.

This repair keeps every theorem's mathematical statement and the original
action contract. Four dependent map rewrites use proof-aware simplification;
the compact retraction proof uses the existing range/support equalities
explicitly; existing cylindrical names are fully qualified; support notation
uses the original function explicitly; and captured aliases in later variable
commands are expanded to their original targets and forms. There are no new
geometric assumptions, class identities, admission premises or weakened
quantifiers. These are source corrections awaiting the next fresh build.

The exact-body consolidation generator and mapping continue to reproduce
the baseline at 45a4f693. They are historical evidence of that consolidation,
not a claim that the subsequently repaired source is byte-identical to it.
The proof diff and independent repair review identify subsequent changes.

The independently checked failure packet is artifact 16336971094,
4,899,320 bytes, ZIP SHA256
`b6dcfe89ac5c77fdc4fd2002669cdd60c040bffc240dfd8961bb7f65f8197cae`.
All 27 payload files match its manifest. The build stopped before the
fresh strict stage; neither owned root has compiler acceptance yet.

The same run saved compatible incremental progress and portable checkpoint
artifact 16337392198. The unique scoped workflow will reuse the branch cache
on the next owned-source push and freshly check Implementation and Audit
with the unchanged canonical gates.

Current main `f733b04cb5f19babacbc90228efbb5179a9dc8e4` is integrated with
both parents preserved. Its changes do not touch our implementation, audit
or imported dependencies. Its coordination update is retained in full.
The action stays Open, all eight original prerequisites and the blueprint's
frozen layout remain unchanged, and no manuscript amendment is made.

The separate 37,964,496-byte earlier local evidence archive remains local.
Its first Create Blob upload was interrupted; a subsequent read of the
expected Git blob returned 404. No complete or partial archive publication
is claimed. Its manifest, failed-run receipts and independent incomplete
archive review are preserved separately from successful proof evidence.
