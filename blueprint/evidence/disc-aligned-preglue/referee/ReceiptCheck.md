# Executable receipt acceptance

## Current status

**PENDING.** The first run of `check_receipts.py` checked the current
compiler, the actual Lean source headers and the `Geometry` receipt
successfully. The other eight owned module receipts, final consumer
receipt and audit transcript were absent. This is not packet acceptance.
Run the checker again after the compiler queue and final consumer finish.

From the repository root:

```sh
python blueprint/evidence/disc-aligned-preglue/referee/check_receipts.py
```

The checker is read-only and writes its JSON result to standard output.
Exit `0` means every listed gate passed; exit `2` means evidence is
missing, stale, inconsistent or failed. The checker does not run builds,
modify receipts, restore archives or change blueprint status.

## Fresh compilation gates

The required targets are all eight implementation modules, `Audit`, and
the separate four-theorem `Check.lean`. Their receipts are in
`build/receipts` beside the repository. Implementation receipts use the
full dotted module name; the consumer key is
`DiscAlignedPreglueRefereeCheck`.

For each target the checker verifies the exact current source and
configuration, actual header imports, complete direct-import source and
six-artifact input set, identical before/after snapshots, successful
compiler exit, warning-as-error flag, compiler identity, all six current
output hashes, and the transcript hash. Changes during acceptance also
make the result pending. The compiler executable is checked against the
retained Lean 4.36.0 identity and recorded official release digest.

The authenticated `Audit` transcript must contain exactly eight origin
summaries and the exact forty public heads listed in the current audited
source. Every declaration row, including private/generated declarations,
is checked against the origin totals. Recursive axiom rows must contain
only `propext`, `Classical.choice`, and `Quot.sound`; the union and final
summary must be exactly those three. Compilation of the audit additionally
executes its public-export, actual-origin and declaration-kind guards.

## Cached dependencies are a separate claim

The scoped builder itself admits inherited modules to its completed set
when their artifacts are present. That check alone is not transitive
acceptance. The retained transfer provenance is therefore checked
separately, and the heavier recursive verification is deferred until all
ten fresh target receipts and the audit have passed.

The checker binds original inherited receipts to the authenticated
installation inventory, parses the current project import headers with
Lean, and rechecks every recursive project receipt's current source,
configuration, import artifacts, outputs, compiler and transcript. It
also checks the separately recorded source/configuration and artifact
closure results, current consumed external artifact hashes, package
revisions, clean tracked package sources and external split-file
completeness. The installation was an authenticated transfer; this
checker does not recopy or unpack its multi-gigabyte archive.

The current transfer contains 2,792 inherited project modules. Its
recorded checks cover 69,720 project artifact input edges and 6,516
direct external artifact inputs; the exact scope is checked again by
the executable gate. Some original inherited receipts did not enable
warning-as-error. The report counts those rather than relabelling them
as new strict compilations.

External package caches remain pinned cached inputs. Their complete
transitive output presence is not presented as a fresh source build.
The trust boundary is the recorded clean package/cache provenance and
authenticated consumed input identities. Only the newly issued fresh
receipts establish compilation during this session. This artifact
check supplements the independent statement/source review in `Check.md`;
it does not replace that review or prove the still-open gluing claims.
