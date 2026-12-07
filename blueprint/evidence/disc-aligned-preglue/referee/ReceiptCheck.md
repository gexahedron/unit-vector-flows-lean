# Executable receipt acceptance

## Current status

**PENDING.** The first run of `check_receipts.py` checked the current
compiler, the actual Lean source headers and the `Geometry` receipt
successfully. At that time the other eight owned module receipts, final
consumer receipt and audit transcript were absent. The checker now also
supports the separately authenticated second inherited source described
below. Full ten-target acceptance remains pending; run the complete checker
after the compiler queue and final consumer finish.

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

The original transfer contains 2,792 inherited project modules. Its
recorded checks cover 69,720 project artifact input edges and 6,516
direct external artifact inputs. These original records remain unchanged.
Some original inherited receipts did not enable warning-as-error. The
report counts those rather than relabelling them as new strict compilations.

## The second inherited source

The ordinary-boundary source adds 58 inherited dependency modules, for
2,850 inherited project modules in total. It has its own installation
manifest, original inventory, unchanged raw receipts/logs, source and
artifact compatibility reports, and per-module output records. Its
provenance is distinct from the original transfer:

| Identity | Exact value |
| --- | --- |
| Original checkpoint artifact | `16077455562` |
| Original producer run | `47851010606`, attempt `1` |
| Actual proof source | `09dd1c3b5537a776a14473156fe50481cf152558` |
| Original workflow head | `f76378b86899e4897f5c39d53628bb334b56ce33` |
| Selective transport artifact | `16083496547` |
| Selective transport run | `47870275592` |

The checker pins these identities and the provider digests. It binds the
retained metadata to the bytes of `ordinary-selective-transport.zip`
without extraction, checks the selected-file inventory against the full
original inventory, and then checks each adopted receipt against that
source's original inventory. The original producer run was partial
progress with an overall failure status; only the selected successful
per-module receipts are reused. The transport performs no proof compilation.

The second source's complete expected current input set comprises 168
source/configuration files and 960 distinct artifact inputs, including
78 external parts. Its report records 1,584 project artifact input edges.
All six outputs per module and each original receipt and transcript are
rechecked. The installation order must respect internal dependencies;
the complete project header/receipt traversal then checks its surrounding
dependency closure. No owned module may be reused, the two inherited
module sets must be disjoint, and second-source modules may not also
appear in fresh receipt accounting. All 58 second-source receipts have
`warningAsError = false`; this is reported explicitly and does not relax
the strict fresh-target gates.

Verification locations are also distinguished: the remote transport
verified all 32,901 original inventory files, while the local installation
verified the 464 selected files (58 receipts, 58 transcripts and 348 output
parts). Local acceptance rechecks the retained transport packet and the
adopted current files; it does not claim to have locally rehashed the
untransferred original archive. The earlier, redundant metadata-only
`ordinary-boundary-evidence.zip` is not an acceptance input.

External package caches remain pinned cached inputs. Their complete
transitive output presence is not presented as a fresh source build.
The trust boundary is the recorded clean package/cache provenance and
authenticated consumed input identities. Only the newly issued fresh
receipts establish compilation during this session. This artifact
check supplements the independent statement/source review in `Check.md`;
it does not replace that review or prove the still-open gluing claims.
