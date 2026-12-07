# Actual continuation endpoint build certificate

This packet preserves the actual six output parts from **13 fresh native strict Lean compilations**: 11 implementation modules and two exhaustive audit modules. The sources match published proof commit `ef9e339665dee67d3ce70daf437f0691c383873d`. All native commands used `-DwarningAsError=true`, `-j1` and `-M8192` with the recorded Lean 4.36.0 compiler. Each root has its original compiler command, exit result, elapsed time, log, plan, source/config hashes, and before/after hashes of all six parts of every direct imported artifact.

`manifest.json` is the readable build certificate. `index.json` binds every archived file, every compressed part and the concatenated standard `tar.gz` payload. The archive contains **all 78 actual owned output parts unchanged**, the source copies, strict records, executed public-type/recursive-axiom audit transcripts, dependency provenance, complete observed dependency byte maps, and the independent checker scripts and reports. The source and mathematical contract reviews remain readable beside this subtree.

## Verify and extract

From this directory, the portable integrity verifier checks the compressed parts, full payload, every regular archive entry and the verifier's own recorded identity:

```sh
python3 evidence_archive.py --verify .
python3 evidence_archive.py --verify . --extract /absolute/new/extraction-directory
```

The extraction destination must not already exist. These commands do not run Lean and do not assert mathematical acceptance.

The payload is also an ordinary gzip-compressed tar archive. Its compressed length is **42,125,960 bytes** and its SHA-256 is `e0506c43ed757130321e3816e466342c3c34f02fe6c0643c27914ad87c4d4836`. To reconstruct and extract it with standard tools:

```sh
cat payload.parts/part-[0-9][0-9][0-9][0-9] > actual-continuation-endpoint-evidence.tar.gz
printf '%s  %s\n' 'e0506c43ed757130321e3816e466342c3c34f02fe6c0643c27914ad87c4d4836' 'actual-continuation-endpoint-evidence.tar.gz' | sha256sum -c -
mkdir extracted-evidence
tar -xzf actual-continuation-endpoint-evidence.tar.gz -C extracted-evidence
```

Parts have a maximum length of 4 MiB; only the last may be shorter. Their order, exact lengths and SHA-256 values are in both the manifest and index. No encoder or decoder alters the archived Lean outputs.

## What the executable evidence establishes

The two actual audit executions cover **78 explicitly required public heads** and **384 actual-origin declarations**, including private and generated declarations. Each recursive axiom set is restricted to the three recorded standard axioms. The original full typed public-head output is retained, so contract review can examine the compiled statements rather than relying on theorem-name counters.

The inherited project closure is reused with exact source/config/compiler/input/output bindings. Of the 2,867 adopted original-checkpoint project modules, **15 were originally compiled strictly and 2852 ordinarily**. Twelve other accepted modules supply the remaining historical dependencies. `ContinuationPlanarCollar` was separately replayed strictly and reproduced all six exact accepted outputs; its diagnostic trace invocation is preserved as dependency evidence and is not one of the thirteen owned root executions. Together with the owned roots these form the 2,893-module project closure. All sources and all six artifact parts of the 8,290-module external-package closure were independently checked against authenticated metadata. The exact standard Lean distribution remains the trusted runtime.

The complete original checkpoint ZIP was authenticated during recovery before its temporary duplicate was removed. The independent reviewer separately authenticated the original inventories/manifests and checked every adopted actual artifact body; it did not rehash the already-removed original outer ZIP. This distinction is preserved in the provenance.

The full project was not freshly rebuilt. Individual fresh root executions used separate private output directories and immutable exact publication of their six output parts. Their historical plan commits remain unchanged; the final frozen source equivalence and six-part dependency graph provide the common final binding. Compilation used a private serial queue invoking the native executable directly. Final mathematical acceptance and action promotion are recorded separately by the parent contribution's verification record.

## Contents

- `fresh/`: actual six-part owned outputs, raw strict receipts/plans/logs and input snapshots.
- `proof-source/`: the exact owned proof sources and compiler/package configuration.
- `audit/`: JSON readbacks from the actual exhaustive audit logs; raw logs remain in `fresh/`.
- `inherited/`, `replayed-dependency/`, `provenance/`: unchanged accepted dependency receipts/logs, exact Planar replay, authenticated producer identities, original manifests and complete import closure.
- `review/`: independent actual-byte maps, source/lineage checks and executed-audit checks.
- `helpers/`: the common compiler driver and private recovery, collection and storage scripts used for this contribution.

The archived helper scripts preserve the original local paths as provenance. The standard extraction/integrity commands above are portable; rerunning the native compiler additionally requires reconstructing the recorded source, runtime and dependency paths or supplying an equivalent explicit path mapping.
