# retained-unary-geometry — durable compiler evidence

Proof source: `f1fcd301b87de447b7443ea20cfeda11ec55df67`. Hosted run: 47956577981, attempt 1; specific successful job: 147107951424.

The packet retains the exact original public GitHub artifact ZIP once. Its SHA-256 is `c72099805cd9bed8c87812a047728e5f67b461b6b765c6ae7d130188c6572129`. The ZIP contains all original raw receipts, logs, source and compiled-input inventories, owned sources, and the six actual compiler output parts for each of the **5 fresh owned roots**. Nothing in that ZIP was reconstructed or rewritten. Provider metadata, the independent checker and its exact public-source expectations/result, and the separate mathematical contract review are archived beside it.

The actual exhaustive audits observed **57 declarations** from **3 implementation origins**, including **4 private declarations**, and verified **43 required public heads**. Recursive axioms are restricted to `propext`, `Classical.choice`, and `Quot.sound`. The independent Consumer ran after the implementation roots and exhaustive Audit.

`manifest.json` records each exact native command, source/compiler hashes, all six output hashes and the observed audit counts. `outputs.md` provides the same actual output identities in readable tables. This is evidence for these pinned modules; the full project was not freshly rebuilt, and the full Jain conjecture is not asserted here. The original paper contract and remaining hypotheses are recorded in `review/paper-contract-review.md` inside the payload.

## Verify storage and extract

```sh
python3 evidence_archive.py --verify .
python3 evidence_archive.py --verify . --extract /absolute/new/extracted-evidence
```

The extraction directory must not already exist. These standard tar/gzip storage checks do not run Lean and do not grant mathematical acceptance.

## Replay the independent artifact review

After extraction, the checker reads the exact original ZIP and all saved public-source/provider identities:

```sh
python3 /absolute/new/extracted-evidence/review/review_evidence.py \
  --expectations /absolute/new/extracted-evidence/review/pinned-expectations.json \
  --proof f1fcd301b87de447b7443ea20cfeda11ec55df67 \
  --archive /absolute/new/extracted-evidence/hosted/artifact.zip \
  --metadata /absolute/new/extracted-evidence/provider/artifact.json \
  --report /absolute/new/independent-review.json
```

The portable review checks the complete original artifact inventory, source and compiler/configuration identities, fresh receipt/output/log coherence, every declared owned-import edge, all six dependency companion identities, actual-origin/public-kind inventory, and each recursive axiom row. It does not execute archived code or outputs other than the explicitly invoked reviewed checker itself. The GitHub Actions artifact may later expire; all bytes required for this review remain here.

The unchanged existing repository storage verifier uses schema `actual-continuation-endpoint-byte-evidence/v1`; this historical format name identifies the storage encoding only. The present action and proof scope are the explicit context and manifest above.
