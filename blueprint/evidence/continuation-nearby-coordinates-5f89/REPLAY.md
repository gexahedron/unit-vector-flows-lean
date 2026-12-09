# Replay the original continuation nearby-coordinate evidence

This packet preserves the complete original provider ZIP, without repacking it. Its transport inventory does not establish mathematical acceptance. The existing receiver checks the full producer, all 19 strict roots, original dependency receipts, and the complete audit; original-contract review remains separate.

Source: `95dbf685145cff27685b7b7686850f3c06427dc4`. Full producer run: `48257053864`, attempt `1`. Artifact: `16262056007`. Original ZIP: `28280794` bytes, SHA256 `9f8fc89a660dd22e5adf034c8915124b0578116c133e863beefd8559845fc574`.

Receiver source commit: `c57f16fc987819adb053edacba3c5bf4faba15af`. Transport source commit: `c57f16fc987819adb053edacba3c5bf4faba15af`.

Use Python 3.11 or newer and a Git checkout containing the exact source commit and its referenced historical source objects, plus the receiver and transport source commits above. No Lean installation is needed for evidence replay. Set PACKET and PROOF_CHECKOUT to absolute paths, and REPORT to an unused path outside the packet. The command reconstructs original bytes in temporary storage and invokes the pinned, unchanged receiver. It also checks that the new report agrees with the preserved report. Allow space for the original ZIP and the receiver's bounded extraction.

```sh
python3 "$PACKET/transport.py" replay --packet "$PACKET" --repo "$PROOF_CHECKOUT" \
  --binding-sha256 21e10044dfe5bbc0b0de3e0bdbd59e00ee16f8d5a715fe37bbcf56e03e5603e2 \
  --inventory-sha256 9d4f60af024a653752fe0f92908425ab39d289c424ab88d4de6be9f9dae55260 --output "$REPORT"
```

Metadata bytes are the independently retrieved GitHub provider/run records. The stored verification report is a prior result, not a substitute for replay. ZIP parts are ordered by the checked inventory and have exact 128 KiB boundaries, except the final part. Publication adds only this directory on the fixed owned evidence branch; it does not change sources, audit code, manuscript, or blueprint status.
