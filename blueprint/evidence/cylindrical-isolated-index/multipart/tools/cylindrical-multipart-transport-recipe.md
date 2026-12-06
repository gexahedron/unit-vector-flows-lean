# Exact multipart publication transport

This separate adapter handles the observed GitHub connector request-size limit. It is a lossless transport operation after ordinary staging, not another proof check. The frozen hosted assembler, publication stager and integration consumer are unchanged. The adapter and reconstruction helper have been prepared for source review; they have not been executed at preparation time.

## Exactly two identified files

The adapter partitions only these two publication copies:

- `hosted-evidence.zip`: the original provider ZIP, 16,809,784 bytes, SHA-256 `b2a94cb232207142828a3a158e2bf96b2f3e4bf0dfb34ae50ae8a761904afb90`.
- `raw-hosted/ci-bootstrap/external-artifacts.json`: the original external artifact inventory, 16,585,995 bytes, SHA-256 `e743d44b17446cb8a49352c8450603f20ae41626337ff598b2ed324f284ad2e0`.

Both originals remain unchanged in the pending assembler bundle and original staging directory. The inventory JSON also remains inside the exact provider ZIP. No other producer JSON is split or rewritten. The completed 8,601,128-byte critical-text archive fits the connector and retains its ordinary file, path and hash, as does its sidecar.

With `--part-bytes 6291432`, the ZIP parts have sizes 6,291,432 / 6,291,432 / 4,226,920 bytes; the external inventory parts have sizes 6,291,432 / 6,291,432 / 4,003,131 bytes. Parts contain consecutive original bytes without compression, recompression or text conversion. The configurable part size is capped at 8 MiB. This particular size matches the six independently hash-checked blobs already prepared by the coordinator.

## Run only after source review

The input must be the complete accepted stage produced by the frozen stager, before applying integration. Supply its exact outer certificate hash. The destination must be a new disjoint outside directory; the adapter rejects Git checkouts, symlinks, occupied output paths, unsupported source schemas and stale input reads.

```bash
python /workspace/scratch/8cfeab54e326/build/package_cylindrical_multipart.py \
  --stage /absolute/path/to/original-publication-stage \
  --certificate-sha256 EXACT_ORIGINAL_STAGED_CERTIFICATE_SHA256 \
  --output-stage /absolute/path/to/new-multipart-publication-stage \
  --part-bytes 6291432
```

This writes only the new outside stage. It never mutates the original stage. Each produced part is checked on disk, then the finished parts are independently streamed in order and required to reconstruct the exact original digest and byte size. Missing, duplicate, reordered, extra or changed parts are rejected. The final outer wrapper is written last. A failed operation leaves an incomplete output directory; retry in a new directory.

## Explicit representation and inventory

For each logical file, `multipart/files/<original-relative-path>.parts/manifest.json` has schema `gexahedron.concatenated-file-parts/v1`. It records the original publication path, original SHA-256/size, exact part size, and an ordered array of part indices, offsets, relative filenames, byte counts and SHA-256 hashes. The manifest's file paths are relative to its own directory.

The live outer wrapper changes only these transport fields:

- `verification.hosted.archive` retains the original ZIP `sha256` and `bytes`. Its unavailable `path` becomes the explicitly logical `originalPath`; `representation` and `partsManifest` point to the physical reconstruction manifest. The ZIP hash is never presented as the hash of that manifest.
- `verification.hosted.externalFoundation` retains `inventorySha256`. Its unavailable `inventoryPath` becomes `inventoryOriginalPath`; `inventoryRepresentation` and `inventoryPartsManifest` identify the physical reconstruction manifest. The reconstructed JSON hash and manifest hash remain distinct.
- `publication.supportInventory` points to the regenerated physical inventory. `publication.transport` binds the global transport record and original staged-certificate hash. All original source, receipt, audit, compiler, Git, date and proof-acceptance fields remain unchanged.

The version-two `publication-files.json` separates `files` physically present in the published support tree from `reconstructedFiles`. It hashes every part, parts manifest, tool, provenance record and other stored support file. The ordinary critical-text archive and every other unchanged support file remain in `files`. Logical originals are listed only in `reconstructedFiles`, with their exact hashes/sizes and physical parts-manifest locators. The inventory excludes itself and the outer certificate/integration record, preserving the existing acyclic hash structure.

`multipart/transport.json` binds both reconstruction mappings and the exact reconstruction helper. The original small staged wrapper and original support inventory are preserved unchanged under `multipart/provenance/`, explicitly as historical records with their original reference base. They are not represented as newly relocated live certificates. The original pending candidate and every producer/receipt record remain byte-identical; their historical large-file locators become directly resolvable again after reconstruction.

An inverse-delta guard restores the two original representation objects and original publication fields in memory and requires equality with the complete original parsed wrapper. The adapter therefore cannot silently change a proof conclusion or its evidence identities while changing transport.

## Reconstruct either original

The published tree includes the standalone helper at `cylindrical-isolated-index/multipart/tools/reconstruct_cylindrical_file.py`. Obtain the manifest hash from the accepted outer wrapper or its bound transport record, and select a new output path outside the parts directory:

```bash
python reconstruct_cylindrical_file.py \
  --manifest /downloaded/multipart/files/hosted-evidence.zip.parts/manifest.json \
  --manifest-sha256 EXACT_ZIP_PARTS_MANIFEST_SHA256 \
  --output /existing/directory/hosted-evidence.zip
```

For the external inventory, use its corresponding manifest and a new output named `external-artifacts.json`. The helper checks every part and the concatenated original before creating the final output path. An incomplete reconstruction has a `.partial` suffix and is not accepted. Existing outputs are never overwritten.

To recreate the entire pre-transport stage, work in a separate copy, reconstruct both logical originals at their original relative locations, and use the preserved original wrapper/inventory records. The unchanged pending bundle and original stage already provide that original layout directly.

## Final acceptance and publication

The adapter prints the new outer certificate, inventory and transport-record hashes. Root must review the actual partition hashes against the six prepared blobs and approve this final wrapper's exact hash through the existing `--accept-final` integration gate. The unchanged integrator does not itself verify multipart files; that verification belongs to this explicitly reviewed transport step and root's final publication review. The final root transport/integration review is kept outside the self-inventoried support subtree to avoid a hash cycle. This operation supplies no compiler, mathematical, node-status or merge result.
