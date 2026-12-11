# Verified recovery from the incomplete original diagnostic archive

Original parts000–007, saved by commit a31a9dd6, form a contiguous compressed
prefix. The recovery script checks their exact sizes and Git blob hashes,
streams the incomplete XZ input, and retains only complete, padded TAR members
whose contents agree with the recovered original full member manifest.

Recovered:4931 complete members,51530834 content bytes, including the full
original5079-payload manifest, all2454 original PR77 receipt/log pairs, both
PR97 logs and the saved attempted-source snapshots/local status summaries.

The next member, PR97/metadata/manifest.json, is incomplete and is not retained.
Missing compressed parts, the XZ index/footer and remaining TAR payloads have
not been reconstructed. The original full-archive digest is not verified and
complete durable local-archive availability is not claimed. The retained
parts020–027 cannot be concatenated across the missing gap.

This is historical transport salvage, not a new compiler or proof result.
