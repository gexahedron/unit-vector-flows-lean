# Independent exporter source review

Commit `01dbf67fd829a42d4cc73a33e9241d8b45a38ee9` is accepted at the source/design level for read-only transport of already verified receiver files. The complete four-file delta and every source byte were independently read and rehashed. The eight focused tests were inspected but have not been executed in the unavailable environment; they must pass before this helper is used for evidence review.

The exporter matches the actual pinned receiver's retained-file inventory and status schema. It requires exact metadata pins, canonical relative paths, no symlinks below the chosen nonsymlink root, bounded file sizes and selections, original full-file hashes, exact base64 chunks, and final file/metadata rehashes. No workflow, receiver, Lean source, fresh gate or publisher is changed.

The whole-record protocol is essential: require matching BEGIN/END, every exact contiguous chunk and its checksum, then the reconstructed original whole-file length and SHA256. A transport END alone does not authorize whole-file or mathematical acceptance. Partial intervals remain partial until every original byte has been assembled and checked. File rehashing before and after export is not claimed to be an atomic filesystem snapshot; the independent reconstructed whole-file hash closes that distinction.

The unbound request contains null metadata hashes and an empty selection, so it cannot produce a valid export. No helper was activated by this review. The original full-record, provider, fresh-output, 70-check/67-head, three-body and independent mathematical acceptance requirements remain in force.
