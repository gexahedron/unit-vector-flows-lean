# Independent diagnosis of the 10000-MiB trial

The single resource trial failed at the same required-type output boundary. It provides no complete Audit acceptance and no basis for a blueprint promotion.

## Original provider and artifact binding

I independently fetched the original workflow-run and artifact-list records. Run `48497279622`, attempt 1, is the failed pull-request run for proof head `0d695c0240c818eeca2472b18e278925a3099425`. Its sole original artifact `16380309816` has the provider size and digest reproduced by the local original ZIP:

- ZIP: 26,862,485 bytes; SHA256 `010759d82d492b3ab1994a4f4b63ce9dfa74a070b8c2e0a9afc396522c49cbce`.
- Embedded evidence.tar.gz: 26,862,104 bytes; SHA256 `f4b1a85808c8abe031e1378f26607a6180d9f587ce3b75f898fd0095b43aad74`.
- Exact raw Audit member: `evidence/common-strict-run/logs/JainFirst.Unconditional.RelativeContinuationUniversal.Audit.log`, 168,908,071 bytes; SHA256 `4d9254da9c99c2cf7c20f90e3c42072b2dfb625998c4d28f26c5af50017a9723`.

I streamed the original archive without extracting either large log. I checked unique member paths, hashed all 284 regular files, compared all 39 archived source/config/controller files against exact proof-head Git objects, and verified 33 module logs, 192 fresh output files and 312 physically present fresh import-file bindings. All 33 invocation records use the exact pinned compiler, stable inputs and `-M10000`. The context binds the reviewed controller `2394163aa8ad042b5f7dfa795b08e806c0e6f83694dc21e9e5a890e1e52c8f26` and distinguishes proof head 0d695 from producer merge `33e145a71d48c43f3d85986ddc0adde534eb315d`.

The small artifact does not contain the compiler or borrowed external/project binary bytes. Their receipt bindings are not misrepresented as an independent physical rehash here.

## Exact failure

The physical-line scan finds 128 PHASE records, 108 AXIOMS records and three completed ORIGIN records. There is no global SUMMARY. The final PHASE begins at byte 168,907,638:

`JainFirst.Pairwise.NativeRelativeContinuationUniversal.moving_section_surjective_of_fredholm`, owned by Section, phase `kernel_type`.

It is immediately followed by `lean::memory_exception`, reporting excessive memory consumption at the interpreter. The original Audit receipt has exit code -6, elapsed time 116.62161660194397 seconds, stable inputs, exact Audit source `9746a546954c4337877f5d029c5c2ad803b147cde1fecf239d8d55f186663a31`, and an empty output map.

The entire raw Audit log is byte-identical to the independently read earlier 4e log, by matching length and SHA256. The new record nevertheless verifies a real `-M10000` invocation; this is not a mislabeled 6000-MiB retry. The complete strict records show 32 passes, including all six implementation modules, and the one Audit failure.

The boundary localizes the failure after the Section head's recursive-axiom check and before completion of its raw required-type record. It does not isolate the failing allocation among raw repr construction, formatting, JSON conversion or emission. It does not reveal original worker peak RSS, available memory, or cgroup headroom.

## Consequence

The reviewed one-line resource trial is exhausted. I do not recommend a repeated identical run or another unsupported budget increase. The next concrete source-reviewed experiment is the separately approved isolated metadata-free DAG codec diagnostic. Even a successful helper diagnostic would leave fresh compilation and complete actual-origin/type/axiom acceptance of the full project Audit outstanding.

The independent streamed readback is `independent-referee-original-diagnostic.json`, SHA256 `5d3e1e935c70b6e9eaa3ff5f30330f08b71b5cf953c5a1f1ee5f0492c8202bd9`. The original ZIP remains the evidence authority. No mathematical statement, proof assumption, retained witness, or live blueprint record was changed by this review.

