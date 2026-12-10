# Independent check of the source-only transport executed-test receipt

Recorded 2026-12-10 07:50 UTC. This addendum accompanies receiver source review d0d5f49c172ffc180ed54a3aa2e215eaab22bd86 and transport source/V8 review e6223ca0eb0c16623004014ce178b355bf3e1e24.

## Receipt and immutable bindings

Author-executed test receipt 2e78f6a4308b27a3cffe94023d69d7f722963613 was independently fetched and hashed: 13,637 ASCII/UTF-8 bytes, SHA256 5374bce63c8fb96c9523b53f3dd8ba447c72a98eb63642625f11e57bee0158d4. Its receiver, fixture, helper, parser, root-verifier and inert-template byte counts and SHA256 values all equal the exact separately reviewed candidates. No code changed after those reviewed candidates.

All four standalone combined stdout/stderr blobs were independently fetched. Each is byte-identical to its complete output_text embedded in the receipt and matches the stated size and SHA256:

| Test command class | Complete output Git blob | Bytes | SHA256 |
| --- | --- | ---: | --- |
| Python receiver suite | 9a8ac1670394de127d28377b801ff2342779f54d | 1364 | ff37e081896dfd33bcd0d9a506a67fd5287180ff41f27e46e572e93c810736eb |
| Python helper selftest | 149954b12632b643dbda7021d54a6fa0adadfc81 | 252 | 6f426f413d98b02605778db806de7f71c695a4b4c71cef7db54121968fecc8f5 |
| JavaScript parser selftest | ac4a3ef3e61b1283c4ea5dc97062d0fe17bb5193 | 570 | 46b521a80ab556e0345e3400664316fb8590d7c1119e463797ae107140b25bc1 |
| Complete synthetic roundtrip | 8874bcf0be1f8697b225738e20765f484deb46db | 4593 | 804460e1c593132e3c6f4cea46a021aabac20dd1297b4f6dfad1d2443d35bb25 |

The three test scripts 4ffbab87dc36c84daf00269a1b395585e4cd334f, deab238fef1ac2cc1dd14385bf1140476528319f and 3f8c44ecd3bb501a2716357c13e6719186f0cb0c were also independently fetched and matched their receipt byte counts/SHA256 values. Their relevant test paths were inspected: they invoke the production receiver/helper/parser/root verifier and the pinned pako source; they do not replace the production archive checks with a mock acceptance result.

## What the recorded execution establishes

The receipt records Python 3.12.16 and Node v24.22.3 and exit code zero for all four commands. The receiver suite contains nine test methods. Its complete-preservation and malformed-input loops both exercise the two presets, with 22 malformed archive/scope cases per preset. Cases include a same-count substituted module, missing root, wrong/unknown/missing preset, legacy native110/old65 scopes, malformed inventory/digests, links and truncated containers. Rejection also checks that no final or staging output remains. The retained progress-mode case remains incomplete and cannot pass final reception.

The roundtrip script actually calls helper prepare and emit, parses their framed output, and invokes the root verifier. It compares every selected log and binary facet to the original synthetic fixture, along with all original run metadata and checkpoint bytes. The recorded Equation result contains 57 records, 57 logs, 342 facets and 410 regular tar members; the Coherent result contains 12 records, 12 logs, 72 facets and 95 regular tar members. The parser output's archive bytes equal the helper's original archive bytes.

The root-verifier tests reject 15 mutations per preset, including unknown/cross/missing scope at several bindings, a same-count unreviewed module, missing selected log, changed/missing/duplicate final facet, trailing gzip material and duplicate JSON keys. Mutated archive envelopes are rehashed in the test inputs, so a changed final facet reaches the deeper original body-SHA check rather than failing only an unchanged outer digest. The recorded tests also preserve UInt64-sized and negative integer tokens exactly with their original text and token paths. The independently executed V8 parser checks are recorded separately in e6223ca0eb0c16623004014ce178b355bf3e1e24.

## Limits

This reviewer verified the author-supplied complete test outputs, their immutable bindings and relevant test-source behavior; the Python/Node suite was not independently rerun here. The fixtures deliberately use synthetic runtime/compiler receipts, even where source-byte hashes are real reviewed pins. The synthetic selected archives are 103,860 and 17,135 bytes; those sizes do not establish that actual Equation evidence with all 342 facets fits the unchanged 16 MiB archive limit. No actual producer packet or consumer output was received, and no Lean execution, workflow launch, branch/ref mutation, mathematical audit acceptance or proof acceptance is claimed.
