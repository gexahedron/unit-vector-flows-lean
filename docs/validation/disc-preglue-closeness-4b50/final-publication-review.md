# Independent final publication review

Reviewed on 2026-12-09 by `/root/ownership_audit` after the guarded publisher
reported success. The actual metadata and rendered files were compared against
main `f8779befa0c7cc301fd3b7066b2db58af613dbd9`; proof sources were compared
against tested integration `06100d8911f3b65b1de1cb51e262a25080c892d8`.

**Result: the target-only publication is accepted for integration.** This review
does not edit the separately bound mathematical review or acceptance record.

## Bound evidence

| Record | SHA-256 |
| --- | --- |
| Guarded publication report | `48f904081fca515509d288ecd592f857f3950b0ff2a92ab7a227748455978995` |
| Independent contract acceptance | `8e981f5717699371b8e70bbca326eae3a4d04a2585fc89f1b740ec5134c6a453` |
| Complete hosted verification | `c92ea8c2f7b8e0c93c1f081fe90ed6f247104ccacb99c33081aff0c77ef8fd82` |

The accepted verification and source-review files still match the exact hashes
in the independent acceptance record. The added source-audit contribution
record retains those bindings, the tested integration, all 51 accepted public
type hashes, six original definition hash pairs and all 37 owned source hashes.

## Mathematical records and rendering

Only `collar-coverage--disc-slice-preglue-closeness` changes from `open` to
`proved`. Its only changed node fields are `status`, `files` and `evidence`.
Its statement, assumptions, three original prerequisites and all other
contract fields are unchanged. Each prerequisite remains proved and identical
to its previous record.

| Inventory | Before | After |
| --- | ---: | ---: |
| Active nodes | 791 | 791 |
| Dependency arrows | 2,340 | 2,340 |
| Proved | 607 | 608 |
| Open | 174 | 173 |
| Conditional | 10 | 10 |
| Open with all inputs proved | 9 | 8 |

An independent JSON-decoder span comparison confirmed that all 790 peer node
records and surrounding metadata remain byte-identical in both milestones and
the atomic catalogue. Existing peer source-audit entries and source
fingerprints are also byte-identical. Added fingerprints belong to the accepted
owned sources; only the target review, aggregate status counts and this
contribution record change in the source audit.

The publisher changes exactly five existing output files: milestones, atomic
catalogue, complete source audit, the actual `index.html`, and the standalone
dependency SVG. Relative to the main baseline, the branch also contains its
earlier coordination claim; that entry is unchanged from the tested integration
at this review snapshot and was not a publisher modification.

Independent XML comparison confirmed identical node and arrow inventories,
every arrow, all peer node styles, and all geometry. The target alone changes
from the ready-open border and tooltip to the normal Formalized style. The HTML
contains the same standalone SVG and unchanged peer payloads. Its header differs
only in the three computed legend counts; no operational or revision prose was
added. All 18 preserved policy, builder, template, frozen-layout, area, archive
and historical-control files match the main baseline exactly.

## Source compatibility

All 37 accepted owned source files match their accepted hashes. Every tracked
`JainFirst` source is unchanged from the tested integration. Independently
rehashing the publisher's entire 2,531-module project source closure and its
recorded controls found no changes. The closure fingerprint remains
`5e3873369b0bdbfab09af14fcc93f2c9bc871145a51181a9f4d044f2e51eeb5e`.

The final five output hashes match the successful publication report. No Lean
process was run during this publication review. The separate complete hosted
evidence and independent mathematical acceptance remain the basis for the
status promotion; omitted borrowed dependency binaries were not rehashed
locally.
