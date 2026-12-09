# Hosted build control review

The root reviewer inspected the exact scoped workflow and exporter, separately
from their author. The workflow triggers on this contribution branch only, with
read-only repository/Actions permissions and no cancellation of another run.
It retains the existing shared ABI cache, official pinned Lean/mathlib setup,
and the unchanged common incremental and fresh checker. The contribution
manifest selects precisely nine implementation/consumer roots plus Audit.
Each fresh root uses warnings as errors, one compiler thread and the standard
compiler/import/output receipts; no proof or audit gate is weakened.

The exporter checks the complete scope before compilation and checks frozen
source, plan/base/run identity, compiler identity, stable inputs, all ten fresh
receipts and all sixty companion outputs for a passing packet. It packages
owned evidence before saving the large resumable cache/checkpoint. Failure
packets retain their failed status and cannot serve as acceptance.

A runtime CHECKED_BASE_SHA argument-count defect found by root review was fixed
before publication. The author then exercised complete synthetic packaging and
rejections for wrong branch, missing base, wrong source, missing output companion,
wrong compiler and unstable inputs. These are infrastructure fixture tests, not
Lean or mathematical proof evidence. Root independently checked the actual
contribution plan against the exact-scope guard and confirmed all six reused
mathematical files remain byte-identical to their recorded baseline.

An independently authored receiver must still check the real hosted packet and
official run metadata, reconstruct the exhaustive audit inventory, and bind the
actual elaborated public types to the original action before acceptance.

`tools/lean/continuation_class_constancy_577a_evidence.py`: `5452dde03be7fa041d424b439937a78c299177e4323b552002db00c10babd857`

`.github/workflows/continuation-class-constancy-577a.yml`: `15d17d11b3b07b267b6db2e04ae6d02dfbd3e3745d9ea48f5c4755923fe7f0f0`

`JainFirst/Unconditional/ContinuationClassLocalConstancy/Audit.lean`: `9e80eed21c8e9142db00b5a5e9aec4fa66dbc9918c2f1cac5e58b03052530e14`
