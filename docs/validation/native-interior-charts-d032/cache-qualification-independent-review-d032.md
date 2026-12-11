# Independent dependency-qualification and ChartIndex preparation review

## Accepted scope: complete physical-byte qualification

Independent source and results review accepts the bounded qualifier as
dependency acceleration evidence. It does not establish a fresh owned-root
pass or acceptance of the native interior-stratum action.

The reviewed verifier is
`tools/lean/native_interior_imported_bytes_check_d032.py`, SHA256
`8e74e0d8a069795d46eb257bc1ac31cf4fc8bcdcdd7c76920249c2301fb255c6`.
The complete result is pinned by SHA256
`ffb9d2cffa57beab09e2f14b5c4756ceccba66ad0bdbd8cd1578784ddfa3c2fa`;
its transported cohort index is
`f918a7a803b8284bc7593096302bdf8933f0f5fb66805caae917e5a1eb7214a9`.

The code authenticates the index, original inventory and transport record,
compiler, and external recovery. It reads one bounded original module record
at a time, verifies the original successful stable receipt and log, matches
its before/after inputs, checks the current source, and compares all six
physical output companions with the original tuple. Every recorded project,
package, builtin, source, and configuration input is mapped to an actual file
and checked against its original hash. The final pass checks file identity,
size, modification/change timestamps, and the complete index hash again.
SQLite holds the large maps with a 2 MiB page cache; there is no complete
cohort or imported-file dictionary in memory.

The independent review checked the completed SQLite tables without loading the
large result: 3,345 verified module records, 20,070 output companions, 31,144
unique actual input files, and zero failures. These agree with the summary's
135,103 input bindings and zero files changed. The historical flags remain
3,341 false and four true; the verifier does not turn them into new strict
root checks. All six physical companions of the old
`JainFirst.Analysis.RegularZeroCoordinates` were independently rehashed and
match the original tuple, including olean SHA256
`717316ae57c2a1091cb7ba51015da32fc395ed37f9c3e3ef7060689c0f6e663c`.

No complete qualification replay or Lean process was launched for this review.
The completed original run's measured peak memory is 23,220 KiB.

## Superseded ChartIndex preparation: physical paths and Lean resolution differ

The first bounded one-root wrapper had SHA256
`6a2ea11fbc4294bbc97581259c17c526c663a88902d4b4206f28845230631243`.
Its preparation was retained at run `1796838287956186852`, with qualification
SHA256 `501eccabe399cd213dbdc3f6dd4b4b640c0268a917c59e33bd1fd4782139975b`
and SQLite seal
`d7da0b1209e2c92df1ac3baace60761881b31ac791873cb415619107ccaf41ff`.
It selected the intended 413 old modules and two compatible owned successes,
retained the old RegularZeroCoordinates tuple, and bound 2,490 companions and
15,800 inputs. Preparation did not invoke Lean.

Independent review found a concrete execution-path defect before launch. The
proposed LEAN_PATH placed partial recovered Mathlib and TauCeti directories
ahead of complete package views. The Mathlib recovery directory contains only
one olean, and the TauCeti recovery directory is also partial. The pinned
toolchain's `Lean/Util/Path.lean` functions `findRootWithExt`, `findWithExt`, and
`findOLean` choose the first search-path entry containing the top-level
namespace directory. They do not fall through to a later root when a specific
module is absent. The common strict checker's namespace helper documents the
same behavior. Those partial roots would therefore hide required modules in
the complete package views.

This does not invalidate the completed physical-byte qualification: its
recorded files and hashes were correct. It means the proposed compiler search
path would not select the same complete collection of files. The preparation
is superseded before execution; it supplies no ChartIndex pass or failure.

The required correction is a complete private package view per affected
namespace, preserving qualified existing links and replacing only the exact
recovered companions. Ancestors of overridden files must be real private
directories so that no write traverses a borrowed directory symlink. Recorded
input mapping must use those same complete views. The corrected wrapper,
concrete prepared namespace, seals, and unchanged common strict-check/gate
invocation require independent review before the authorized ChartIndex run.

## Corrected ChartIndex preparation: approved for the single-root run

The corrected wrapper has SHA256
`c8119bcd6771070dd494c1c5548b71e6847f89aec00e376221534a1f07613251`.
Its separately prepared run is `1796838442383016888`, with qualification
SHA256 `e605d34067ba30c98d48c190e64401396435fc3282999b748af80d922ee46965`
and SQLite seal
`eba8b355ba75173964560b894fd2c65b0701d79c4d0904d812914320950f87ae`.
Independent review approves this exact archived driver and sealed preparation
for the already authorized one-root ChartIndex check. The earlier preparation
remains preserved with an explicit superseded-before-Lean record.

The fix constructs one complete private view for each affected package.
Every ancestor of a recovered replacement is created as a new real directory;
untouched branches are linked to the qualified existing view. There is no
unlink or overwrite through a borrowed directory. Recorded package inputs now
resolve through these same complete views, which are the only Mathlib and
TauCeti roots in LEAN_PATH.

The independent bounded inspection verified all 2,490 selected project
companion resolutions, all 60 recovered companion replacements and their real
private ancestors, and all 3,159 recorded external-view paths against the
actual first-top-level-root rule. The complete old RegularZeroCoordinates
tuple remains selected. The selected modules are exactly the 413 old
dependencies and the compatible successful LocalDimension/OpenChart pair;
ChartIndex has no inherited output or existing output basename.

The archived driver and plan are sealed. The check phase rehashes the selected
files and links before and after compilation and calls the unchanged common
`ci._strict_check_seeded` function. Its exact common-checker and admission-gate
hashes are retained, with one job, one Lean thread, memory parameter 2000, and
`warningAsError=true` for the fresh root. The preparation retains all 15,800
original input bindings and now binds 7,505 physical files; measured
preparation peak memory is 19,680 KiB. No full cohort replay or Lean invocation
was performed by the reviewer.

`chart-index-prelaunch-independent-review-d032.json` records this concrete
prelaunch decision. It is permission to execute the already authorized check,
not evidence that ChartIndex compiled. The actual result and all remaining
owned-root/audit/original-contract gates must be evaluated separately.
