# Frozen scene integration

The adopted scene has 665 nodes and 1,618 arrows. It retains all 665 survivor node groups, all 34 panels/seven areas, the root viewport/transform and 1,587 existing arrow groups exactly. Five retired node groups and 37 obsolete arrows are removed; only 31 new arrows are routed. No node, panel or area is moved, and no wider reroute is adopted.

The unchanged shared router first replayed the old 1,624-edge scene exactly, recovering verified full cardinal preimages rather than approximating quadratic curves. Those retained preimages and immutable directed ports seeded the lane reservations. The same unchanged route_edges/search/path_d functions then routed only 31 additions. Every reservation checks direction consistency. The final complete 1,618-edge scene passes the unchanged geometry validator with zero issues, bottom exits/top entries for every edge, no node excursions or crossings, and zero opposing straight/curve overlaps.

The [validation receipt](scene-candidate-validation.json) binds the code hashes, preservation checks and complete geometry report. Its recovered-skeleton argument does not depend on inverting Q curves or reserving only visible straight portions; either approximation could miss lanes in overlapping six-point bends.

Canonical artifacts are [frozen structure](../../frozen.json), [frozen scene](../../frozen_layout.json), [lock](../../frozen.lock.json) and [area membership](../../layout_areas.json). The scene SHA256 is `20ece15d166cd9fb75f9b3405d6a01c4a859bdd80619d87bbd1031f47e0e851a`; lock SHA256 is `ede07a2a9dbdc578284a34687581b2387cfb956f7024496999109d52f9381aa8`. Existing source/style metadata remains separate from geometry, and the ordinary builder recomputes presentation completeness/input borders.

The [current-main review](current-main-review.md) records the mathematical scope and preserved contracts. The [root integration receipt](root-integration-validation.json) records the successful ordinary build of the actual index. Builder/router/geometry/arrow code and Lean gates are unchanged. This scene integration grants no new Lean acceptance or Formalized credit.
