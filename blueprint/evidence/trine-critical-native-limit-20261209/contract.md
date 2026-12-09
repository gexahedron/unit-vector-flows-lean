# Exact analytical existence contract

Fix `0 < ε < π`, the original family `F : TrineKleinHilbertHeightFamily ε`, and its datum parameter `aL`. Let `D = Trine.geometry F aL`, with the original trine/equator labels, original marked unary perturbation data and round structures on both physical boundary lines. Supply an original sequence `U` of nonstationary native unary configurations from original chords `input` to `output` and a fixed `P : TrineHeightCriticalBoundaryProfile (fun n => (Trine.toStrip F aL input output (U n)).val)`.

Supply the literal witness

```
w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion upper P.point (2*π)
d : HolomorphicDisc triangleModel (if upper then globalEquators else globalTrine)
      ((F.data aL).complexStructure.freezeSmooth (if upper then 1 else 0))
hd : w.component = Sum.inr d
```

No profile extraction, convergence conclusion, limit producer, equation-convergence premise, replacement datum or replacement physical disc is an input. `exists_criticalNativeLimit` produces a stationary-bubble face `f` and a normalized face representative with map literally `d.val.toFun`; area and included original integral class are also read back from this same `d`. The diagonal endpoint identity is deduced from `P.source_ends`, not assumed anew.

The source is exactly `V n = U (P.subsequence (w.sub n))`. The canonical root domain is the original shared `canonicalDomain`, and the root node is `unaryFullStripChart canonicalDomain (P.point.re, P.point.im)`. The fixed gauge family is `discBuildingGauges` with:

- root shifts `c n = P.shift (w.sub n)`;
- disc centres `σ n = P.shift (w.sub n) + (w.center n).re`;
- physical side `t₀ = if upper then 1 else 0`;
- disc scales `π * w.scale n`.

The output is direct existential face/representative witnesses together with the proposition `CriticalNativeLimit`, preserving explicit literal map/area/class/mark readbacks. For this literal representative and gauge family it supplies all eleven original `ConvergesAlong` clauses: spherical all-chart map convergence; domain containment; all within-chart smooth jets; forward and reverse node collapse; smooth-locus landing; breaking collapse; complete external-end assignment; labelled-side landing; actual one-form/complex-structure equation convergence with all within derivatives; total energy convergence; and eventual original integral source-class equality. The external witness is explicitly `i => (0,i.val)`, including output zero exactly at root zero/end zero, together with injectivity, the original entire chord paths, coverage, and the original puncture-limit clause.

`CriticalNativeLimit.full_converges` consumes that already proved predicate and then gives the original native `FullConverges` relation to the single shared `trineDiscFaceBuilding` assignment for that same face. The public `originalStationaryBubbles` alias bridge returns literally the same face; it selects no data and keeps the original shared assignment type. The quotient representative equality is the existing `faceData_mk` theorem; no arbitrary gauge transport is assumed. The expanded consumer `same_profile_classified_native_limit` invokes `P.exists_classifiedPhysicalFirstDisc` directly, retaining this very `P` and the literal chosen `w,d` together with nonconstancy, area `2π`, Maslov `2`, and its exact original minimal-disc class.

The principal analytic upgrade is necessary: the profile initially supplies only locally uniform map convergence and compact-mass control. `Principal.critical_windowEnergySmall` uses the stationary principal strip's zero density and the original compact-mass clause to prove every positive small-window threshold off `P.point`. The existing actual local-S `equationPassageAt` then derives the principal boundary/equation/all-jet limit; the given `w.sub` only restricts this already identified sequence. Thus smooth and spherical jets are proved, not inferred from C0 convergence.

This action proves existence of one canonical anchored limit for the selected critical branch. It does not characterize an arbitrary given native limit. The current `DiscLimits.Rerooting` counterexample prevents using this producer alone to close arbitrary-limit exhaustion or the old parent compactification. The output-root repair and arbitrary spherical/infinity transport remain separate obligations.
