# Disc coverage from the original normalized coordinates

## Proposed reduction and scope

Review base: `94a881902930039e96e6d5ed204459e23ccf530f`.
Candidate: retire the separate Open action
`collar-coverage--disc-coverage`, preserving every one of its original
prerequisites, its complete original record in the archive, and the full
physical-jet **and signed labelled-class** premise inherited from the earlier
raw-convergence application. This removes one application obligation; it
does not prove the normalized inverse, physical jets, normalization, or
proper-ray construction. Those remain explicit Open prerequisites.

This argument concerns the same selected local datum `S = F.data aL`, the
same original `W`, its actual measured sources and target norms, one fixed
assignment of attaching nodes on the complete original finite face carrier,
and the same coherent correction family `C`. Every map, phase, scale,
full chord and marked disc is retained. The argument does not assert
injectivity of the raw physical scale.

## 1. Retain the supplied sequence and normalization

Start with an arbitrary native sequence FullConverging to the designated
face. The accepted `trineCarrier_stripDiscConverges` reads that sequence
in the original physical coordinates. The still-Open
`collar-coverage--disc-slice-normalization` supplies translations and
positive scales `epsilon_m -> 0` with exactly the retained physical
normalization zero, while preserving the original stationary strip and
marked disc limits. Use this normalized reading throughout.

The accepted `trineWholeSquareClose_of_suppliedReading` applies to every
supplied original reading, including this normalized one. Thus the
distance `d_m` on the **entire compactified square** between the normalized
strip `w_m` and the original preglue at the same fixed node and scale
tends to zero. This uses the insertion neck and both infinite tails;
componentwise convergence alone is not substituted for it.

## 2. Recover the actual state and its smooth value

`exists_joint_original_coordinates` and its expanded consumer
`retained_joint_coordinates_original_contract` give a common tolerance
and a constant `L > 0`, before the face, node and scale. On the tail
where the scale is at most one and `d_m` is below that tolerance they
return a state `b_m` in the original `Q_m.region` such that

```
Q_m.map b_m = w_m.map,
norm (Q_m.native.tube.fullBoundedValue
        (Q_m.sourceEquiv.symm b_m)) <= L * d_m.
```

In particular the original continuous-value norm tends to zero. No
small completed-source norm is assumed.

For the same smooth native map, the accepted
`exists_trine_smooth_inverse_fields` supplies a smooth physical field
`xi_m` on the closed strip, in the smaller `U.radius/2` ball, whose
literal tube image is that map. The original regional state's value
is in the tube's original full radius ball. Both values have the same
tube image, so `SpatialStripTube.tube_injective` identifies them at
every point of the closed strip. This injectivity is on the **full
original radius**, not only the smaller uniform-frame ball. Hence the
actual bounded value of `Q_m.sourceEquiv.symm b_m` is smooth on the
closed strip, including both boundary lines.

Only the existing two tolerances are decreased by a finite minimum.
The original state, preglue, tube and radius are not reselected.

## 3. Read back the original zero equation

Put `a_m = Q_m.sourceEquiv.symm b_m`. Positivity of the retained weight
and the accepted theorem
`SpatialStripTube.mem_core_of_fullBoundedValue_contDiffOn` put `a_m`
in that same tube's smooth represented core. The original
`core_eq` and `map_eq` identify this with the core and map of
`Q_m.native.chart`.

Use the core clause of the original
`StripSectionChart.SectionRealized`, supplied by
`Q_m.native.realized`. It identifies the actual completed section
almost everywhere with

```
exp(delta * abs(s)) * frame(stripResidual S (chart.map a_m)).
```

The map is the original native solution, so this residual is zero on
the open strip. `Lp.eq_zero_iff_ae_eq_zero` therefore gives
`Q_m.native.chart.sectionMap a_m = 0`. Its exact linear target
equivalence gives `Q_m.equation b_m = 0`.

This proof does **not** apply a zero-centred spatial-section theorem
to a preglue with nonzero residual. It uses the original realized
section and preserves its offset.

## 4. Use the same normalization and original uniqueness

The unchanged normalized-inverse contract requires that its physical
normalization pulls back, in these same tube coordinates, to the
kernel `K_(face,epsilon)`. Since the retained normalized native map has
physical normalization zero, the recovered state `b_m` lies in that
same kernel. No replacement slice is chosen.

The already reviewed measured-value absorption argument in
`proof-reduction-abd9/additional-disc-uniqueness-review.md` now applies
literally. Its accepted sources are the original measured two-state
remainder, the original centre-residual profile, and
`Polygon.Close.norm_le_of_zero_of_apriori`, with the same restricted
inverse bound `M`. It gives

```
norm(b_m) <= 2 * M * norm(Q_m.equation 0).
```

For the original fixed finite node assignment the right side tends
to zero, with the original factor
`exp(delta * (abs(node) + 1/4)) * sqrt(epsilon_m)`. Thus `b_m`
eventually enters `C`'s original closed Newton ball. The uniqueness
clause of that same correction family gives
`b_m = C(face, epsilon_m)`. Taking the actual physical map and then
the original unary quotient proves that the original sequence is
represented by the same raw corrections.

For **every** prescribed positive physical bound `eta`, intersect
this tail with `epsilon_m < eta`. This proves the original
quantitative physical-scale coverage, with all thresholds allowed
only to shrink. The proof does not claim uniformity before an
unbounded choice of attaching nodes.

## 5. Use the exact chosen ray, not a new collar

The original cofinal-collar route constructs one raw curve in the
same class/full-index-two native stratum from these literal
corrections, then applies the retained proper-ray action. Write its
old physical time as `t`, its new embedded ray as `gamma`, its
pointwise old-time selector as `theta`, and its cofinal cut times as
`times(n)`. The retained theorem requires the exact strict-tail
identity

```
gamma '' (n, infinity) = raw '' (times(n), infinity).
```

The raw physical scale is `epsilon0/(t+1)`. For any prescribed
positive physical bound `eta` and any prescribed new ray tail,
first choose an integer `n` past that tail and large enough that
`r > n` implies `epsilon0/(theta(r)+1) < eta`. This is the exact
`reader_tends_to_infinity` conclusion of the retained proper-ray
contract. Use the physical coverage just proved with bound
`min(eta, epsilon0/(times(n)+1))`. A normalized physical scale below
this bound has old time `t = epsilon0/epsilon - 1 > times(n)`.
The right-to-left inclusion in the strict-tail identity then puts
its raw point in `gamma '' (n,infinity)`, so it is on the already
chosen ray and collar at a parameter `r > n`.

Both the normalized scale and the scale attached by this collar's
chosen reader are below `eta`. This distinction matters: a raw curve
can repeat points, so `c(t)=gamma(r)` does not imply `t=theta(r)`.
The argument proves every-tail coverage of the same chosen collar;
it does not choose a different ray for each sequence.

In the forward direction, `reader_tends_to_infinity` implies the
original physical scales tend to zero. The still-required physical jets,
the separately retained full signed class input, and the accepted
same-regional-zero raw-convergence theorem give FullConverges to
the designated face. In the reverse direction, exact strict tails
and injectivity of `gamma` identify a pre-existing new collar
parameter and force it to the boundary. Neither direction assumes
continuity of `theta` or injectivity of raw scale.

## 6. Accounting and preservation

At the review base, the sole direct consumer is
`pair-square--local-height-curvature`. Another active simplification
session proposes retiring that application. If its change lands
first, this proof is installed at the resulting actual consumer,
`target`; the already inherited prerequisites and complete class
premise remain exact.

Retire one Open node; add no node; promote no status. Expand its
original nine direct prerequisites at every surviving consumer.
Preserve the complete original statement, assumptions, files and
evidence outside the active graph, and bind the actual final
before/after graph to the integration parent. The count improvement
is one fewer unfinished application, independent of all peer
retirements.

The consumer still needs ordinary theorem-application and assembly
terms. No newly compiled native theorem is claimed by this
proof-route reduction. The original analytic constructions remain
exactly where they were; no construction or norm estimate has been
added to a surviving action.
