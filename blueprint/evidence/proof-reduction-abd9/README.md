# Current fifteen-obligation integration

See [reconciled-summary.md](reconciled-summary.md): **15 additional Open retirements, 127 → 112**, preserving every current peer contribution. The earlier fifteen-cut report is a valid historical snapshot; five of its cuts landed independently before this integration. Five further deductions are included here.

## Earlier reviewed snapshots

# Fifteen further Open obligations removed in two reviewed passes

The [final integration report](final-summary.md) is authoritative for the
published result: **144 to 129 Open**, with **616 Formalized and 10 Conditional
unchanged**, against main `12c328d9fde7d002071c04dbacc8672493899ad8`.
It combines the nine first-pass reductions below with six independently
reviewed second-pass consequences, preserves the later peer contributions,
and introduces no new action or strengthened surviving hypothesis.
See `final-spec.json`, `final-patches.json`, the final migration report and
the final independent audits for the integrated result.

The remainder of this file records the historical first pass. Its older
146-to-137 count describes that pass only, before the additional six
reductions and the concurrent moving-track-label formalization and peer disc-parameter-limit retirement.

## Historical first-pass accounting and scope

The initial audit at `b8a70fa9593ce6608692b0c32701b776537c02a9`
validated fourteen reductions. Before publication, concurrent PR #227
independently merged five of the same removals, together with three others.
PR #199 also changed one separate action from Open to Conditional. This
contribution was rebuilt from current main
`5c3528b622ac7e5f90ead99da35d07193e9c66cb`; it preserves all that work
and credits only the nine additional removals.

| Active graph | Current main | This contribution | Change |
| --- | ---: | ---: | ---: |
| Open | 146 | 137 | -9 |
| Formalized | 615 | 615 | 0 |
| Conditional | 10 | 10 | 0 |
| All actions | 771 | 762 | -9 |
| Dependency arrows | 2122 | 2003 | -119 |

There are no new actions, status promotions or strengthened hypotheses.
Every surviving statement, assumption, selected-witness binding and status
is unchanged from current main, including every conditional hypothesis and
producer pointer. Each surviving action's prerequisite closure is exactly
its current-main closure with the nine newly retired IDs removed.

The five already merged reductions are `continuation-analysis--parameter-index`,
`pair-square`, `pair-square--local-height-zero`, `vertex-model` and
`joint--base-zero`. They receive no incremental credit here. The other three
PR #227 retirements also remain absent. The PR #199 Conditional
`continuation-maps--breaking-value-uniqueness`, its exact node/audit records,
all sources, and complete original evidence remain unchanged.

The nine original records and removed geometry are preserved in
`blueprint/atomic/history/v2-obligation-reduction-abd9-before.json`.
The original fourteen-candidate review snapshot is preserved separately in
`reviewed-baseline-spec.json`, `reviewed-baseline-patches.json`,
`reviewed-baseline-migration.json` and `reviewed-baseline-history.json`.
The older 141-Open independent reports describe that historical snapshot;
new live-main audits and `validation.json` govern the published result.
All Lean sources remain unchanged from current main. These are reductions
of the proof route using accepted general theorems directly at their
consumers, not newly compiled native construction theorems.

## The reviewed implications and their proofs

The five rows already merged in PR #227 are identified above; the other nine
are removed by this contribution.

| Reviewed action | Why a separate obligation is unnecessary |
| --- | --- |
| `collar-coverage--disc-recovery-smoothing` | The measured value bound and original physical tube bound turn the retained small correction into uniform closeness of the actual compactified maps. |
| `collar-coverage--disc-native-continuity` | The accepted positive-scale frame theorem reads continuity of the same transported correction into continuity of its literal map. |
| `collar-coverage--disc-class-addition` | The already checked ordinary/trine class-neighbourhood theorems apply to that same smoothing, with a fixed positive tolerance below a positive scale threshold. |
| `collar-coverage--disc-collar` | The continuous, injective, locally open scale map is an open embedding, hence a homeomorphism onto its literal open image. Only the punctured collar is assembled here. |
| `face-pregluing--disc-corrections` | The existing strip constructor packages the same map, full ends, original boundary labels, smoothness, equation and energy; those actual inputs remain required. |
| `pair-square` | Substitute the proved same-family potential cancellation into the still-Open curved identity for the same complete native matrix. |
| `pair-square--local-height-zero` | The exact inverse-circulation potential sum cancels in the still-Open local-height curved identity. |
| `vertex-model` | Specialize the existing conditional native four-chord theorem. The actual field involution has the prescribed inverse-unit covariance by `Units.ext`, the three cases and `map_inv`. |
| `joint--base-zero` | Apply the accepted native product count theorem to the original base Hamiltonian/structure; the canonical and native base counts are already checked to be the same record. |
| `continuation-homotopies--parameter-boundary-parity` | The existing generic characteristic-two weighted-boundary theorem applies directly once the unchanged topology, class and weight-extension inputs have been supplied. |
| `continuation-homotopies--negative-bubble-remainder` | Negative index of the actual remainder contradicts surjectivity of that same operator, by the already checked nonnegative-index theorem. |
| `continuation-analysis--parameter-index` | The checked relative-section derivative theorem gives state index plus one; actual section, Fredholm and Maslov-index attachments remain separate Open inputs. |
| `continuation-homotopies--composition-total-energy` | General compactness and energy conservation already required elsewhere give the energy limit of the original glued composition, using canonical-window limit uniqueness. |
| `continuation-homotopies--parameter-compactification` | The retained metrizable convergence topology and classified extraction give sequential compactness; the added broken carrier is finite, so the existing metric compactness theorem applies. |

For source types, hypotheses, source hashes and historical compiler evidence,
see the [ordinary disc review](ordinary-class-vertex-review.md),
[strip assembly and square-zero review](native-assembly-and-square-zero-review.md),
[vertex and base specialization review](vertex-and-base-specialization-review.md),
[continuation review](continuation-reduction-review.md), and
[compactness assembly review](continuation-compactification-review.md).
The [independent review](independent-class-collar-review.md) checks all
fourteen against their original full contracts.

### The energy saving does not assume the desired conclusion

Fix the original composition pair and take any sequence of its neck lengths
tending to infinity. Every subsequence has a further subsequence to which the
general index-zero compactness and energy-conservation results apply. The
infinite-neck classification leaves precisely the two comparison components.
The gluing map's already required local convergence in the canonical windows
identifies those components with the prescribed pair, without any energy
hypothesis in the limit-uniqueness argument. The general conservation result
therefore gives the desired sum of energies along that further subsequence.
The subsequence criterion gives the full limit.

The general energy-conservation prerequisite has no composition-correction,
composition-energy or composition-collar action in its dependency closure.
The reduction removes a second, gluing-specific neck-energy proof; the
general no-loss-of-energy theorem remains Open. The analogous end-breaking
energy action remains Open because its required centre comparison was not
discharged by this argument.

### Original conditional hypotheses remain explicit

`vertex-zero` remains Conditional with the exact original hypothesis:

> Square zero for the very same selected height datum, complete native matrix and coefficients.

Concurrent PR #227 already retargeted the metadata pointer to
`pair-square--local-height-curvature`; this contribution preserves that
entire current-main conditional record exactly.
The existing full-potential cancellation rewrites that curved identity to
the very same square-zero hypothesis. No `hSquare` is removed from Lean,
no alternate matrix is used, and the geometric curved identity stays Open.

The disc open-embedding argument does not provide the zero endpoint,
full-building convergence, converse gluing, coverage, or the stronger
`NativeEndGluingAcceptance` interface. All those original prerequisites
remain. The homotopy compactness argument likewise does not manufacture
Hausdorffness, uniqueness of the represented H-limit, boundary density or
an atlas: the unchanged metrizable-topology and downstream collar actions
still carry their original requirements.

## External reuse and manuscript conventions

The [external audit](external-reuse.md) records pinned snapshots of
DeepMind formal-papers, TauCeti, FormalCommons symplectic-geometry and the
Damian formalization. Their new results were compared against the actual
strip domain, moving boundary, retained map, weighted source, coefficient
and toolchain requirements. No unimported theorem earns reduction credit:
the remaining adapters would replace the geometric work rather than remove
it. Existing compatible general results already accepted in this repository
suffice for all fourteen audited implications, nine of which remain to be
retired by this contribution. Dependency pins are unchanged.

The manuscript explains the uniform-map estimate and its fixed class
tolerance, distinguishes a punctured collar from its endpoint extension,
uses metric compactness directly, and derives composition energy from the
general conservation theorem. Its abstract now names regularity and
compactness alongside energy bounds when asserting finiteness of counts.

The paper uses negative-to-positive arrows; the native record calls the
positive end its input. Existing `VertexCounts.reverseEnds`,
`count_reverseEnds` and `VertexParametricCount` explicitly implement the
transpose correspondence. The paper's Hamiltonian sign also has an existing
explicit adapter in `BalancedNativeData`. The revised prose makes both
standard conventions clear without changing geometric arrows, caps or
matrix order in Lean. These were convention differences with checked
correspondences, not new geometric gaps.

## Reproducibility and presentation

`prepare_spec.py` produces the exact bounded specification and reviewed
dependency substitutions. `migrate_blueprint.py` validates baseline bytes,
the unchanged surviving contracts, conditional-hypothesis text, selected
witnesses, root reachability, no cycles/orphans, source fingerprints and
the archived originals before writing. Run the unchanged `blueprint/build.py`
afterward; neither the builder nor the validator/template is modified.

All panels, area frames and the viewport retain their original geometry.
One node, `collar-coverage--disc-physical-jets`, moves down by 97.64 units
to the next existing row. Its newly direct finite-energy prerequisite was
previously on the same row, through two now-retired intermediate actions.
The offset keeps that genuine prerequisite above its result. Every other
surviving node stays at its exact previous position; only incident edges
are rerouted. The migration report records the offset and original geometry.

This campaign performs no new Lean compilation or axiom acceptance. It
checks unchanged accepted source bytes, mathematical applicability, the
active proof graph and its publication, and the rebuilt manuscript.
Independent live-main specification and final metadata reports are stored
alongside the historical baseline reports. The full Jain theorem remains Open.
