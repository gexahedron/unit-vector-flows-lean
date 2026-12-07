# Original action correspondence

Action: `ordinary-low-dimensional-compactification--trine-compactness-selection`.

The main result is
`JainFirst.Unconditional.NativeTrineCompactnessSelection.exists_retainedSelection`.
It constructs a `RetainedSelection` from the generic graph axes and the original
height range, below an arbitrary positive external cap. These proof sources are
candidates until strict compilation, the exhaustive audit and independent
source/evidence review have passed.

## The one initial selection

The fixed height determines three named positive caps before any local datum is
selected:

| Cap | Published theorem supplying it |
| --- | --- |
| `selectedChainCap` | `exists_trineHeight_family_uniform_selected_indexTwo_chain` |
| `concentrationCap` | `exists_trineHeight_family_uniform_indexTwo_concentration_alternative` |
| `relativeChainCap` | `exists_trineHeight_family_uniform_relativeChain_energy_index` |

`compactnessCap` is their positive minimum. Each cap has arguments only
`epsilon`, its positivity proof and its upper bound by pi. None depends on
`F`, `aL`, a strip, a profile or the exponential weight.

The selector also chooses the existing positive ambient base end-jet rate
before the packet. It calls
`selectedWeightOrder_with_originalPacket_retainedIndex`'s packet-producing
function exactly once, with the cap

```
min externalCap (min compactnessCap baseRate).
```

The result retains that one `rate`, `weight`, `family` and `parameter`. The
construction never shrinks the returned weight and never selects a second
packet or a replacement local datum. The outer ordinary height cap still
precedes the local height and its compactness cap.

## Preserved original conclusions

| Original output | Retained field or direct consumer |
| --- | --- |
| Positive local decay rate and weight | `rate_pos`, `weight_pos` |
| Ordinary height and arbitrary external bounds | `weight_height`, `weight_external` |
| All three local compactness bounds | `weight_compactness` and the three minimum inequalities |
| Entire original source-gluing packet | `packet : OriginalLocalPacket ...` |
| Same local index system | `localSystem` |
| Same relative-chain energy-index law | `relative`; independently attached to the named cap by `relative_chain` |
| Original base-model bound | `baseBound` |
| Every ordinary member's original stage weight | `stageWeights` |
| Original base chord nondegeneracy and native admissibility | `baseNondegenerate`, `baseAdmissible` |
| Exact realized base charts with surjective derivative at their centres | `baseCharts` |
| Original local acceptance, gap and off-centre regularity | `gap`, `acceptance`, `offCenter` |
| Base index of the exact shared retained product | `baseIndex`, with `retainedBaseProductChoice ... acceptance offCenter` |
| One positive ambient base rate, retained weight below it, all full-chord end jets | `baseRate`, `baseRate_pos`, `weight_baseRate`, `baseEndJets` |
| Registered base regularity, Fredholmness and relative index | `base_relative`, on the same named retained product family |

The record does not reconstruct the acceptance or off-centre witnesses from a
second packet choice: it stores exactly the witnesses returned by the one
selector. The `baseIndex` field and `base_relative` theorem name those same
witnesses and the same original full-chord product chart.

## Actual compactness consumers

`RetainedSelection.selected_chain` applies the published concentration-free
index-two chain theorem using the literal `family.data parameter`, the same
positive weight, the retained off-centre regularity and the named selected-chain
cap. It introduces no separate small-weight or regularity premise and no
strict subdisc energy bound.

`RetainedSelection.concentration_alternative` applies the full arbitrary-energy
index-two concentration alternative on those same data. The source energy
constancy, source nonstationarity, one-or-two-level breaking alternative and
stationary critical boundary-profile alternative are the published conclusions.

`RetainedSelection.relative_chain` attaches the explicit relative-chain cap to
the actual original relative energy-index law, with stationary chain components
and all original full-chord matching clauses allowed.

These are consumers of one initial packet, rather than selectors hidden inside
downstream compactness proofs. They establish the stated initial-selection
action. The separate index-two breaking action still needs its full requested
identity with the supplied profile and centre witnesses: the published
selected-chain theorem exposes count, subsequence and cost equalities, and this
contribution does not claim additional profile or shift equalities. Native
building readback, boundary compactifications, discs and collars remain separate.

## Paper correspondence and audit

The paper's section 3 uses bounded-energy compactness, regularity and index
restrictions for its original fixed-index ordinary Floer spaces. This result
establishes that the formal proof's analytic requirements can all be imposed
during the same initial choice of original data, including the shared base
product. It adds no hypothesis to the paper's generic choice and requires no
manuscript correction within this scope.

`Audit.lean` directly imports all three implementation modules publicly and
with `import all`. It requires all 17 explicit public heads (12 theorems, four
definitions and the retained-selection structure) from their actual source
modules with their expected export status and declaration kind. It enumerates
every declaration originating in those modules, including private helpers,
local instances, structure projections, recursors and generated names, and
rejects every recursive axiom except `propext`, `Classical.choice`, `Quot.sound`.
