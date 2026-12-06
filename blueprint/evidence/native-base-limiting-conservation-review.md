# Independent review: native base limiting conservation

## Review status and source identity

This is an independent mathematical and contract review of the ten implementation
modules listed below. The reviewed source snapshot was read on 2026-12-05, with
repository HEAD `2bf713ae97f6f4c0df713f35d669bbfa902c80ca`. The ten-source
fingerprint, rather than HEAD alone, identifies the reviewed implementations.

**Source-review conclusion:** no mathematical or same-witness contract blocker
was found in this snapshot. The code constructs the missing base-stage energy and
integral-class conservation and combines it with the existing proper-stage
consumer, at one initially selected datum and weight. It also constructs the
original ordered profiles to which that consumer applies.

**Verification condition:** six of this contribution's ten implementations have
production strict passes at this review checkpoint. The reviewer inspected the
six module receipts:

| Implementation | Strict result | Elapsed seconds |
| --- | --- | --- |
| `NativeBaseStageLimitingIndexLocal.lean` | Pass | 6.475 |
| `NativeBaseStageLimitingIndex.lean` | Pass | 8.267 |
| `NativeBaseStageLimitingFredholm.lean` | Pass | 49.611 |
| `NativeBaseStageLimitingSection.lean` | Pass | 18.629 |
| `NativeBaseStageLimitingSelection.lean` | Pass | 36.677 |
| `NativeBaseStageLimitingProfiles.lean` | Pass | 31.836 |

Each source hash matches the corresponding row below. Each receipt records Lean
4.36.0 with `warningAsError=true`, exit code zero, identical stable
source/import/configuration inputs before and after the check, six output
artifacts, and an empty log. The other four implementation modules and the
exhaustive actual-origin, export, declaration-kind and recursive-axiom audit
remain pending. This report does not replace the strict receipts. Any source
change requires a renewed fingerprint and review of the change; the promotion
recommendation below is conditional on successful strict checks of all the exact
accepted sources.

Relative to the preceding review at `7f2a88d`, only Index and Section have changed;
the other eight implementation hashes are unchanged. Index omits five unused
section `[DecidableEq V]` assumptions and uses `simpa [hIndex]` to simplify the
singleton relative-chain formula in `base_fixedIndex_energy_eq`. Section omits
two unused `[DecidableEq V]` assumptions. These changes add no premise and
preserve the actual source, index, section and selected witnesses. The earlier
Fredholm changes open the existing `Matrix.Norms.Operator` scope, install
completeness of each actual `StripW1p` factor from its definition as a closed
submodule, and omit an unused `[DecidableEq E]` assumption. The original product
derivative, energy/class contracts and scope conclusions below are unchanged.

This HEAD also preserves the upstream `e7343bf`/`74d386b` base completed-section
surjectivity, all-stage correction and six recovery applications. Their relevant
interfaces are reviewed below for compatibility with the same original selection.
They are accepted upstream results, separate from the pending checks of this
contribution; this report does not re-audit their implementation or reset their
statuses.

Only this review file is written by the independent reviewer. No Lean source,
paper, action status, dependency or layout is modified here.

## Exact original gap and consumer

The existing actions `energy-equality` and `class-stabilization` include the base
stage of the same ordinary-stage family. Their statements respectively require
total original-energy conservation and eventual integral-class conservation in
the required index-one/index-two ordinary limits. They do not ask for
arbitrary-energy compactness or a recursively assembled bubble tree.

`NativeSelectedStageLowDimConservation.ordinaryStage_lowDim_selected_conservation`
already treats the proper stages with the explicit hypothesis `stage ≠ ∅`. It
consumes the original `ActualStageSelectedProfile` family and its full
`OrderedLevelsAlong` witness. The new base theorem uses this same selection
interface; the all-stage wrapper preserves the proper-stage operator and proof.

For fixed original `P`, `StageWeight G φ P δ`, a constructed
`LocalIndexSystem (F.data aL) δ`, and the existing retained proper-stage regularity,
`NativeAllStageLowDimConservation.allStage_lowDim_selected_conservation` applies
to every stage, full chord pair and fixed-index sequence, with index one or two.
It accepts the supplied original profiles `p`, subsequence `σ`, centres `c` and
positive concentration cost `χ`. Its single conclusion returns:

- one strictly increasing further subsequence `τ` and one optional actual
  boundary disc `b`;
- `SelectedDiscAlternative` for those same profiles and that same disc;
- the original complete ordered-level convergence restricted literally to
  `σ ∘ τ` and `c i ∘ τ`;
- `b ≠ none → k = 2`;
- equality of every original source energy with the sum of the unchanged profile
  energies and the actual optional disc area;
- energy convergence and eventual equality of the full signed integral
  `polygonClass` with the sum of those same profile classes and the genuine
  optional disc class.

Energy and class are therefore conclusions for one common constructed limit.
Neither conclusion, absence of concentration, a bubble certificate, nor a
replacement family of profiles is supplied as a new hypothesis.

## Mathematical and witness review

### Local indices and the physical product formula

`NativeBaseStageLimitingIndexLocal.LocalIndexSystem` retains a certified transport
and an actual `TrineSpatialSectionHasIndex` witness for each local strip. The
constructor `exists_localIndexSystem_cap` obtains its cap before the local family,
parameter and positive weight. Existing capped-phase, positive-index,
stationary-index and relative-chain theorems construct its fields. Original
off-centre regularity supplies positivity on nonstationary local strips;
stationary strips have index zero. The full source-minus-matched-chain energy
formula is constructed for these same transport/index witnesses.

`exists_originalPacket_localIndexSystem_cap` obtains the needed regularity from
the complete original local packet. In particular, the later consumer's
`LocalIndexSystem` premise has a producer at the original selection, rather than
being an assumed energy-conservation package.

`NativeBaseStageLimitingIndex` uses `P.base`, the actual selected trine product
datum. This datum retains its original Hamiltonian and perturbed structure; it is
not replaced by a globally round, unperturbed model. `localBaseStrip` is the
literal block restriction of the original full strip and `localBaseChord` retains
the complete chord paths. Physical energy is the sum of the block energies, and
nonstationarity is detected in a block. The index is the sum of the indices from
the same local system.

`base_energy_sub_sum_eq_pi_mul_index_defect` sums the local physical
source-minus-chain formulas, using the full ordered endpoint matches. It yields
the global relative energy/index identity without assuming an absolute
energy/index formula. `base_fixedIndex_energy_eq` then compares two actual base
strips with the same full ordered ends and the same index. This is the needed
constant-energy input, not a conservation premise about a limiting sequence.

### The integer is realized by an actual full derivative

`NativeBaseStageLimitingFredholm.baseStripNormalizedDerivative_fredholm_index`
proves Fredholmness and index additivity for the full normalized product
derivative. It uses finite-product Fredholm/index results and the bounded source
and target coordinate equivalences. The statement now includes the required
`[DecidableEq V]` instance. Completeness of each actual source factor is supplied
by `Submodule.topologicalClosure.completeSpace`, since `StripW1p` is defined as
the topological closure of the strip-core span in the complete jet `Lp` space.
This verifies the hypotheses of `fredholm_index_piMap` without adding a
completeness premise to the public theorem.

`localSection_of_hasIndex` extracts a realized local nonlinear section and its
actual derivative from each retained `TrineSpatialSectionHasIndex` witness.
`exists_product_native_indexedSection` uses those exact factor charts, centres
and derivatives to construct a realized original graph section. Its centre maps
to the entire original compactified strip map; it is a zero, its actual
derivative exists and is Fredholm, and its index is the sum of the retained local
indices.

`NativeBaseStageLimitingSection.exists_base_indexedSection` and
`selectedBaseSection_index` attach that product derivative to the exact
`baseIndex` used in the energy and concentration proofs. This is not a formal
integer assigned independently of the original analytic operator.

**Exact-chart limitation.** This chain proves Fredholmness and the index of the
chosen `selectedBaseSection` derivative. It does **not** assert surjectivity of
that exact derivative. The local index system has no field giving surjectivity
of every exact retained local operator. The original native base regularity
producer supplies a realized onto chart, but the code does not identify it with
this indexed chart. The merged upstream `BaseCorrection.Onto.baseSectionOnto` now
also proves surjectivity of the certified completed physical base sections and
supplies the exact exterior applications. Those completions are preserved. No
identification or transfer from them to this particular `selectedBaseSection`
is asserted here. Stationary index zero alone is not an onto proof. The reviewed
conservation proofs need the constructed index, its nonnegativity/positivity and
the energy identity; they do not silently use exact-chart surjectivity. No
isolation/index-one equivalence, quotient dimension or local chart-coverage claim
should be inferred from this contribution.

### One original selection, before every later consumer

`selectedWeightOrder_with_originalPacket_limitingIndex` places the local index
cap, the normalized base-model cap and an arbitrary additional positive cap `β`
inside the property passed to the existing native-base selector. There is one
invocation of `originalLocalPacket_selector`, after all these caps have been
fixed. It returns the same `rate`, `δ`, `F` and `aL` with:

- the entire `OriginalLocalPacket`, without deleting a count, gluing or
  coefficient-bearing field or weakening its square hypothesis;
- the constructed local index system at that same datum and weight;
- the retained base-model cap and the requested `δ < β`;
- `StageWeight` for every original family `P`, original base nondegeneracy,
  `BaseStageNativeAdmissible`, and the pre-existing realized native onto-chart
  conclusion.

There is no late weight shrinking, replacement local datum or second independent
packet. This is an existence result for the strengthened **initial** selection.
It does not show that an arbitrary previously chosen `δ` satisfying only
`StageWeight` automatically has a local index system. The original action is
applied at the common selected witnesses; documentation must retain this order.

### Classification on the original global profiles

`NativeBaseStageLimitingProfiles` applies the sharp physical selected-profile
budget directly to the supplied original global profiles. It does not extract
factorwise limits with unrelated subsequences and then substitute them for the
original profiles.

For index one, the relative energy/index formula and nonnegative local indices
exclude concentration and yield the required single essential level. For index
two with concentration, the same budget forces zero index for every principal
profile, hence stationarity and zero profile energy. Essentiality and the budget
then give exactly one principal level and one concentration point. The interior
cost is too large; the concentration is on the boundary. The original source
energy is `2π`, and the full source ends agree.

`base_criticalBoundaryProfile_of_selected` constructs a genuine
`CriticalBoundaryProfile` with the same original `σ`, centre and principal strip.
The index-two boundary-disc alternative is included, not excluded by an
incorrect base-product no-bubbling assertion. Empty vertex types and empty
profile families introduce no hidden nonemptiness premise in the final
consumer.

### Physical first disc and full integral class

`NativeBaseStageLimitingConservation.base_lowDim_selected_conservation` uses the
all-stage `CriticalBoundaryProfile.exists_physicalFirstDisc` and the existing
generic physical-disc/class-conservation helpers. It constructs an actual
boundary disc of area `2π` and Maslov index two in the concentrating case. The
disc class is its original boundary-labelled integral class, not an element
defined only by the energy scalar.

In the nonconcentrating case, `τ = id`: the original subsequence is preserved.
In the concentrating case, `τ = w.sub`, exactly the subsequence of the constructed
physical first-disc witness. The same `SelectedDiscAlternative` is passed to the
integral-class theorem. The principal maps, original full ends and restricted
ordered-level jets are retained together with this disc.

`NativeAllStageLowDimConservation.retainedAllStageIndex` uses the new actual
base-product index at the empty stage. At every proper stage it is exactly the
old retained `selectedSection` derivative index.
`retainedAllStageIndex_base_actual` records its equality to the actual derivative
of `selectedBaseSection` at that section's own centre. The all-stage consumer is
the direct empty/proper stage split with these identifications.

### Extraction is supplied, with uniform quantifiers

`NativeBaseStageLimitingEnergyBound.base_fixedIndex_uniform_energy_bound` uses
the finite carrier of complete base chords and the proved same-end,
same-index energy equality. It selects a reference energy only for inhabited
fixed-index endpoint pairs, uses zero for empty pairs, and sums nonnegative
reference energies to obtain one bound before any chord pair or strip is given.
It does not assume finiteness of the strip moduli space.

`NativeAllStageLowDimConservationSelection` takes the maximum of this base bound
and the existing proper-stage bound. One `memberOrderedLevels` invocation
supplies a positive cost before every stage, full chord pair and source
sequence. `allStage_lowDim_conservation` constructs the original `σ`, `c` and
`p`, then calls the conservation consumer on exactly those witnesses. Both the
initial and final restricted `OrderedLevelsAlong` conclusions remain explicit.

For each fixed index `k`, the resulting quantifier order is: common cost and
bound; every stage and full chord pair; every sequence at that index; one
original extraction; one final restriction and optional physical disc carrying
both conservation conclusions. No user-prescribed energy cutoff is needed.

## Compatibility with the merged base correction and recovery

The upstream contribution in `e7343bf` and `74d386b`, retained through main
`4631cc4` at this review HEAD, fits the initial selection used here. The general
recovery-family APIs published in `c1a8ab4` and documented by coordination commit
`fda3bd2` are also available. The following checks concern the public contracts
needed for that compatibility.

`BaseSectionOnto` in `BaseCorrection/InterfacesBase.lean` consumes the original
`OriginalLocalPacket εL hε hπ rate δ F aL`, a
`BaseModelWeightCap G φ εL baseCap`, and `δ < baseCap`. It then treats the same
member `P`, original base strip, original Hamiltonian and completed physical
section at `δ`, with the section's certified frame tails.
`BaseCorrection.Onto.baseSectionOnto` proves that contract.
`surjective_baseExteriorLeft` and `surjective_baseExteriorRight` in
`BaseCorrection/Main.lean` apply it to the literal retained exterior models;
`baseRetainedRightInverse` and the base-pair correction are consequently available
at the same packet and weight. All three initial packet/cap inputs are explicit
outputs of `selectedWeightOrder_with_originalPacket_limitingIndex`.

`BaseCorrection.stageCompletedCorrection` and
`Recovery.allStageCorrectionFamily` consume those same initial outputs together
with `P`, `hw : StageWeight G φ P δ` and
`hreg : AllStripsRegular G φ P hw`. This last condition is compatible with the
`RetainedRegular G φ P hw` input of our all-stage conservation theorem:
`surjective_selectedSection_of_retainedRegular` extends it to stationary proper
strips, yielding `AllStripsRegular` on the same `P` and `hw`. No further datum,
weight or member selection is required. The hypothesis-form constructors should
be instantiated with these retained witnesses; a second invocation of an
order-of-choices selector is unnecessary.

`Recovery.AllStageCorrectionFamily` retains one common set of constants and one
threshold over the original carrier `AllStageBrokenConfigurations G φ P`,
including the base. Its preglues use the original `retainedFrames`; the `proper`
field preserves the previously selected proper-stage inverses and corrections
literally. Its recovery theorems provide smooth maps, the original physical
equation, finite energy, eventual class addition, total-energy addition and
convergence, and physical-jet convergence for that same family. The action names
for total energy and physical jets retain the historical `proper-stage` text,
but their reviewed `TotalEnergyAt` and `PhysicalJetsAt` contracts quantify over
the all-stage carrier.

The correction in this structure is a pointwise choice for each neck length
`R`; its interfaces impose no continuity in `R`. Physical-jet convergence along
cofinal neck sequences does not assert continuous neck dependence. In addition,
the `proper` field pins the existing proper-stage choices separately at each
neck length. The current general interfaces in `Recovery/General.lean` remove
that choice restriction:

- `Recovery.PairCorrectionFamily W` supplies the common correction bounds and
  a corrected zero for every sufficiently large neck for one retained framed
  pair `W`, at any stage including the base.
- `Recovery.StageCorrectionFamily P hw` supplies the common bounds and corrected
  zeros over the entire original all-stage broken carrier. It has neither a
  `proper` field nor an `hreg` parameter. `StageCorrectionFamily.toPair` restricts
  to one carrier member; `exists_ofPairs` assembles supplied pair families over
  a finite carrier, retaining their zeros and inverses after a common threshold.
- `Recovery.AllStageCorrectionFamily.toGeneral` forgets the old `proper` field.
  The `General.*_toGeneral` equivalences identify the old recovery predicates
  with the general predicates for precisely this forgotten value. They assert
  no equality between an independently supplied general family and the old
  selected family.

`Recovery/GeneralInvariants.lean` supplies the invariant conclusions for arbitrary
families of these types. For a pair family `C`, the relevant results are
`C.eventually_polygonClass_add`, `C.eventually_energy_add`, `C.tendsto_energy`
and `C.eventually_nonstationary` (the last requires a nonstationary component).
For `S : StageCorrectionFamily P hw` and
`hFin : Finite (AllStageBrokenConfigurations G φ P)`,
`S.exists_invariantNeck hFin` supplies one later neck with nonstationarity,
original class addition and exact original energy addition for every member.
The projections include `S.eventually_classAddition hFin`,
`S.exists_energyNeck hFin` and `S.exists_nonstationaryNeck hFin`.
`S.tendsto_energy` holds for each member along cofinal neck lengths.
`S.quotient` uses a proof of nonstationarity, and `S.exists_quotientNeck hFin`
retains the original quotient-point class and energy sums.
`General.recoveryProperties S hFin` bundles the six recovery conclusions.
Here `hFin` is supplied by the existing
`finite_allStageBrokenConfigurations G φ hPacket P hw hreg` at the retained
packet, member, weight and all-strip regularity. At the individual-zero level,
`Recovery/Pointwise.lean` already supplies `isCorrection_smooth`,
`isCorrection_physicalEquation`, `isCorrection_finiteEnergy` and
`isCorrection_nativeStrip`.

These general interfaces and their invariant theorems are currently available;
they do not construct neck continuity or coherent collars. A later coherent
family can use these contracts over the same retained datum, positive weight
and frames without being identified with the pointwise selected
`AllStageCorrectionFamily`. No such choice identification or completed coherent
collar construction is assumed in this review or in the limiting-conservation
proof.

These upstream energy/class statements apply to the generated gluing family.
Our conservation statements apply to the arbitrary original fixed-index source
sequences and their actual ordered extractions. The upstream constructors do not
choose or replace our source `u`, subsequences `σ` and `τ`, centres `c`, profiles
`p`, or physical first-disc witness. The two constructions can therefore retain
the same ambient data and weight while serving their distinct consumers.

Exact retained exterior surjectivity and the complete common pointwise correction family,
with these recovery applications, must now be described as available upstream.
The present contribution neither earns their status credit nor reopens them.
The remaining caveat is the absence, in these ten modules, of a separate onto or
isolation bridge for our particular indexed base chart. Full compactification
topology, collar coverage/coherence and the geometric weighted-square and final
common-witness conclusions remain beyond the reviewed conservation result.

## Manuscript correspondence

The manuscript examined is
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`. These are the precise
labels or named paragraphs supported by this contribution:

| Paper location | Relevant assertion | What the reviewed chain supplies |
| --- | --- | --- |
| `sec:intersection`, “Closed classes and relative indices”; `eq:relative-index-area` | Differences of actual strip indices equal the Maslov difference and the area difference divided by `π`, with the same full ordered ends. | The local actual relative-chain formula, transported and summed on the literal base product. |
| `sec:intersection`, “Fixed-index energy bounds”; `eq:fixed-index-energy` | “Thus every fixed-end, fixed-index moduli space has one energy.” | Actual base fixed-index energy equality, its finite-end uniform bound, and the all-stage bound. |
| `sec:intersection`, “Compatible weights for strips” | Cutting and sewing add the full labelled classes; disc attachment uses the class of its boundary label; stationary strips have zero class. | Eventual equality of the original full `polygonClass` to the principal classes plus the same actual disc class. |
| `eq:fixed-boundary-structures` | Boundary bubbles use the prescribed boundary structures. | The selected original datum and actual first-disc witness remain the ones used by the existing physical-disc construction. |
| Proof of `lem:vertex` in `sec:vertex`, paragraph “Finite vertex counts” | Nonstationary components have positive index; stationary strips have index zero; low total index restricts bubbles and breaking. | The base-product index and physical budget justify the required index-one and index-two profile alternatives, including the stationary-plus-disc case at index two. |
| Proof of `lem:graph-integral-weights`, paragraph starting “At the all-equator stage” | Grouping half-edges by vertices gives the product comparison; “A cut adds the labelled classes”. | Literal product restriction without changing native labels, and full integral-class conservation in the corresponding ordinary limits. |

No contradiction with these manuscript assertions was found, and no paper
correction is recommended from this review. The energy identity and class
bookkeeping are components of the paper's compactification argument. They do
not alone establish compactness of the zero-dimensional translation quotient,
its identification with index-one strips, all boundary collars, the full
square-zero identity `eq:pair-square`, or the final nonvanishing/Jain conclusion.
The manuscript's broader claims should not be marked fully formalized on the
strength of this chain alone.

## Conditional action recommendation

After a fresh strict build of the exact accepted sources and successful
exhaustive declaration/origin/export/recursive-axiom checks, promote exactly:

| Action | Recommended status change | Reason |
| --- | --- | --- |
| `energy-equality` | Open to Formalized | The original required low-dimensional limiting-energy conclusion now includes the base stage, with a producer for the same selected profiles. |
| `class-stabilization` | Open to Formalized | The same final selection now carries eventual conservation of the original integral class, including the genuine optional boundary disc. |

Keep the original statements and their low-dimensional, same-family scope. Keep
the existing action dependencies and frozen graph positions. The
`ordered-levels` action's recorded proper-stage statement should not be
silently broadened: the new all-stage producer uses the existing general
bounded-energy `memberOrderedLevels` library theorem together with the new base
bound. The proper-stage first-disc and control statements likewise retain their
precise scopes; their generic helpers are applied to a newly constructed base
critical profile.

No additional active edge to a separately chosen base onto chart is justified by
this proof, because that chart is not its index witness. Do not promote ordinary
low-dimensional compactification, native quotient coverage or isolation,
collars, weighted square, joint base counts or the final theorem from this
contribution. Preserve the accepted upstream exact-exterior, completed-correction
and recovery statuses described above. This report changes no status.

## Reproducible ten-source fingerprint

The order below is part of the fingerprint. Each file hash is SHA-256 of its
unmodified bytes. The aggregate SHA-256 input is, for each row in this order:
UTF-8 repository-relative path, one NUL byte, the lowercase hexadecimal file
hash in ASCII, and one LF byte. Thus neither whitespace nor file order is
normalized.

| Order | Repository-relative path | SHA-256 |
| --- | --- | --- |
| 1 | `JainFirst/Pairwise/NativeBaseStageLimitingIndexLocal.lean` | `0d63c12906a66e026f219ada8afbdd880847f158aa93e3ac70143065b1c60c49` |
| 2 | `JainFirst/Pairwise/NativeBaseStageLimitingIndex.lean` | `679a43f5968109e2175fe4ee8a5bede4ad59b9a7e76af0b74e11091e2cf463c7` |
| 3 | `JainFirst/Pairwise/NativeBaseStageLimitingFredholm.lean` | `7b0f5c7ddee20f357490a78e1044f80d0a62cc3e57696a3995bde0795b95dfcb` |
| 4 | `JainFirst/Pairwise/NativeBaseStageLimitingSection.lean` | `802aed8cf247dc95bc1076068805a98667a51a8a7119d6f90fb8be936a921a2c` |
| 5 | `JainFirst/Pairwise/NativeBaseStageLimitingSelection.lean` | `dcf6a3b142bed8eba9f37fbc82a52ffb57f5f4bdb15bf3101d7f4c476ee86500` |
| 6 | `JainFirst/Pairwise/NativeBaseStageLimitingProfiles.lean` | `a9ef547e7e288c9cd2a1515040475dc83254256ae72ed90f069c1bf4d32006c9` |
| 7 | `JainFirst/Pairwise/NativeBaseStageLimitingConservation.lean` | `f65b71bb6f5c27031f820cbcc27e88ed318c98d302e5fc9f65bb898153fa41ac` |
| 8 | `JainFirst/Pairwise/NativeAllStageLowDimConservation.lean` | `1206a841489a3d003938852abeac070520913aacfe1c33165e28262c6fa554c7` |
| 9 | `JainFirst/Pairwise/NativeBaseStageLimitingEnergyBound.lean` | `27699af5a7dbbeff13ad31c7e0edb7f5cfe9b3b23aee2c81b020d8bfb594cf85` |
| 10 | `JainFirst/Pairwise/NativeAllStageLowDimConservationSelection.lean` | `ddcb79452cdc81267c9965609ae2fb605a8c6e2b9dccea1a37f07ea1607efe60` |

Aggregate digest:
`273710a2f45896ea37effe11e40ba21c50c1f2abfacfdf9e0f7aa036669d17ca`.

Reproduce from the repository root with Python:

```python
import hashlib
from pathlib import Path

names = [
    "NativeBaseStageLimitingIndexLocal",
    "NativeBaseStageLimitingIndex",
    "NativeBaseStageLimitingFredholm",
    "NativeBaseStageLimitingSection",
    "NativeBaseStageLimitingSelection",
    "NativeBaseStageLimitingProfiles",
    "NativeBaseStageLimitingConservation",
    "NativeAllStageLowDimConservation",
    "NativeBaseStageLimitingEnergyBound",
    "NativeAllStageLowDimConservationSelection",
]
aggregate = hashlib.sha256()
for name in names:
    path = Path("JainFirst/Pairwise") / (name + ".lean")
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    aggregate.update(path.as_posix().encode("utf-8"))
    aggregate.update(b"\0" + digest.encode("ascii") + b"\n")
    print(digest, path.as_posix())
print("aggregate", aggregate.hexdigest())
```

This ten-source fingerprint excludes the separate audit module, imported
dependencies, manuscript and this review. Strict build receipts must independently
identify their full checked closure and audit source. The implementation digest
must be updated if any compile fix changes one of these ten files.
