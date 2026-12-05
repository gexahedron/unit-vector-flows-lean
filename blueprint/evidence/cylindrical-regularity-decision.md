# Design decision for the regularity of the cylindrical datum (consult 021)

Tracked copies of the decision, its request and the survey cited by the blueprint records of the Claude lane (the `research/` folder is not tracked). Sources are named above each document.


---

## Decision: consult 021, reply of GPT Astra 6

Source: `research/agents/weight_actions/cylregularity/consult-021-reply.md`

**Decision: take A. Select regular isolated-end data by interior-time perturbations at the one common height, then build the cylinder over exactly those selected paths. Keep the Cayley paths as reference seeds. Their explicit construction does not establish regularity.**

This implements the manuscript’s route. In the [manuscript](paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex:1166):

- Lines 1166–1174 say “Choose once a Hamiltonian image \(P'\)” and “In each cylindrical end, fix at the upper time boundary the structure already chosen for that end.”
- Lines 1214–1216 require: “With the chosen split data, the remaining equation is exactly that of the corresponding end pair.”
- Lines 764–766 explicitly supply the method: “Perturbations supported at interior times give ordinary strip transversality.”
- Lines 2693–2758 implement the Hilbert/Cayley, universal-surjectivity, Sard–Smale and stationary-operator argument.

“Already chosen” at line 1174 refers specifically to the **boundary structure**, not to an identification with an `OrdinaryStageFamily` member. Biran–Cornea require both the restricted end complexes and cylindrical complexes to be well defined; FHS explicitly permits structure perturbations outside fixed neighbourhoods of the asymptotic orbits. These support the relative selection above. [BC13, Lemma 4.4.1](https://dms.umontreal.ca/~cornea/lcob1-JAMS.pdf#page=18), [FHS95, Theorem 5.1 and Remark 5.2](https://people.math.ethz.ch/~salamon/PREPRINTS/trans.pdf#page=16).

Treat the outgoing-image brane **directly** as `nativeTraceEndStageBrane … (insert edge s, true)`. Select one end datum per index in `Finset E × Bool`, reused through `endIndex`; never select separate witnesses for repeated occurrences of an end.

Neither `mixedRegularityAll` nor the base theorem `selectedWeightOrder_with_originalPacket_nativeBase` supplies this selection. The former concerns stage branes and a constrained stage family. The latter concerns the literal selected local product, whose Hamiltonian need not be the cylinder’s common height Hamiltonian. Transporting only the outgoing brane would also change the pair. Keep these ordinary regularity results for the independent-data continuation comparison, as the manuscript’s Hamiltonian-invariance step requires.

**The cylinder needs generalization, not instantiation.** Introduce aligned reference data carrying arbitrary compatible paths with the common lower and prescribed upper slices. Generalize:

`originalReference`, `originalHeightData`, `originalFinalData`, `originalLower`, `actualCompactEnds`, `actualSharedData`, `originalMovedLower`, and `ActualFamily`.

Then propagate those arguments through the graph/end-count attachments, Fredholm and regularity interfaces, and continuation endpoints. Retain `nativeCylindricalEndReferenceData` as the seed constructor. The generic `compactData`, `NativeCylindricalEdgeFirst.data`, and `NativeCylindricalAdmissible.Family`/`exists_family` already provide reusable construction layers.

The direct-reference inventory contains 50 modules, about 11,900 source lines—not all requiring rewriting. Expect a migration across dozens of modules plus several thousand analytic proof lines. The survey alone estimates 800–1,500 lines for diagonal transfer; this is not a small adapter.

Use this selection order:

1. Fix boundary structures, seed references and the buffered test geometry. Select **one** common height `a`, with nondegeneracy and finite chords.
2. Construct an end family `Q(p)` varying only \(J\), supported at interior times away from fixed chord neighbourhoods. Every member retains the same Hamiltonian, boundary slices and chord germs. Construct the cylindrical families `F(p,s)` parametrically.
3. Establish spectral, decay, Fredholm and continuation caps uniformly before selecting parameters. The generic `exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm` accepts an arbitrary parameter type: use `(p,b)` with the common frozen neighbourhoods. This requires an attachment proof; the current fixed-reference theorem alone does not establish it.
4. Choose the retained `δ` below the common minimum, coordinating the ordinary/base selector where required. Select the regular end tuple `p*` at that weight. Retain `F(p*,s)` and its member selections; then select `b*_s` from the residual intersection for both profiles. All downstream constructions use `A*_s = F(p*,s).data b*_s`.

Thus **height precedes regular end selection; weight precedes both regular selections**. Equal Hamiltonians and equal lower slices preserve one common transported lower structure.

The current `EndDataRegularity` cannot remain the closing statement: it asserts regularity of fixed Cayley paths. Replace it with a selector, schematically
\[
\exists\beta>0,\quad\forall\,0<\delta<\beta,\quad
\forall^{\mathrm{res}}p,\ \mathrm{EndDataRegular}(Q(p),a,\delta).
\]
Use the assembly at the retained `δ,p*`; do not infer a whole weight interval for one selected `p*` from selection at one weight.

For the blueprint, use prefix **`cylindrical-test-curves--`** for every `--suffix` below. **All listed records are Open.** Common assumptions are the finite graph/incidence data, \(0<R<1/8\), fixed edge and boundary structures, the retained height and actual end branes; downstream records retain the identical `Q(p*)`, buffered window, families and weight.

| Suggested id and title | Single statement; additional assumptions | Inputs → consumers |
|---|---|---|
| `--end-perturbations`: Construct permitted end perturbations | Construct the compatible end family with fixed Hamiltonian, boundary slices and chord neighbourhoods. | Common-height selection, `--end-nondegeneracy`, compact-end finiteness → end selection and uniform-cap attachment. |
| `--end-family-weight-cap`: Bound weights before end selection | Produce one positive admissible cap for the end and associated cylindrical families over all `(p,b)`. | End perturbations, generalized admissible-family/Fredholm attachments, spectral and continuation caps → end selection and retained-weight selection. |
| `--end-data-regularity`: Select regular isolated-end paths | At the retained admissible weight, select one end tuple whose every nonstationary isolated-end strip has `ActualStripStateRegular`. Include outgoing-image ends. | End perturbations and uniform cap → `--diagonal-regularity`, `end-blocks`. |
| `--diagonal-split-transfer`: Split the diagonal linearization | For every equal-end strip, identify its realized weighted derivative with the planar scalar operator ⊕ the corresponding selected end derivative; assume weight below the planar gap. | Constant projection, end-neighbourhood readback, actual branes and Fredholm attachment → diagonal regularity and `end-blocks`. |
| `--selection-conjugacy`: Transfer regularity between charts | Realized-chart regularity implies `CrossBlock.LevelRegular` for the same strip, weight and member selection. | Actual branes and Fredholm selections → the three class nodes. |
| `--cross-regularity`: Regularize cross strips | Residually many parameters of the retained family make every cross strip regular, for both profiles. | Admissible family, Fredholm attachment, finite chords, chart conjugacy → all-strip regularity. |
| `--stationary-regularity`: Regularize stationary strips | Every stationary strip of every member is regular below the fixed end gap. | Spectral cap, Fredholm attachment, chart conjugacy → all-strip regularity. |
| `--diagonal-regularity`: Regularize diagonal strips | Every nonstationary equal-end strip of every member built over `Q(p*)` is regular. | End-data regularity, split transfer, chart conjugacy → all-strip regularity. |
| `--all-strip-regularity`: Select one fully regular cylindrical member | Select `b*_s` making every strip regular for both required profiles, at the retained witnesses. | Exactly the three class nodes → its existing six consumers. |

The last node becomes the selection/assembly action. The existing partition and residual-intersection proofs supply its logical assembly, not the missing analytic packages. Preserve all six consumers, including `--selected-comparison-endpoints`.

**Remove both direct arrows from `mixed-regularity` and `mixed-regularity--base-stage` to all-strip regularity.** Preserve their ordinary/continuation uses. Preserve old formalizations and evidence; a generalized active statement stays Open until proved for the new references.

The first immediate Lean lemma should generalize lower alignment. For arbitrary `refs` satisfying `(refs i).complexStructure.freezeSmooth 0 = Jref`, define
`Q a i := chordFinalFrameData (sphereHeightStripData (refs i) a) hσ`
and prove:

```lean
∀ a i j,
  (Q a i).complexStructure.freezeSmooth 0 =
    (Q a j).complexStructure.freezeSmooth 0
```

Start from `nativeTraceEnds_heightFlow_reference_eq` and `nativeCylindricalFinalFrame_common_lower`. Next extract reference-independence of endpoint nondegeneracy from the existing `chordEndpointPairs`/`chordEndpointDifference` argument. Neither requires regularity. Diagonal operator work can also start from `ActualFamily.at_end_neighborhood`, the strip homeomorphisms and scalar-strip inverses.

Do not close the selection node by assuming end regularity; substitute a newly constructed family for the retained cylindrical family; identify different end equations through equal boundary slices; infer derivative surjectivity from a carrier homeomorphism; shrink an already retained weight without proof; or take `b*=0` from residual genericity.

I printed the requested records and performed a read-only source review; no files were edited and no builds were run.


---

## Request of consult 021

Source: `research/agents/weight_actions/cylregularity/consult-021-request.md`

## Consult 021 (5 Dec 2026, 17:00 CET): decide how the cylinder gets regular end data

You are consulted to DECIDE a design question of a Lean 4 formalization (Floer-theoretic proof of Jain's first
unit-vector-flow conjecture). The project owner delegated this decision to you. You have read-only access to the
repository in the working directory. Do not edit anything; do not build. Give one decision with reasons, not a
menu.

Standing rule of the project owner (binding for your decision): formalize the route of the manuscript and of the
published literature it cites; never choose a shortcut that adds mathematical uncertainty in order to reuse
existing code. Rework of existing Lean is acceptable when the manuscript route requires it. The blueprint
(`blueprint/milestones.json`; node policy in `AGENTS.md`, section "Blueprint nodes and pruning") must correspond to
the full proof: one self-contained statement per node, honest status, the same selected witnesses throughout.

### Read

1. Manuscript `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`: lines 1154–1356 (`prop:cone`, §3.1: the
   two test curves, split data, "with the chosen split data, the remaining equation is exactly that of the
   corresponding end pair", "In each cylindrical end, fix at the upper time boundary the structure already chosen
   for that end", "Regularity excludes a nonconstant such strip") and lines 2643–2758 (regularity: perturbation
   family at interior times away from the chords, universal surjectivity, Sard–Smale, stationary strips).
2. The survey of today: `research/agents/cyl_regularity/survey/PLAN.md` (sections 1, 3, 5, 6) and its compiled
   statements `JainFirst/Unconditional/CylindricalRegularity/Interfaces.lean` (`AllStripRegularity`,
   `CrossRegularity`, `StationaryRegularity`, `DiagonalRegularity`, `EndDataRegular`, `EndDataRegularity`,
   `DiagonalTransfer`) with the checked assembly `Assembly.lean`.
3. The Lean objects in question: `JainFirst/Pairwise/NativeCylindricalEndReferenceData.lean` (the aligned Cayley
   reference paths), `NativeCylindricalOriginalEndSplitData.lean` (`originalHeightData`, `originalFinalData`,
   `actualSharedData`), `NativeCylindricalAdmissible{Family,FreeRegion,EndGeometry,EndCounts,Universal}.lean` (the
   admissible family, frozen on both test graphs and on every end fibre), the class `OrdinaryStageFamily`
   (`JainFirst/Unconditional/OrdinaryStage/`) and the proved selection `mixedRegularityAll`
   (`JainFirst/Unconditional/StageRegularity/Main/`), and the base-stage regularity
   (blueprint node `mixed-regularity--base-stage`; find its Lean).
4. Blueprint records (print them): `cylindrical-test-curves--all-strip-regularity` with its inputs and consumers,
   `mixed-regularity`, `mixed-regularity--base-stage`, `end-blocks`, `cylindrical-test-curves--end-nondegeneracy`,
   `cylindrical-test-curves--actual-brane-attachment`, `cylindrical-test-curves--admissible-perturbations`,
   `cylindrical-test-curves--selected-comparison-endpoints`.

### The finding

The action `cylindrical-test-curves--all-strip-regularity` ("Choose one permitted actual cylindrical datum for
which every required strip is regular") splits into three classes of strips of a member `F(b)` of the admissible
cylindrical family:

* cross strips (chords over different planar points): regular for residually many `b` by Sard–Smale on the
  retained family — being proved now;
* stationary strips: constant end model — provable;
* nonstationary equal-end ("diagonal") strips: ALL outgoing strips and the same-fibre incoming strips. Their planar
  projection is constant at a crossing on the lower test graph, and every member of the family is frozen on both
  test graphs and on every end fibre, so no choice of `b` changes their equation. Their regularity is exactly the
  regularity of the isolated-end equations `originalHeightData hRef upper hUpper a i =
  sphereHeightStripData (nativeCylindricalEndReferenceData hRef (hUpper i)) a` for the three ends of each stage
  (compiled statement `EndDataRegularity`), transferred through the planar ⊕ end-fibre splitting (compiled
  statement `DiagonalTransfer`, not in Lean).

No proved node gives `EndDataRegularity`: the end equations are fixed aligned-reference Cayley paths with the height
Hamiltonian; they carry no perturbation parameter; they are not members of `OrdinaryStageFamily`; the outgoing ends
`(insert edge s, true)` use the outgoing-sphere image brane rather than a stage brane. The committed arrows
`mixed-regularity → all-strip-regularity` and `mixed-regularity--base-stage → all-strip-regularity` express the
intended source of end regularity, but no Lean statement connects them. The manuscript says the end structures
were "already chosen" (regular).

### Decide

1. **Where does regularity of the isolated-end data come from in the formalization?** Candidates found so far:
   (A) a new regular-parameter selection for the aligned end references (interior-time perturbations away from the
   chords that keep the common lower slice, the prescribed upper slices and end nondegeneracy), with the cylinder
   (`actualSharedData` and everything typed to the fixed Cayley references) rebuilt over, or generalized to, the
   selected references;
   (B) building the cylinder ends from the regular member selected by `mixed-regularity` (and the base stage from
   `mixed-regularity--base-stage`), so that the two committed arrows become honest — then say what happens with the
   outgoing-image end, with the common-lower-structure construction (one common Hamiltonian flow), and with the
   fact that the cylinder sources are typed to `hRef upper hUpper` and the Cayley reference paths;
   (C) anything else that is the manuscript's actual route.
   State which one IS the manuscript's route (quote the lines), whether the cylinder modules can be instantiated or
   must be generalized/rebuilt (name the declarations that would change and estimate the size), and the order of
   selections so that the same witnesses are kept (end data first, then the height `a`? the weight? the cylindrical
   parameter `b*`?).
2. **The blueprint nodes to record now** (exact id suggestion, title, statement, assumptions, inputs, consumers,
   status Open) for: the end-data regularity; the split transfer for diagonal strips; and whether
   `all-strip-regularity` should become the assembly of three class nodes (cross, stationary, diagonal) — and
   which of the arrows from `mixed-regularity` and `mixed-regularity--base-stage` stay.
3. **What can be proved immediately** towards your decision without waiting for anything (first Lean statement,
   starting declarations), and what must not be done (the tempting wrong fixes: for example assuming end regularity
   as a hypothesis of a "proved" node, substituting a self-constructed regular family for the retained one, or
   taking `b* = 0`).

Up to 1,500 words. Lead with the decision.


---

## Survey: cylindrical-test-curves--all-strip-regularity

Source: `research/agents/weight_actions/cylregularity/survey-PLAN.md`

## Survey plan — `cylindrical-test-curves--all-strip-regularity` (agent `csr`, 5 Dec 2026)

Read-only survey. Survey started at origin/main `ed3dad2`; during the survey the coordinator committed
`7699a20` (CylindricalFredholm Formalized, record of `--all-strip-fredholm` restated, new Open action
`--selected-comparison-endpoints` with this action as input). The CylindricalFredholm sources I import are the
committed ones (unchanged).

Compiled (strict `leanq` builds, agent `csr`, receipts in `research/agents/coordinator/checks/leanq-receipts.jsonl`,
logs `csr_build_*.log` here):

| file | content | build |
|---|---|---|
| `JainFirst/Unconditional/CylindricalRegularity/Interfaces.lean` (367 lines) | closing statement `AllStripRegularity`, consumer shape, three packages, five sub-packages; `Prop`/`def` only, no theorem | passed |
| `JainFirst/Unconditional/CylindricalRegularity/Assembly.lean` (334 lines) | `allStripRegularity_of_packages`, `allStripRegularity_of_subpackages`, `classRegularity_of_actual`, three package-from-sub-package theorems, consumer fits `exists_regular_member`, `residual_regular_of_windows`; five enforced three-axiom guards | passed |

Two missing base artifacts were built with `build_missing.py` (`CobordismFixedBoundaryWeightedSideTangent`,
`CobordismFixedBoundaryOriginalSideTangents`; sources unchanged). No `sorry`, no axiom, no git write, nothing
written outside `JainFirst/Unconditional/CylindricalRegularity/` and this folder.

### 0. Collision check

* No lane claims this action: neither the top of `git show origin/main:blueprint/coordination.md` nor its claims
  table has a row for `--all-strip-regularity`, `CylindricalRegularity` or `cyl_regularity` (checked at `ed3dad2`
  and again at `7699a20`). No untracked file touches these objects. The admissible-family sources
  (`NativeCylindricalAdmissible*`) belong to a completed Codex lane (read only).
* Adjacent active work: (i) referee `cfref` of CylindricalFredholm — now committed (`7699a20`); my files import
  `CylindricalFredholm.Statements`/`.Main` and must be rebuilt if those change. (ii) Antigravity continuation lane
  (`contdata` was building `ContinuationEndJets` during the survey): one retained weight; my statement is in cap
  form so that its cap enters the same `min`. (iii) The new action `--selected-comparison-endpoints` consumes the
  selected member `F(b*)` produced here.

### 1. The action, the manuscript, the consumers

Record: "Choose one permitted actual cylindrical datum for which every required strip is regular." Needs
(committed): `--admissible-perturbations` (proved), `--all-strip-fredholm` (proved at `7699a20`),
`mixed-regularity` (proved), `mixed-regularity--base-stage` (proved). Consumers: `end-blocks`,
`cross-block-bubbles--positive-residual-chain-index` (Conditional on `AllStripsRegular`),
`cross-block-equation--index-two-boundary`, `--rigid-finiteness`, `continuation-analysis--endpoint-compactness`,
and since `7699a20` `--selected-comparison-endpoints`.

Manuscript (`s2_flows_bridgeless_graphs.tex` 1154–1356, `prop:cone`): "Use the test-curve configuration and
projection-preserving regular data in the proof of Biran–Cornea Lemma 4.4.1"; the data split near the lower test
curve and the end fibres; "with the chosen split data, the remaining equation is exactly that of the corresponding
end pair"; "In each cylindrical end, fix at the upper time boundary the structure already chosen for that end"; the
cross-block compactification uses "Regularity excludes a nonconstant such strip [of index zero]". The regularity
paragraph relied on is 2643–2758 (Hilbert/Cayley family supported at interior times away from the chords;
universal surjectivity by the annihilator argument; Sard–Smale in a countable cover of weighted charts;
stationary strips by the constant model). For the cylinder this means: the end pairs carry data already chosen
regular; the cylindrical perturbation (supported in the free region) makes the cross strips regular.

#### Which strips are "required" (Lean facts)

* Outgoing profile (all stages): every strip has constant planar projection at the unique outgoing crossing
  (`NativeCylindricalAdmissibleEndGeometry.lean:120,126`). All outgoing strips are equal-end ("diagonal").
* Incoming profile (proper stages `edge ∉ s`): equal-end strips at the torus fibre and at the antidiagonal fibre
  (constant projection, `:79`), the forbidden direction is empty (`:86`), and the cross-incoming strips (the
  entries `a`; they visit the free region, `NativeCylindricalAdmissibleVisits.lean:80`).
* Stationary strips (equal-end) are levels of matched chains (`CrossBlock/TotalIndex.lean:80` needs them
  regular for `levelIndex ≥ 0`).
* `CrossBlock.AllStripsRegular` (`CrossBlock/Interface.lean:144`) asks for **every** strip of the datum; the
  positive-chain-index consumer uses it for every level of a matched chain, including equal-end and stationary
  levels. So all three classes are required.

#### What "regular" means in the consumers' type

`CrossBlock.LevelRegular δ u` (`Interface.lean:106`): some `CobordismFixedBoundarySpatialSectionData` at the weight
`δ` on the tube/frame of the selection's strip family of `u`, carrying the certificate
`MixedStageCobordismRelativeUniformWeightCertificate` (same symbol, Fredholm, index = reference index, physical
slice), with surjective `linearization`. The selection is `MixedStageCobordismRelativeUniformFamilySelection …
(F.data b) r η`, which the proved Fredholm action supplies on every member with `(r, η)` before `b`
(`CylindricalFredholm.familySelection_of_window`, `Main.lean:125`). The weight is chosen before `b*`, below a cap.

#### Which datum is chosen, and how small

One admissible family per stage `s` (`ActualFamily (bufferedWindow W) edge hRef upper hUpper s a`) at the one
retained height `a`; the two profiles of stage `s` share the datum `(Fam s).data b`. Parameter spaces of
different stages are independent, so "one choice for all stages" is the tuple `(b*_s)`; no consumer couples
stages. The conclusion is residual in `b` (a residual set of the complete space `ℓ²` is dense), so `b*` exists
and can be taken in any ball around `0`; nothing requires `b*` small, and `b* = 0` is not available in general.
The buffered window: the cross-incoming visits are proved for families over `bufferedWindow W`
(`universal_surjective_of_fredholm`, `NativeCylindricalAdmissibleUniversal.lean:92`), so the statement is over
`bufferedWindow W` (the same-witness contract of `evidence/admissible-cylindrical-family.json`).

### 2. The exact statement (compiled, `Interfaces.lean`)

```lean
abbrev MemberSelections (a) {profile} (hprofile : ContDiff ℝ ∞ profile) (s)
    (F : ActualFamily (bufferedWindow W) edge hRef upper hUpper s a) (r η : ℝ) : Type :=
  ∀ b : HilbertParameters, MixedStageCobordismRelativeUniformFamilySelection RD
    (lowerEmbedding G φ edge (P a (∅,false)) hprofile) (upperEmbedding edge hR s)
    (lowerEmbedding_range …) (upperEmbedding_range edge hR s) (F.data b) r η

def ResidualAllStripsRegular (a) {profile} (hprofile) (Fam) (δ) (stages : Finset E → Prop) : Prop :=
  ∀ s, stages s → ∀ {r η} (sel : MemberSelections … a hprofile s (Fam s) r η), δ < η →
    ∀ᶠ b in residual HilbertParameters,
      CrossBlock.AllStripsRegular RD (lowerEmbedding …) (upperEmbedding edge hR s) … (sel b) δ

def Capped (Q : ℝ → Prop) : Prop := ∃ β > 0, ∀ δ, 0 < δ → δ < β → Q δ

def AllStripRegularity : Prop :=
  ∀ (a : Dart E → Vec3) (_hEnd : ∀ i, NondegenerateChordEndpoints … (P a i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR _ edge i))
    (_hFinite : ∀ i, Finite (HamiltonianChord (P a i) G.vertexConstraint (range (nativeTraceEndStageParam …))))
    (Fam : ∀ s, ActualFamily (bufferedWindow W) edge hRef upper hUpper s a),
    Capped fun δ ↦
      ResidualAllStripsRegular … a (outgoing profile of bufferedWindow W) Fam δ (fun _ ↦ True) ∧
      ResidualAllStripsRegular … a (incoming profile of bufferedWindow W) Fam δ (fun s ↦ edge ∉ s)
```

Plain reading: for the retained height and families, there is a cap `β > 0`; for every weight `0 < δ < β`, every
stage (incoming: proper stages), every window containing `δ` and every member selection fixed before the parameter,
residually many `b` make **every** strip of `(Fam s).data b` regular in the `CrossBlock` sense. Consumer fits
(compiled, `Assembly.lean`): `exists_regular_member` (one `b` regular for both profiles of a proper stage) and
`residual_regular_of_windows` (selections taken from the proved Fredholm windows).

#### Hypotheses traced to proved nodes

| binder | supplier |
|---|---|
| `G φ edge hRef upper hUpper hR W` | ambient data of the whole cylindrical development (as in `CylindricalFredholm.Statements`) |
| `bufferedWindow W` | `NativeCylindricalAdmissibleVisits.lean:40`; node `--admissible-perturbations` (same-witness contract) |
| `a`, `hEnd`, `hFinite` | `exists_selectedHeight_all_finite` (`NativeCylindricalGraphSelectedHeight.lean:138`); nodes `--end-nondegeneracy`, `--compact-end-chords-finite`, `transverse-test-image--common-height-family` |
| `Fam s` | `exists_actualFamily` (`NativeCylindricalAdmissibleFamily.lean`, section Actual); node `--admissible-perturbations` |
| `δ < β` (cap) | retained weight = coordinator `min` of this cap, `CylindricalFredholm.familyCountCap` (`Main.lean:77`), the compact spectral selector (`familyJointCountSpectralWeight`, `Main.lean:104`; node `--common-spectral-weight`) and the continuation caps |
| `sel`, `δ < η` | `CylindricalFredholm.familySelection_of_window` (`Main.lean:125`) on `familyOrdinarySections` windows (`Main.lean:70`); node `--all-strip-fredholm` (proved, `7699a20`) |
| conclusion shape | `CrossBlock.AllStripsRegular` (`CrossBlock/Interface.lean:144`) |

### 3. Reuse analysis

* **The cylindrical family is not an instance of `OrdinaryStageFamily`** and does not map into it: it is a
  `NativeCylindricalAdmissible.Family` of `StripData (form RD)` on the planar × sphere target
  `CobordismFixedBoundaryAmbient (RD → UnitSphere)`, perturbed in a free region; `OrdinaryStageFamily` is a class
  of stage data on `Dart E → UnitSphere` with the selected sections `selectedSection` (HeightStage
  `MixedStageCompatibleCore*` frame).
* **StageRegularity packages**: all are typed to `HeightStagePerturbation`/`selectedSection`/`MixedStageCompatibleCore*`
  and do not apply unchanged. The cylindrical problem lives in the `CobordismFixedBoundary*` frame, which already
  has its own counterparts: joint section `exists_cobordismFixedBoundary_hilbertJointSection_of_activeRegion`
  (`CobordismFixedBoundaryHilbertJointFromRegion.lean:57`, ≙ package J), universal surjectivity
  `…hilbertUniversalSurjective_of_activeRegion` (≙ U; already attached to `F` in
  `universal_surjective_of_fredholm`), local bad sets from the joint section
  `exists_cobordismFixedBoundary_recoveredNativeRegularity_of_jointSection_labels`
  (`CobordismFixedBoundaryRecoveredRegularityLabels.lean:59`, ≙ W+C), countable ordered-end cover
  `exists_cobordismFixedBoundary_denseRegularParameters_of_orderedEndCovers`
  (`CobordismFixedBoundaryOrderedEndRegularityCover.lean:36`, ≙ R). A complete instance of this chain for a
  graph-clear incoming family exists: `exists_mixedStage_nativeIncoming_denseCrossRegularParameters`
  (`MixedStageNativeIncomingFixedParameterRegularity.lean:77`) — but it constructs its own family; this action
  must use the retained `F` (evidence of `--admissible-perturbations`), hence a port (package X3). The only
  StageRegularity parts that serve as templates are `Frame/ConjugacyCentred.lean` + `Frame/Spatial*` (for the
  bridge X5) and `Stationary/{ConstantFrame,Main}.lean` (for S1); the generic engine
  `Native/StripAnalysis/RelativeSardSmalePullback.lean` is shared.
* **What `mixed-regularity` and `mixed-regularity--base-stage` contribute: nothing, at the level of the Lean
  objects.** Their conclusions are about strips of members of `OrdinaryStageFamily` (stages `s ≠ ∅`) and of the
  base product `P(∅)`. The strips they would have to cover here are the equal-end strips, which are strips of the
  isolated-end equations `originalHeightData hRef upper hUpper a i = sphereHeightStripData
  (nativeCylindricalEndReferenceData hRef (hUpper i)) a` (fixed Cayley reference paths, transported to the zero-H
  final frame `originalFinalData` and carried by `actualSharedData`, `NativeCylindricalOriginalEndSplitData.lean:205,293`).
  These are not members of the class (different time-dependent `J`; no identification exists in Lean), and the
  outgoing ends `(insert edge s, true)` use the outgoing-sphere image brane `nativeTraceEdgeEndMap ∘ nativeStageParam`,
  not a stage brane. The two needs arrows are therefore not justified by any statement this action can use;
  see the design note in §6.

### 4. Architecture (compiled statements and checked assembly)

Partition of the strips (`StripClass`, `StripClass.mem_partition`): `cross` (chords over different planar
points), `stationary`, `diagonal` (nonstationary, equal planar ends). Packages (all in cap form, both profiles,
residual in `b`): `CrossRegularity`, `StationaryRegularity`, `DiagonalRegularity`;
`allStripRegularity_of_packages : CrossRegularity → StationaryRegularity → DiagonalRegularity → AllStripRegularity`.

Sub-packages (the engine concludes `ActualStripStateRegular (embeddingBrane j₀) (embeddingBrane j₁) δ u`, regularity
in some realized chart; `ResidualActualRegular`, `ActualClassRegularity`):

| pkg | Prop (Interfaces) | content | start (file:line) | size | risk |
|---|---|---|---|---|---|
| **X1** | (internal to X) | joint section `CobordismFixedBoundaryNormedJointSection u C F.data b P₀ L (closure (freeRegion RD W')) margin` + onto coprod at every cross strip of `F.data b` with a Fredholm chart | `CobordismFixedBoundaryHilbertJointFromRegion.lean:57`; call pattern `CobordismFixedBoundaryNativeIncomingGraphClearJoint.lean:105–117`; field wiring `NativeCylindricalAdmissibleUniversal.lean:92–134`; `incoming_chord_protected` (`…AdmissibleReadback.lean:145`), `crossIncoming_free_visit` (`…AdmissibleVisits.lean:80`), `cobordismFixedBoundary_crossFibre_nonstationary` (`CobordismFixedBoundaryCarriers.lean:193`) | ~80 | low |
| **X2** | (internal to X) | physical-section atlas `MixedStageCobordismFamilyPhysicalSections` (end readouts, matrix bound, weighted charts) for every strip of every member, window before `b`, both profiles; cap over the finitely many stages | `exists_mixedStageCobordismRelativeFamilyUniformLabelSections` (`MixedStageCobordismRelativeFamilyUniformSections.lean:79`); supplier wiring copied from `CylindricalFredholm/FamilySections.lean:80,139` | ~120 | low |
| **X4** | (internal to X) | chord classification: outgoing has no cross strip (`outgoing_constant_projection`, `NativeCylindricalAdmissibleEndGeometry.lean:120` + `u.atInput/atOutput`); incoming cross strips have the heights `0` and `8R·Im(rot)` in either order (premise `hEnds` of X1/X3) | `…EndGeometry.lean:66,79,86`; `CrossBlock/CrossIncoming.lean`; `NativeCylindricalDiagonal*` | ~120 | medium |
| **X3** | `CrossActualRegularity` | Sard–Smale on `F`: strata by reference chords (`F.chordEquiv`, `…Readback.lean:39/52`; finiteness `selectedHeight_incoming_finite`, `NativeCylindricalGraphSelectedHeight.lean:118`), local nowhere-dense bad sets, ordered-end cover, dense Gδ ⇒ residual | port of `MixedStageNativeIncomingFixedParameterRegularity.lean:77–193`; engines `…RecoveredRegularityLabels.lean:59`, `…OrderedEndRegularityCover.lean:36` | ~200 | low–medium |
| **X5** | `SelectionConjugacy` | bridge: realized-chart surjectivity ⇒ surjectivity of the certified weighted derivative of any selection at the same strip/weight (two charts' derivatives conjugate by isomorphisms of `W^{1,4}_δ` and `L⁴`) | template `StageRegularity/Frame/ConjugacyCentred.lean` (182) + `Frame/Spatial*` (~1,300); `SpatialStripTube.spatialSection_fderiv_intertwines_fibreMap` (`Floer/V4/PairExistence/SpatialStripFrameConjugacy.lean:52`); `surjective_stripJetOperator_iff_of_fibreGauge` (`Native/StripAnalysis/FibreGaugeConjugacy.lean:60`); `CobordismFixedBoundaryCentreReadout.lean:145,230`; `mixedStageCobordismRelativeFrame_eq_of_matrix_eq` (`MixedStageCobordismRelativeFrameReadout.lean:42`); the realized charts of the engine: `actualStripStateRegular_of_surjectiveSlice` (`CobordismFixedBoundaryNormedJointRealization.lean:95`), `restrictedSectionRealized` (`CobordismFixedBoundaryRestrictedJointRealization.lean:98`) | 600–1,200 | **high** (long pole; if the generic form is too hard, narrow it to the charts produced by the engine — that changes the Prop and the assembly, report first) |
| **S1** | `StationaryActualRegularity` | stationary strips: translation-invariant end operator invertible for `δ` below the full end gap (planar slope × compact end); the Fredholm window `[0, η)` and the certificate index fix the gap | templates `StageRegularity/Stationary/{ConstantFrame,Main}.lean`, `JainFirst/Unconditional/DiscFaceIndex/` (stationary index zero); `EndSpectralRealization` (`CylindricalGraphFredholmWeight.lean:86`); planar caps `CobordismFixedBoundaryIncomingPlanarAngleCaps.lean:68` | 500–900 | medium–high |
| **D1** | `EndDataRegularity` | regularity at `δ` of every nonstationary strip of the isolated-end equations `P a (endIndex edge s k)` (vertex brane, `nativeTraceEndStageBrane`) | — | — | **not provable now** (§5) |
| **D2** | `DiagonalTransfer` | split transfer: at an equal-end strip (constant projection at a crossing, frozen split region) the cylindrical linearization = planar scalar operator ⊕ isolated-end linearization (through `originalFinalData`) | `NativeCylindricalAdmissibleEndCounts.lean:74–260` (vertical J, carrier homeomorphisms for every parameter); `actualSharedData_at_selected_end` (`NativeCylindricalOriginalEndSplitData.lean`, after :293); `…EndGeometry.lean:79,126`; planar caps | 800–1,500 | high |

Compiled assembly: `classRegularity_of_actual` (realized-chart class + X5 ⇒ class), `crossRegularity_of_actual`
(X3 + X5), `stationaryRegularity_of_actual` (S1 + X5), `diagonalRegularity_of_endData` (D1 + D2 + X5),
`allStripRegularity_of_subpackages : CrossActualRegularity → StationaryActualRegularity → SelectionConjugacy →
EndDataRegularity → DiagonalTransfer → AllStripRegularity`.

Schedule (two Lean slots): wave 1 X1 ‖ X2 ‖ X4 ‖ X5 (X5 is the long pole); wave 2 X3 (uses X1, X2, X4 as
lemmas) ‖ S1 (after the X5 lemmas); then `crossRegularity_of_actual` closes package X. D2 can start in parallel but
is useful only once D1 is resolved. Missing base artifacts for X1/X3 (to build with `build_missing.py`):
`NativeCylindricalAdmissibleUniversal`, `CobordismFixedBoundaryHilbertJointFromRegion`,
`…NativeIncomingGraphClearJoint`, `MixedStageNativeIncomingFixedParameterRegularity`,
`…RecoveredRegularityLabels`, `…OrderedEndRegularityCover`, `NativeCylindricalAdmissibleEndGeometry/EndCounts`
and their closures (preview with `--list` first).

### 5. Verdict

**A provable part exists; the action cannot be closed now.**

* Provable from proved nodes (no new mathematics, only attachment and the chart-change bridge):
  `CrossRegularity` (X1–X5) and, with more work, `StationaryRegularity` (S1 + X5). Narrowed statement: the
  compiled `CrossRegularity` (and `StationaryRegularity`): for the retained height and families, a cap, and for
  every `δ` below it, every window containing `δ` and every selection, residually many `b` make every cross
  (resp. stationary) strip of both profiles `CrossBlock.LevelRegular`.
* Explicit open obligation: `DiagonalRegularity`, i.e. regularity of every nonstationary equal-end strip
  (all outgoing strips; the same-fibre incoming strips). Exact obstruction:
  1. These strips lie in the frozen region of **every** member: their projection is constant at a crossing on the
     lower test graph (`…EndGeometry.lean:79,120`), and `freeRegion` excludes both test graphs and every end fibre
     (`NativeCylindricalAdmissibleFreeRegion.lean`, `incoming/outgoing_graph_not_mem_freeRegion`; `Family.frozen`).
     No choice of `b` affects them.
  2. Their regularity is therefore the regularity of the isolated-end equations (D1). No proved node supplies
     D1: the end equations are the fixed aligned-reference Cayley paths with the height Hamiltonian
     (`nativeCylindricalEndReferenceData`, `NativeCylindricalEndReferenceData.lean:57`); they carry no
     perturbation parameter, are not members of `OrdinaryStageFamily`, and the outgoing ends use a non-stage brane.
     `mixed-regularity`/`--base-stage` do not apply (§3). The manuscript route presupposes the end data were
     already chosen regular ("the structure already chosen for that end").
  3. The split transfer D2 is not in Lean (no product/split section chart in the cobordism frame).

### 6. Design observations (for the coordinator; nothing changed here)

* **Needs arrows.** `mixed-regularity` and `mixed-regularity--base-stage` are not used by any statement here.
  What the action needs instead is D1, "regular isolated-end data", which is a genuine upstream gap: either a
  regular-parameter selection for the aligned end references (interior-time perturbations supported away from the
  chords keep the common lower and prescribed upper slices and the end nondegeneracy; the cylinder must then be
  built over the selected references — `actualSharedData` and everything downstream are typed to the fixed Cayley
  references), or building the cylinder ends from the regular member of `mixed-regularity` (then the two current
  arrows become honest for the false ends; the outgoing-image end and the common-lower-structure construction,
  which uses one common Hamiltonian flow, need separate attention). A user/coordinator decision; recommend a new
  Open action with the exact statement `EndDataRegularity` (compiled) and that this action keep only the arrows
  it uses: `--admissible-perturbations`, `--all-strip-fredholm`, `--common-spectral-weight` (S1),
  `--whole-cylindrical-chords-finite` (strata), plus the new end-data action.
* **`AllStripsRegular` asks for every strip.** `cross-block-bubbles--positive-residual-chain-index` needs every
  level of a matched chain regular, including equal-end and stationary levels; it cannot be served by the provable
  part alone.
* **Selected member vs baseline.** Already recorded at `7699a20` as `--selected-comparison-endpoints`: `b* = 0` is
  not available from a residual-set argument.
* The statements are generic in the selection (any `MemberSelections`), so the bridge X5 must be chart-generic;
  this is what `LevelRegular` requires anyway (its chart is the selection's).
