# Independent referee: composition-recovery energy cut

## Provenance and verdict

Referee: `/root/simplification_referee_next`. Date: 2026-12-10. Audited source: `1d8a17ec916043f8c7684540c8d99a6339b47725`, branch `codex/native-proof-simplification-round2-20261210`, isolated checkout `/Users/n.ulyanov/.codex/worktrees/reconstruct-open-obligation-reduction-20261210/unit-vector-flows-lean`.

This is a fresh independent review of the root/chain-auditor composition-energy proposal, not acceptance of the new generic topology adapters discussed in my preceding report. I inspected the exact original blueprint contracts and underlying native-map definitions and wrote my own in-memory dependency check. No models or subagents were consulted; no builds, provisioning, cache copies, jobs, canonical edits, commits or pushes occurred. Only this own report is written.

**Verdict: ESTABLISHED as a contextual pruning of `continuation-homotopies--composition-total-energy` at its only consumer, `composition-collar`.** The original full energy limit follows there from already required extraction/energy/index producers and the retained physical jets. It does not require strengthening parameter-limit-energy to an arbitrary-sequence functional or adding a new analytic estimate.

This is not a Formalized promotion, a new combined Lean theorem, a claim that the retired action follows from only its former five inputs, or acceptance of any still-Open compactness/energy producer. Its consumer already retains the additional producers needed by this deduction.

**Keep `end-breaking-total-energy` unchanged.** Its autonomous moving-window capture is not supplied by this composition argument.

## Exact original contracts

The proposed retired action states:

“For every composition pair b, the H_τ-energies of g_(b,τ) converge to E(u1) + E(u2) as τ -> infinity (E the energies for K1 and K2).”

Its assumptions retain one selected A, the same opposite comparison members K1,K2, the relative family H_(τ,c*), complete chords and positive weight delta, and the same coherent composition correction C. The components are continuation strips with positions fixed by the two windows; they have no translation quotient. The original C supplies g_(b,τ) for every τ>=N. Its original evidence correctly warns that continuation energy has a curvature term and is not determined by the class.

Its only consumer `composition-collar` already needs:

- composition-native-continuity;
- composition-total-energy;
- composition-recovered-index;
- parameter-compactification.

The recovered-index action states:

“There is Nprime>=N such that for every composition pair b and every τ>=Nprime the fixed-τ state derivative at g_(b,τ) of the original continuation section of H_τ, at the weight delta, is invertible (Fredholm of index zero and surjective).”

The physical-jets action states:

“For every composition pair b, as τ -> infinity the translates of g_(b,τ) centred in the left and right windows of H_τ converge to u1 and to u2 in every physical chart derivative, uniformly on every compact subset of the closed strip mapped into the chart domain.”

The retained extraction contract `parameter-ordered-levels` explicitly applies to bounded-energy native H sequences with fixed full endpoints and fixed state index in {-1,0}. At infinite neck it retains “the two canonically recentered comparison-window levels,” as well as any nonstationary autonomous levels. Its assumptions require retaining the prescribed comparison-window levels EVEN WHEN THEIR MAPS ARE STATIONARY.

The retained low-index classification says that at infinite limiting neck a fixed-state-index-zero sequence has exactly a composition pair of native index-zero solutions of K1,K2 matched at a complete chord, without bubbles. The alternative unbroken and end-breaking cases have finite limiting neck.

The retained energy contract `parameter-limit-energy` says:

“Along the retained extraction subsequence of a fixed-state-index -1 or 0 H_tau sequence, after bubble exclusion, the source energies converge to the sum of the energies of its matched native levels, each measured for its own actual limit datum.”

Its assumptions retain the exact original extraction subsequence and selected levels through matching and class refinements, include infinite-neck comparison limits, and require vanishing remaining neck/tail energy. They expressly distinguish this conclusion from a common upper bound or unit-scale exhaustion.

These are precisely the contracts used below. No new global energy-convergence functional is postulated.

## Proof with every membership and threshold premise

Fix an arbitrary original tagged composition pair b=(u1,u2), with its prescribed intermediate complete chord z and original ordered outer chords x,y. Keep C, c*, delta and all original analytic data fixed.

Let L=E_K1(u1)+E_K2(u2). Work on the tail

`τ >= max(N, Nindex, 1, 0)`,

where N is C's original recovery threshold and Nindex is supplied by composition-recovered-index. Enlarging the start of this tail does not change the desired limit. No second correction or representative is selected.

For every τ on that tail:

1. composition-smooth-recovery gives the original restored compactified map g_(b,τ), its smoothness, actual H_τ boundary conditions, and the same complete outer chords x,y;
2. composition-physical-equation gives the original H_τ equation on the open strip;
3. composition-finite-energy gives integrability of its actual H_τ density, hence packages that map as a native ContinuationStrip of H_τ;
4. composition-recovered-index identifies the derivative of that same section/map at the original weight as invertible, in particular Fredholm of fixed-state index zero.

The first three are the exact fields of `ContinuationStrip` in `Floer/ContinuationCore.lean:75–87`; only its map is data, and the other fields are proofs. This is native membership, not a trial preglue or a different gauged solution.

The already required `parameter-fixed-index-energy` now supplies a uniform E0 for all these native strips with fixed x,y and state index zero, independently of τ. It is an ancestor of parameter-compactification. Finite energy alone would not have supplied this uniform bound; it is essential to retain that ancestor.

## Countersequence and SAME retained extraction

Suppose the full limit E_Hτ(g_(b,τ))->L fails. By the real metric definition of convergence there are epsilon>0 and arbitrarily large τ on the above tail such that

`epsilon <= abs(E_Hτ(g_(b,τ)) - L)`.

Choose a sequence τ_n at least n and at least the tail threshold, retaining this inequality for every n. Then τ_n->infinity, all source strips are native solutions with the same full endpoints and fixed-state index zero, and their energies are at most E0.

Apply the existing bounded-energy parameter extraction to THIS sequence. It yields a strict subsequence and selected levels, with the originally selected c*, full endpoints, data and relative parameter unchanged. Apply matching, concentration/bubble accounting, low-index classification and the permitted class refinements to those SAME witnesses. Any further subsequence restricts the already selected levels rather than replacing them.

The limiting neck is infinity because every subsequence of τ_n retains that limit. Therefore the retained classification forces exactly the two K1/K2 levels, of fixed-state index zero, with no bubbles or nonstationary autonomous levels. It cannot be the finite-neck unbroken case or a finite-neck end-breaking case. Stationary autonomous repetitions, if represented before dropping, have zero energy; the two prescribed K levels are retained regardless of whether their maps are stationary.

The proof has not invoked composition-collar, composition-coverage, parameter-boundary-topology, or a claim that physical jets alone give compactification convergence.

## Literal identification of the extracted window maps

Let v1,v2 be the two retained native K1/K2 limits. They are NOT translation classes.

The canonical comparison-window readings of the original recovery sequence converge by composition-physical-jets to the supplied u1,u2, and by the retained extraction to v1,v2. Restricting to the extraction subsequence preserves the former limits. At each finite source point away from any intermediate concentration set, uniqueness of limits in the actual metric target identifies the physical map values. After bubble exclusion and native completion/removal, continuity extends equality across any residual finite exceptional set and to both source boundary lines.

There is no arbitrary shift choice hidden here. `parameter-ordered-levels` explicitly retains the two canonically recentered comparison-window levels. `parameter-equation-passage` further spells out the bounded-offset convention: at infinite neck, bounded offsets give correspondingly translated selected K data, and the limit maps are recentered BY THE SAME OFFSETS before being called native K1/K2 strips.

If that latter presentation is used, write the offset as a_n->a. On compact source sets, the known canonical jet convergence gives the raw offset limit as u_j(s+a,t). Undoing exactly that retained offset returns u_j(s,t). This uses locally uniform convergence and continuity at moving points on a common compact set. It does not identify a translate as the same K solution: it restores the original K datum and its original prescribed source position. No quotient by translation is taken.

Agreement at every finite source position identifies the whole compactified square. The existing `compactStripMap_ext` at `Floer/CompactStripShift.lean:76–81` makes this exact using density of the finite strip coordinates in the compactified square. Thus

`v1.map = u1.map`, and `v2.map = u2.map`.

### Full chords and tagged multiplicity

Map equality is stronger than equality of evaluation endpoints. At every t in ChordInterval, evaluate the compactified-map equality at chordStart and chordFinish and use each native strip's atOutput/atInput fields. This identifies the ENTIRE input/output chord paths.

The exact helper already exists: `ContinuationLimitUniqueness.central_full_ends_eq`, `Unconditional/ContinuationLimitUniqueness/Central.lean:52–65`. The next theorem, `continuation_eq_of_map_eq:69–75`, identifies native strips after transporting their equal full ends; the remaining fields are proofs.

Consequently the extracted intermediate chord z' equals the original z as a full continuous chord (and as the HamiltonianChord subtype after extensionality). Both extracted components, in their original order, equal the supplied components after those dependent transports. The matched pair is the SAME tagged b. It is not replaced by the image of its maps or by an equivalence class under source translation.

If u1 and u2 happen to have equal physical maps, their K1/K2/window roles still remain separately tagged and their two energy terms are both retained. Other composition pairs with the same coefficient or an evaluation point are not identified. Stationary components are not dropped.

## Use of parameter-limit-energy and contradiction

Now apply parameter-limit-energy ONLY to its retained matched extraction and its permitted further restriction. Bubble exclusion gives exactly the two native limit levels. Their actual limit data, after the stipulated recentering, are the fixed K1 and K2. Hence the extracted source-energy subsequence converges to

`E_K1(v1)+E_K2(v2) = E_K1(u1)+E_K2(u2) = L`.

No energy identity based solely on a relative class is used. No equality of the entire original H_τ energies with a topological class is asserted. The already required parameter-limit-energy producer pays the missing-neck/tail energy and curvature-convergence work.

The original countersequence inequality persists along all strict subsequences. Convergence of this particular subsequence to L makes the difference smaller than epsilon eventually, a contradiction.

Thus the full original energy function tends to L as τ->infinity. This is the ordinary countersequence characterization of a real limit at infinity, not a broadened assumption that an arbitrary sequence with supplied local convergence has energy convergence. The same proof may equivalently be phrased by the every-subsequence/subsubsequence criterion; each subsubsequence still comes from the original extraction engine.

No finiteness of the set of composition pairs is required for this pointwise-in-b energy limit. If a later consumer wants one common threshold for finitely many pairs, take a finite maximum of the existing thresholds; no uniform convergence rate is claimed by this argument.

## Exact graph substitution and independent cycle check

Replace the sole edge

`composition-total-energy -> composition-collar`

by

`composition-physical-jets -> composition-collar`.

In full, the direct inputs of composition-collar become:

- composition-native-continuity;
- composition-physical-jets;
- composition-recovered-index;
- parameter-compactification.

The physical-jets action already retains smooth recovery, physical equation, finite energy and the same coherent corrections, so every former total-energy prerequisite survives. Parameter-compactification already retains the uniform fixed-index bound, extraction, matching, bubble exclusion, low-index classification, retained energy convergence and the same-data assumptions.

My independently written in-memory graph substitution verified:

- every resulting dependency id resolves;
- the graph is acyclic;
- the ONLY old ancestor of composition-collar removed is composition-total-energy itself;
- no new ancestor is introduced;
- none of parameter-compactification, parameter-convergence-topology, parameter-limit-energy or index-zero-boundary-classification depends on composition-collar or on composition-total-energy.

In particular the argument does not use a finished composition collar to obtain the compactness/energy input that constructs that collar.

The original retired record and references should be archived; no source or existing evidence is deleted or reclassified. Relative to the audited 146-Open source, this contextual cut can remove one Open action if root and the second referee accept it; all its geometric producers retain their existing statuses.

## Adapter and acceptance accounting

The required readbacks are:

1. native-strip construction from original smooth/equation/finite-energy conclusions;
2. the exact same-map/state-index-zero attachment from recovered-index;
3. retention and restriction of the chosen extraction/level witnesses;
4. uniqueness of the two canonical window readings, including undoing only their already selected bounded offsets;
5. compactified-map and FULL chord/strip extensionality;
6. the ordinary real countersequence argument.

These are direct applications of the stated retained producers, standard uniqueness/filter reasoning and existing native-map extensionality. They do not introduce a new native energy estimate, a new class conservation theorem, a new arbitrary-sequence energy functional, a compactification topology, a collar-extension theorem, a curvature/DCT calculation, a regular selection or a field/weight normalization. This is why the proposal differs from the previously unaccepted new generic weighted-parity adapters.

No fresh combined Lean theorem or compiler receipt is claimed here. The proof is a source/contract-level inlining into an existing Open consumer. The upstream extraction and parameter-limit-energy obligations remain Open and must ultimately be proved with their exact contracts.

## Why this does not discharge end-breaking total energy

The two K-window levels at infinite neck are prescribed, retained levels with canonical source positions. That property lets the existing physical jets identify them literally.

At an interior end breaking the nonstationary autonomous level is extracted using an autonomous moving centre, rather than one of those two forced K windows. To use the analogous argument one must identify the extraction centre/translation class with the recovery's prescribed moving window and retained phase representative, while retaining every level and proving the required captured-energy/readback statement. The current composition argument supplies none of that autonomous moving-window capture.

Therefore `end-breaking-total-energy` remains untouched. Equality of some autonomous limit class, or the existence of some positive-energy autonomous level, is not an adequate replacement.
