# Independent referee report — provenance

- Referee: internal source-audit agent `/root/simplification_referee_next`.
- Audited checkout: `/Users/n.ulyanov/.codex/worktrees/reconstruct-open-obligation-reduction-20261210/unit-vector-flows-lean`.
- Audited source commit: `b8a70fa9593ce6608692b0c32701b776537c02a9`.
- Date: 2026-12-10.
- Method: independent mathematical reasoning and read-only source, evidence-inventory and dependency-graph inspection; no author checker scripts reused.
- Constraints observed during review: no builds, build copies, external-model consultations, additional agents, commits, pushes or canonical-file edits.
- Persistence: the report below is the final report previously delivered to the parent, reproduced verbatim. This provenance header is the only addition. The parent subsequently instructed that only the four established cuts be integrated and that coefficient-label promotion remain on hold.

---

Audited source at `b8a70fa9593ce6608692b0c32701b776537c02a9`. **Cuts 1, 3, 4 and 5 are ESTABLISHED mathematical reductions. Item 2 has complete source mathematics but a GAP in qualification for promotion. The optional sixth cut depends on an explicit chart-neighborhood readback.** I found no mathematical counterexample to the four established reductions.

No files changed, builds run, agents spawned, or external models contacted.

### 1. Disc nonstationarity — ESTABLISHED

Use precisely the threshold already supplied by `collar-coverage--disc-class-addition`.

For an ordinary face, compare the same recovered strip with its stationary strip. `MixedStageSelectedEnergyDegree.lean:354` computes the energy difference using their original class difference. `NativeSelectedStageEnergyDegree.lean:37` identifies its determinant Maslov number with twice the same degree sum, and `DiscFaceIndex/ClassIndexTwo.lean:78/88` gives Maslov two on either face. The stationary energy is zero. Thus the recovered energy is `2π`.

These algebraic and energy statements do not impose `s ≠ ∅`; `OrderedLevels/Nondegenerate.lean:91` includes the base stage. Do not use the narrower selected-section index theorems at `ClassIndexTwo:100/118` as the base-stage justification.

For the local trine datum, `SmoothingTrineIndex.lean:104/114` directly gives the same energy from the supplied face class.

Finally, `ChargedEndpointExtraction.lean:80` proves positive energy implies `Strip.Nonstationary` for the original Hamiltonian strip. This requires no gauge, new normalization, selector, or smaller threshold.

**Rewire:** the sole consumer, `collar-coverage--disc-injectivity`, replaces its nonstationarity dependency with `collar-coverage--disc-class-addition`. Its statement should reference that threshold and explicitly construct the nonstationary subtype by the pointwise argument.

**Adapter cost:** one pointwise energy/nonstationarity readback; zero new analytic estimates or geometric constructions. Disc scale injectivity remains Open.

### 2. Moving coefficient labels — mathematics ESTABLISHED; promotion GAP

The current source supplies the full geometric assertion:

- `Geometry.lean:76` proves containment for **every** planar profile.
- `Geometry:106` covers every finite-neck track, both directions.
- `Geometry:116` identifies the exact installed common labels and original upper support.
- `NativeView.lean:44` retains the literal map, equation, full ends and finite-energy proof.
- `NativeView:70/171` identifies its signed class in those labels.
- `NativeView:99` supplies closed-label preservation for actual profile limits.

Crucially, `relativeStripCoefficientView` at `NativeView:121` is generic in `A : ContinuationData Form`. Instantiate it with the actual `translatedData … T c`, where `c : Λ × Λ`. No identification with the obsolete `Paper.retainedH_coefficientView`/`selectedData` wrapper is needed.

**Qualification gap:** the accepted evidence does not exhaustively audit these implementation origins.

The autonomous-weight final original-contract review manually reviews and hash-binds `Geometry` and `NativeView`; their current bytes match. But its exhaustive audit lists exactly seven autonomous-weight origins. The accepted class-constancy packet, source `0318bed0`, run `48230401036`, lists exactly nine constancy origins. Neither includes `ContinuationMovingCoefficientLabels.Geometry` or `NativeView`. Searching current `*Audit.lean` files found no exhaustive origin inventory for these modules.

Imported compiler lineage and recursive audits of used proofs support reuse, but they do not establish exhaustive coverage of every originating declaration in the modules newly claimed for this action. Both accepted reviews expressly leave the broader moving-track action Open.

**Rewire/promotion:** retain the existing action’s precise scope and prerequisites; bind it to `Geometry` and `NativeView`, with the actual two-parameter `translatedData` specialization recorded. Do not cite the older `Paper` H wrapper as that specialization.

**Adapter cost:** a definition-level specialization and same-map/class readback; no new geometry. Under the stated exhaustive-origin acceptance policy, promotion still needs qualification of those two origins and any added consumer. I do **not** approve a metadata-only Formalized promotion on the presently inspected evidence.

### 3. Parameter index — ESTABLISHED

`Compact.lean:311` and `Moving.lean:315` compute the index of the **same section**, holding its original Hilbert perturbation fixed:

\[
\operatorname{ind}D_{(x,T)}\Psi=\operatorname{ind}L+1.
\]

`Compact:203` and `Moving:206` identify `L` with that section’s literal native state operator. The moving theorem retains the pair of relative Hilbert parameters, original weight, boundary planes and completion. The accepted relative-section packet explicitly inventories these heads and their origins; current source hashes match its expected sources.

There is no need to prove a new geometric index theorem here. Keep `cylindrical-comparison--actual-index-attachment` Open.

**Fredholm caution:** the currently Formalized `continuation-analysis--fredholm` states a result for `K_b`, not arbitrary `H_{T,c}`. It cannot provide the homotopy theorem’s `hL`. Keep `parameter-fredholm` Open. Either expose its exact state-Fredholm input or derive it from its actual total derivative: the inclusion `E → E × ℝ` is Fredholm, and composing it with the actual total derivative gives the same `L`. This is a finite-dimensional algebraic adapter.

**Face caution:** the ambient half-space tangent at `T=0` still includes the real neck direction; restricting to the identity face fixes `T` and adds zero dimensions. At composition infinity, use the retained component-face tangent data, not an invented operator `H_∞`.

**Rewire:** replace every `parameter-index` edge by `parameter-fredholm` and `actual-index-attachment`, preserving parameter-sections transitively. The eight direct consumers are:

`index-minus-one-single-level`, `homotopy-count-finiteness`, `index-zero-boundary-classification`, `end-breaking-recovered-index`, `end-breaking-local-fullness`, `parameter-boundary-topology`, `bubble-negative-index`, and `composition-collar`.

**Adapter cost:** exact derivative/block readback, possibly the finite-dimensional restriction just described, and face-dimension bookkeeping. No new PDE estimate, norm or selection.

### 4. End-breaking recovered index — ESTABLISHED

The active chain-index statement is pointwise for **any actual homotopy solution** and a matched chain. It expressly permits the homotopy level of that chain to have another parameter value. Consequently it applies to the actual recovered `g_{e,R}` at `τ_{e,R}` and the retained chain containing `w` at `τ₀` and `v`.

After the same correction family’s class-addition threshold,

\[
[g_{e,R}]=[w]+[v],
\]

so the chain-index identity gives

\[
\operatorname{ind}g_{e,R}-(-1+1)=\mu(0)=0.
\]

This uses the original fixed-parameter state indices at `δ`, not a state-plus-parameter index. Both attachment orders are covered while retaining the tagged configuration and original full matched chords.

The class-addition conclusion is per collar/configuration. Obtain the common `N′ ≥ N` by taking a maximum over the **retained finite tagged carrier**, justified by homotopy-count-finiteness, finite complete endpoints and the endpoint index-one carriers. Handle an empty carrier vacuously.

I independently searched the dependency graph: neither parameter-class-addition nor parameter-chain-index-identity has a path back to recovered-index. No cycle arises from this replacement. Class addition must apply to the existing correction maps before full collar acceptance; its listed prerequisites support that reading.

**Rewire:** the sole direct consumer, `end-breaking-local-fullness`, receives:

- `parameter-chain-index-identity`;
- `capped-weights--continuation-parameter-class-addition`;
- the retained finite-carrier justification (`homotopy-count-finiteness`, `end-blocks`);
- the original operator attachment/Fredholm prerequisites.

The old coherent-correction, inverse and smooth-recovery inputs remain transitively available.

**Adapter cost:** native-strip assembly from smooth recovery/equation/finite energy, one chain-index substitution, and finite-threshold maximization. No new collar, index-gluing estimate, or subsequence argument. Class addition and the chain identity remain Open producers.

### 5. Parameter gluing assembly — ESTABLISHED

The parent action adds no independent construction once these exact actions remain:

- `identity-collar`;
- `composition-collar`;
- `composition-coverage`.

Identity-collar already supplies its neighborhood homeomorphism. Composition-collar supplies the retained embedded recovery ray and extension at infinity; composition-coverage supplies neighborhood coverage. Their tagged disjoint-sum assembly proves the parent statement.

Do not collapse composition pairs sharing the same map or coefficient. The index-zero boundary-classification and separate end-breaking collars/coverage remain necessary for the downstream compactification.

**Rewire:** replace `parameter-gluing` in both `parameter-boundary-topology` and `weighted-boundary` by those three actions. Update the topology statement’s reference to the parent accordingly.

I checked that every old prerequisite of parameter-gluing survives transitively through this replacement.

**Adapter cost:** case elimination and composition of the existing collar attachments. Neither collar construction becomes Formalized.

### 6. Optional parameter chart cover — conditional ESTABLISHED; neighborhood gate remains

The countability argument is valid on the actual native-zero carrier, with its topology induced from

\[
\mathbb R\times(\Lambda\times\Lambda)\times C(\text{ChordInterval}^2,\mathrm{Target}).
\]

The pinned mathlib instance requires the source to be second countable and locally compact—both hold for the actual square—and a second-countable target. `secondCountableTopology_hilbertParameters` supplies the original Hilbert factors. Products, subtypes and the finite stage/end unions preserve second countability. Apply `TopologicalSpace.countable_cover_nhds` to the **native images of the same joint charts**, restricted to `τ>0`.

The gate is substantive: these images must be neighborhoods in that same native subtype topology. Setwise zero correspondence, or separability of individual chart domains, is insufficient.

The existing native-local-zeros contract says to restrict its family-preserving charts to `H_(τ,c)` when parameter-sections is constructed. Its source homeomorphism theorems explicitly output open ambient native neighborhoods (`Homeomorph:77–82`, `MovingActual:121–128`). This supports the required interpretation, but the parameter-sections statement alone only says “jointly smooth.”

**Decision:** accept deletion only with an explicit readback that parameter-sections already owns these jointly open native neighborhoods and their parameter/map-preserving homeomorphisms. Otherwise leave this candidate pending; do not silently strengthen the producer.

**Rewire if that gate is satisfied:** replace the chart-cover edge in `parameter-regularity` by its existing parameter-sections/native-local-zeros and finite-end prerequisites, and record the countable-subcover argument.

**Adapter cost:** second-countability instances for the literal carrier and retained state spaces, neighborhood transport, countable-subcover indexing, and finite-union bookkeeping. PR208’s unaccepted source supplies no current compiler acceptance.
