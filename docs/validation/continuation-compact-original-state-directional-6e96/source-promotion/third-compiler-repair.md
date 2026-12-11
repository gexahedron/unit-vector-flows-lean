# Compact third compiler repair: raw endpoint indices in the named-brane attachment

## Status and exact scope

This is an **authored, diagnostic-bound source repair**, awaiting independent root review and the actual complete five-root validation. It is not an independent review of the author's own change, a Lean compilation result, or an acceptance report. The native workspace was offline during preparation; all executed checks described here used immutable GitHub contents and JavaScript byte comparisons. No Lean, Lake, acceptance wrapper, or native AST check was invoked.

The production parent is `52c4ea172d9aab82de7ec55ddd614f9b74a1ea9c`, tree `6a3f080fbcefc83510d3d9cd4f54729bdd00067c`. This checkpoint adds only isolated research files. The proposed production change concerns exactly:

`JainFirst/Pairwise/NativeNamedBraneCompactOriginalStateDirectional.lean`

The preceding owner `NativeCompactPhysicalOriginalStateDirectional` is unchanged. Its successful incremental build is recorded by the new original diagnostic. The audit, parser, contribution manifest, workflows, budgets, imports, options, local instances and all other production sources are unchanged by this candidate.

| Item | Exact identity |
| --- | --- |
| Original named-brane source | 14,464 bytes; SHA256 `ec35c68962a10f9d266185e17aa946b9013eedfb0e764a2dee6bfd55af9aef60`; Git blob `94b0787e5f89f442d15417df0b9743cd5e1a5906` |
| Proposed named-brane source | 14,413 bytes; 253 LF; SHA256 `9e775c1c3840b4550079a1da633f5cdde57d4e512df5e8b57604ca3e1713edf7` |
| Successful preceding state-directional source | 19,019 bytes; SHA256 `444b0045a51b1c360618bc43be6d218d149f71cb24f043f31da3be45c1636826`; Git blob `fda3271006d9b7ad2fdd43759da2aee9aa240ad7` |
| Actual failed run | `48705478618`, attempt 1, job `149715426610` |
| Actual producer | `ee7bbf3ba968b9b198df337aa6e8dc204d0e1cea` |
| Original incremental diagnostic | 12,786 bytes; SHA256 `796d2f7ec60a2f34912a961afaedd5aafaf96cb60c7b7231ba95903abe60e5f8`; Git blob `c6a000a53ce0d2676337d0029848cd7713311d81` |

The complete old source, complete proposed source, complete exact original incremental log, literal substitutions, checks, and unified diff are included beside this note. Original archive contents, inherited inventories, full job logs and checker stdout are not included.

## What the actual compiler reported

The original incremental log reports successful builds of `NativeCompactPhysicalOriginalDirectional`, `NativeSelectedContinuationReadoutDirectionalConjugacy`, and `NativeCompactPhysicalOriginalStateDirectional`; the last took 148 seconds. It then reports the sole failed owner, `NativeNamedBraneCompactOriginalStateDirectional`, with one error at line 191, column 6.

The failing command is the existing:

```lean
rw [hLowRange,hHighRange,hLowBrane,hHighBrane] at hAttachment
```

Lean reports that the rewrite motive is not type correct. When it abstracts `range j₀` to a new set, the local rewrapped chord `input'` still has type `HamiltonianChord Pplus (range j₀) (range j₁)`, whereas the reconstructed subtype projection expects a chord indexed by the abstracted set. The printed proposition displays raw original paths after the earlier `dsimp`, but the error's application still contains the rewrapped subtype argument. This is the concrete dependency the repair addresses.

The final diagnostic also displays a tangent-space transparency note while checking that failed motive. The candidate does not treat that secondary note as evidence for changing manifold definitions, imports, transparency, or compiler limits. Its explicit change removes the dependent chord wrapper from the proposition on which the range rewrite operates.

No fresh replay or successful audit exists for this failed run. The three preceding incremental build successes are not promoted to contribution acceptance.

## The three exact source edits

The local proposition `hAttachment` is now declared using the original raw endpoints:

```lean
(fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) input.val output.val}
```

instead of `input'.val output'.val`. Its represented-map premise is declared as:

```lean
x' ∈ C'.tube.core → C'.tube.map x' = u.map →
```

instead of `u'.map`. Finally, the now-unneeded line

```lean
dsimp only [input',output',u'] at hAttachment
```

is removed.

The proof of this local proposition still calls the same already incrementally built theorem, with the same `input'`, `output'`, `u'`, spectral realizations, full end jets, geometry, original state, and surjectivity input. The subsequent four range/full-brane-record rewrites and final application `hAttachment g hx hMap hOnto` are unchanged.

These are three once-only literal substitution groups, all inside the first theorem's proof. Their simultaneous inverse recovers every original byte.

## Why this preserves the mathematical and type-level data

The pinned definition of `RetainedNativeChart` takes its last two arguments as raw continuous maps `C(ChordInterval, M)`. It does not require the Hamiltonian-chord subtype as an index. Its boundary supports and complete brane records are separate arguments. See the exact primary source [NativeSelectedContinuationRegularityData.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/52c4ea172d9aab82de7ec55ddd614f9b74a1ea9c/JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean), Git blob `e6ac72bb7723d640fb5fe5ea4841f2f9a5a6653d`, SHA256 `a890351859b165d005e9bb197bccbdf182eb96ca280d88a68dff553f7907d507`.

In the unchanged local construction, `input'` is explicitly `⟨input.val, ...⟩`, `output'` is explicitly `⟨output.val, ...⟩`, and `u'` explicitly has `map := u.map`. Thus their raw value projections reduce definitionally to the original data. No new equality premise or cast theorem is required to state `hAttachment` with those original values. The unchanged call to `exists_actualCompactOriginalState_directional_rightInverse` can consume the same local objects by those projection reductions.

Writing the proposition directly with the original projections matters for the later rewrite: the remaining range expressions occur in the intended boundary-set parameters of the universal chart type. The proposition no longer asks the rewrite tactic to rebuild the projection of a subtype whose membership predicate contains the very range being rewritten. This is the source-level rationale; the subsequent actual compiler run must confirm elaboration.

The full brane-record equalities `hLowBrane` and `hHighBrane` remain in use. The proof does not infer tangent-space equality from support equality. The existing named-brane construction is pinned in [NativeSelectedContinuationRegularityBranes.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/52c4ea172d9aab82de7ec55ddd614f9b74a1ea9c/JainFirst/Pairwise/NativeSelectedContinuationRegularityBranes.lean), blob `d880e5bd0a0ed298e8a3baba1a1e08c18873d633`, SHA256 `6b3d2326c35b99b446a2a444ab8b0e95aac94f69d10290386cc0ae27caa972e7`. Its range/subtype packaging remains unchanged here.

The actual theorem supplying the directional conclusion is the fixed [NativeCompactPhysicalOriginalStateDirectional.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/52c4ea172d9aab82de7ec55ddd614f9b74a1ea9c/JainFirst/Pairwise/NativeCompactPhysicalOriginalStateDirectional.lean), blob `fda3271006d9b7ad2fdd43759da2aee9aa240ad7`. Its full raw first-jet coefficient, original derivative, longitudinal slot, every slope in the original spectral window, Fredholm conclusion and right-inverse conclusion are unchanged.

In particular, this candidate neither chooses a new original chart/state nor replaces a selected regularity witness. It preserves the supplied `C,x`, original parameter and physical map, both full chords, complete named branes, original weight and gaps, actual nonzero Hamiltonian potential, full end-jet assumptions, and original surjectivity premise. The second public theorem still unpacks the same strong initial witness exactly once and returns all its original fields unchanged.

## Executed checks and their limits

The immutable parent source and exact original diagnostic were fetched in full, rehashed, and matched the above published identities. The four primary inputs in `PRIMARY-SOURCES.json` were also fetched in full at the exact parent commit and rehashed.

JavaScript checks established:

- Each of the three stated old text groups occurs exactly once.
- Replacing them produces the stated 14,413-byte candidate.
- Reversing all three edits recovers every byte of the 14,464-byte parent source.
- Both complete public theorem headers, including all assumptions and conclusions, are byte-identical.
- All bytes before the local `hAttachment` proposition are unchanged.
- The entire second public theorem and final namespace closure are unchanged.
- Imports, compiler options and instance declarations are unchanged.
- The successful state-directional predecessor source remains its exact original `444b0045...` bytes.

The public-header SHA256 fingerprints are recorded in `exact-edits-and-checks.json`; these are source text hashes, not claims about a newly elaborated environment. No predicted generated-declaration total is introduced. The existing exhaustive origin/body/closedness/safety/axiom audit must still inspect the actual new environment.

The candidate remains uncompiled. Independent root review should assess the explicit original-path annotation and unchanged proof call. If promoted, the next gate must validate all five selected roots with the existing fresh-build, source/control binding, full-contract, stored-body, origin and standard-axiom checks. The full sliced-inverse action remains Open.
