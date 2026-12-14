# The first manuscript’s proof of Jain’s conjecture

[Grouped blueprint](https://gexahedron.github.io/jain/index_v1.html) · [Dependency tree](https://gexahedron.github.io/jain/dependency-tree_v1.html) · [Manuscript](../paper/v1_main/s2_flows_bridgeless_graphs.pdf) · [v1.5](README_v1_5.md) · [v2](https://gexahedron.github.io/jain/)

The [Lean proof of the graph theorem](../JainFirst/Unconditional/FinalTheorem/Main.lean) is complete. The first manuscript reaches it through a more general intersection theorem for weighted Lagrangians in products of spheres. **200 of the 408 actions in that argument remain unfinished.** The count measures statements and constructions. A gluing theorem and a short specialization each count once.

| Proof area | Formalized | Open | Conditional | Unfinished |
| --- | ---: | ---: | ---: | ---: |
| [Graph and weights](https://gexahedron.github.io/jain/index_v1.html#area=graph) | 22 | 0 | 0 | 0 |
| [Twisted Floer theory](https://gexahedron.github.io/jain/index_v1.html#area=twist) | 13 | 25 | 0 | 25 |
| [Polygon counts](https://gexahedron.github.io/jain/index_v1.html#area=polygons) | 7 | 30 | 4 | 34 |
| [Matrix factorizations](https://gexahedron.github.io/jain/index_v1.html#area=factorizations) | 16 | 0 | 0 | 0 |
| [Clifford torus](https://gexahedron.github.io/jain/index_v1.html#area=torus) | 31 | 11 | 1 | 12 |
| [Split-generation](https://gexahedron.github.io/jain/index_v1.html#area=generation) | 1 | 28 | 6 | 34 |
| [Mirror functor](https://gexahedron.github.io/jain/index_v1.html#area=mirror) | 4 | 19 | 9 | 28 |
| [Pearls and PSS](https://gexahedron.github.io/jain/index_v1.html#area=pearls) | 10 | 28 | 2 | 30 |
| [Triangle geometry](https://gexahedron.github.io/jain/index_v1.html#area=triangle) | 30 | 0 | 0 | 0 |
| [Local Floer groups](https://gexahedron.github.io/jain/index_v1.html#area=local) | 36 | 11 | 6 | 17 |
| [Graph branes](https://gexahedron.github.io/jain/index_v1.html#area=branes) | 25 | 3 | 0 | 3 |
| [Product and conclusion](https://gexahedron.github.io/jain/index_v1.html#area=theorem) | 13 | 13 | 4 | 17 |
| **Total** | **208** | **168** | **32** | **200** |

Select a status in the v1 header to list its actions by area. An [Open action](https://gexahedron.github.io/jain/index_v1.html#status=open) needs a Lean proof at the stated scope. For a [Conditional action](https://gexahedron.github.io/jain/index_v1.html#status=conditional), Lean provides the implication and the node lists its outstanding premises. [Formalized](https://gexahedron.github.io/jain/index_v1.html#status=proved) applies to the precise statement shown. A result about a chosen family of curves still needs a construction of that family if the application requires it.

## Where to start

[Eleven Open actions have all their inputs formalized](https://gexahedron.github.io/jain/index_v1.html#status=inputs-formalized). They have bold outlines and are included in the 168 Open actions. Each link below opens the relevant statement, its manuscript passage and available Lean evidence.

- For general Floer theory, [exclude Chern-one spheres](https://gexahedron.github.io/jain/index_v1.html#twist-chern), [evaluate the Maslov index of a factor sphere](https://gexahedron.github.io/jain/index_v1.html#twist-maslov) and [choose transverse chord data](https://gexahedron.github.io/jain/index_v1.html#twist-chord-select).
- For the Clifford torus, prove [immersion](https://gexahedron.github.io/jain/index_v1.html#mirror-immersion) and [isotropy](https://gexahedron.github.io/jain/index_v1.html#mirror-isotropic) for arbitrary numbers of factors, and [construct the universal local system](https://gexahedron.github.io/jain/index_v1.html#mirror-system). [Twisted quantum multiplication](https://gexahedron.github.io/jain/index_v1.html#mirror-quantum) starts the split-generation argument.
- For the local calculations, prove finiteness of the [unary](https://gexahedron.github.io/jain/index_v1.html#pearl-curves) and [binary](https://gexahedron.github.io/jain/index_v1.html#pearl-binary) pearl counts under the stated regularity hypotheses. [Realizing regular unary data on the triangle](https://gexahedron.github.io/jain/index_v1.html#local-triangle-unary-regular) is a separate task.
- For the graph application, [regroup the same twisting class by edges](https://gexahedron.github.io/jain/index_v1.html#product-edge-class).

## What the proof still needs

1. **Construct the twisted Floer operations.** Prove regularity, compactness and gluing for strips and polygons with the same perturbations and weights. Identify the boundary contributions giving the differential square, higher identities and units.
2. **Prove the general intersection result.** Establish the twisted closed–open comparison and the Cardy identity for [split-generation](https://gexahedron.github.io/jain/index_v1.html#mirror-generation). Construct the localized mirror functor and [prove it fully faithful](https://gexahedron.github.io/jain/index_v1.html#mirror-faithful). The [non-orthogonality lemma](https://gexahedron.github.io/jain/index_v1.html#mf-nonorthogonal) already supplies the algebraic step. Applying it to the actual mirror objects gives [nonzero mixed Floer cohomology](https://gexahedron.github.io/jain/index_v1.html#mirror-mixed-nonzero) and then [intersection](https://gexahedron.github.io/jain/index_v1.html#mirror-intersection).
3. **Supply the graph objects.** Use the [weighted Piunikhin–Salamon–Schwarz comparison](https://gexahedron.github.io/jain/index_v1.html#twist-pearl) to turn the local counts into nonzero self-Floer groups for the triangle and antidiagonal. Prove the split product formula with the selected lifts, and transport both groups to the data used in [the graph intersection](https://gexahedron.github.io/jain/index_v1.html#product-intersection). The [last deduction](https://gexahedron.github.io/jain/index_v1.html#graph-main) then recovers the unit flow.

## Scope and evidence

The graph contains exactly the prerequisites selected for Theorem 1.1 in §§1–5. It tracks all seven numbered results used there. For Theorem 3.1 it follows mixed nonvanishing through intersection. Hamiltonian nondisplaceability, the separate consequences in §6 and the conjecture in §7 lie outside this proof. Where nonvanishing suffices, the graph omits stronger rank calculations. It uses existing Lean arguments for shared steps, including the finite-field construction of a nowhere-zero flow by avoiding forbidden scalars.

The [evidence record](evidence_v1.json) records the source revision, file digests and reviewed statements. This is a source review using existing Lean declarations and audits. Building the blueprint does not run Lean or perform a fresh axiom audit. A link on an Open action may show a definition, a special case or a missing hypothesis.

## Maintaining the diagrams

Run `python3 blueprint/build.py` from the repository root for all three editions, or `python3 blueprint/build.py --v1` for v1 alone. Both reuse frozen positions. Run `python3 -m unittest discover -s blueprint -p 'test_*.py'` to test the viewers and the proof data.

Maintain the [action registry](milestones_v1.json), [reading locations](math-references_v1.json) and evidence together. The [visual panels](layout_areas_v1.json) and the two layout locks are separate. The [grouped](layout-audit_v1.json) and [tree](tree-layout-audit_v1.json) audits check the same arrows. For an explicitly requested visual change only, use `--v1 --relayout 'request'` and add `--routes-only` for arrows alone.
