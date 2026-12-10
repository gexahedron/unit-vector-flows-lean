# External source refresh and adapter accounting

Reviewed 10 December 2026 against target 74df9e63a064544001f77276fa7ed9d31d4d10c4. Target pins: Lean 4.36.0; mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842; TauCeti aa3cfad1274c06cff25f2b58848498b3c3f68d0f.

The preceding abd9, 2653 and 308c external-reuse reviews were consulted before this refresh. Existing NewtonResidual, TransitionCocycle, Fredholm and parity reuse receives no second credit. This is a targeted source/signature review, not an exhaustive audit of every Lean repository.

## DeepMind formal-papers

Inspected google-deepmind/formal-papers at 7308d778fb017668cbed66cd6ebb2cd693f6d181. The comparison with the previously reviewed 4573418837ba257bb7b870b5536c64527b803642 contains three commits and seven changed files: KernelCheck.lean, formalization_yaml.py, pre_commit.py, reverse_cone_ci.py and three Python tests. It changes no Floer/Jain theorem. The previously noted UnitVectorFlow conjecture assumption and original gluing interface mismatches are unchanged. Existing small Newton/transition ports remain accepted; verified new saving from this refresh is zero.

Source comparison:
https://github.com/google-deepmind/formal-papers/compare/4573418837ba257bb7b870b5536c64527b803642...7308d778fb017668cbed66cd6ebb2cd693f6d181

A proposed new import still requires the exact theorem signature and recursive axiom audit; a Megatheorem can introduce private axioms. This is not a blanket claim about every external theorem.

## New TauCeti regular-component gluing

Snapshot ab85a4ebb68c5064fc36fb0d5fa496cf5641f43f uses Lean 4.37.0-rc1. Relevant new commit 35d56e7009dbd21e953e9b00ae56106bf14394ce glues a continuation cylinder into an end of a regular pair of pants. The full source and proof were inspected:

https://github.com/TauCetiProject/TauCeti/blob/ab85a4ebb68c5064fc36fb0d5fa496cf5641f43f/TauCeti/Geometry/Symplectic/Floer/PairOfPants/Continuation/Pregluing/Gluing.lean

The declaration TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_continuationNecks_preglueEnd_of_regular concerns a thrice-punctured sphere and a periodic continuation cylinder in a finite-dimensional symplectic vector space. Its inputs include C1 exponential tails, uniform coefficient/derivative and Lipschitz bounds, finite p>2, and right inverses for the ORIGINAL component operators. It derives uniformly bounded preglue inverses and an actual smooth solution with exponential pointwise closeness. It would be inaccurate to dismiss this new theorem as merely assuming the desired preglue inverse family.

The unpaid adapters are substantial: original Lagrangian-boundary strips versus periodic punctured surfaces; positive weighted W1,4 sources and exact measures; the original manifold tube and nonzero offset; the same moving boundary, selected correction, full chords, class, index and energy; original moduli-space topology and converse coverage. None follows from that theorem's statement. These adapters overlap the present difficult producers. A broad upgrade would also change Lean 4.36 to 4.37-rc1. No port/build/recursive-axiom audit is claimed, and no new action retirement is credited. The component-inverse construction is a useful proof reference.

The full TauCeti comparison returned a capped 300-file list; no absence-of-changes conclusion was drawn from the truncation.

## One-dimensional manifold classification

Inspected Deicyde/atlas-lean at 035e1808ca0c8983682b74153a02628d616d77ce, Lean 4.35.0:

https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/Geometry/Manifold/OneDimensional.lean

MathlibExt.Geometry.Manifold.OneDimensionalWanted.connected_boundaryless_one_manifold_classification assumes a real one-dimensional ChartedSpace, smooth IsManifold, T2, Connected and SecondCountable. It proves a diffeomorphism to a circle or real line by an actual Riemannian unit-speed argument.

The project's accepted local-real openness/parity tools require less structure. Supplying a coherent smooth atlas would add work. Classification alone also does not retain the SAME recovery image or a cofinal readback to the original physical neck. Those are needed by the proper-ray application. No new saving or copied code is claimed.

## Compatible reuse that does reduce work

The actual deductions in this change come from checking generality of already accepted project results: the nonzero-offset classical-equation theorem is generic before PairData is introduced; native zero readback works for arbitrary original K; moving-boundary regularity accepts any smooth clock; the longitudinal L2 transfer imposes no fixed 0/1 cut; the actual H family has the original s-independent complex structure; and full-native image-local real charts give curve openness without a fixed-parameter inverse.

Each corresponding original producer remains explicit. End-breaking energy still needs the actual sigma-dependent centre tails. Fixed-K compactification and compact-Q index identifications are not discharged by analogous coefficient-space theorems.

## Paper conventions

The primary literature consulted includes Biran–Cornea, Lagrangian Cobordism I (https://arxiv.org/abs/1109.4984); Oh's Floer cohomology paper and minimal-Maslov-two addendum (https://doi.org/10.1002/cpa.3160460702 and https://doi.org/10.1002/cpa.3160481104); and Wehrheim's trajectory-space compactification and gluing paper (https://arxiv.org/abs/1205.0713).

Use standard terms: finite energy, compactification, broken strip, gluing map, collar, fixed-parameter Fredholm index, and full asymptotic chord. Implementation words such as native, retained and readback belong in formalization notes unless explicitly defined in the paper. Distinguish the fixed-parameter derivative from the joint parameterized derivative. Call d a strip-count operator until d²=0 is established; state ker(d) ⊆ range(d) explicitly rather than calling an unproved complex acyclic.

The energy argument is square integrability of the longitudinal derivative plus a quadratic density bound on the compact image. Numerical index identities alone do not prove compactness or finiteness; extraction, no-bubble arguments and convergence remain visible. A comparison from hypothetical Morse spaces to these Floer spaces is extra geometry, so classical Morse proofs guide exposition without removing those obligations.

No external dependency or toolchain upgrade is introduced by this change. External refresh itself contributes zero new retirements. Only the separately reviewed exact deductions and active-graph migration receive reduction credit.

## Further redesign tested: a common ordinary and cylindrical choice

A source audit of the actual OrdinaryStageFamily, EndFamily, false/image end constructions and nativeCylindricalFinalFrame_common_lower rejected a direct identification P(s)=Q(p*)(s,false).

First, the protected ordinary base is the literal vertex product of the selected local datum, and the disjoint final stage has zero Hamiltonian. EndFamily.sameHamiltonian instead fixes every end to one common generic sphere-height Hamiltonian. Being small does not identify these distinct Hamiltonians. False ends at intermediate height stages have useful partial compatibility, but retaining the protected branches leaves the base comparison required.

Second, global transport by the actual sphere-end map also moves the lower vertex brane. The true-end problem fixes that lower brane and moves only the upper brane. A time-dependent transport with those boundary values adds a Hamiltonian term, violating the current EndFamily.sameHamiltonian constraint. The common flow is used downstream to identify lower structures; it is not dispensable bookkeeping.

Third, the prescribed coefficient dictionary has dense range, not a theorem that every independently prescribed stage datum lies exactly in its image. The end regularity theorem intersects residual sets in the existing common Hilbert parameter; it does not force that residual set to meet an additionally constrained diagonal family. A replacement family needs its own original universal-direction realization, permitted support, frozen chord/collar, and weight-order proof. It also still needs the same chosen ordinary versus realized end-chart derivative, index and quotient identification.

The prospective cost is a new coupled-family construction, protected-base/common-flow compatibility or a replacement initial nontriviality argument, and original chart/index/count transport. These overlap existing hard obligations; no entire Open action was shown to disappear. The ordinary and cylindrical choices therefore remain unchanged.

Primary source snapshot: https://github.com/gexahedron/unit-vector-flows-lean/tree/74df9e63a064544001f77276fa7ed9d31d4d10c4 . Exact sources include JainFirst/Unconditional/OrdinaryStage/Interfaces.lean, JainFirst/Unconditional/CylindricalEndData/Interfaces.lean, Construction.lean and Members.lean, and JainFirst/Pairwise/NativeCylindricalEndReferenceData.lean. The earlier blueprint/evidence/cylindrical-end-regularity-decision.md independently records the protected-base and outgoing-brane distinctions.
