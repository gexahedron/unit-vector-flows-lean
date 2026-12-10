# Same-state energy consumer: source review

Status: **source/API review passed; compiler and exhaustive-audit acceptance pending**.
The blueprint action remains Open at this checkpoint.

## Exact candidate

- Action: `continuation-maps--breaking-energy-convergence`.
- Parent proof revision: `cb8cd8c8ff04341417b525e2ba20ead0a77850ad`.
- New source: `JainFirst/Unconditional/ContinuationEnergyConvergence/Consumer.lean`.
- Git blob: `3c9ca967675187dc6e137192e8d75b0969d98b55`.
- SHA256: `fb38e75a773b46d44005d2947e2f2ecbe6c7503adfecbbf8e719e5773768af84`.
- Existing nineteen implementation sources and their theorem statements are unchanged by this adapter.

The source author prepared the adapter after reviewing the original action and the actual
smooth-recovery and finite-energy consumers. The independent coordination reviewer and
the root integrator read the exact immutable source and checked the called interfaces.
Neither review substitutes for the pending Lean check.

## Constructed inputs and exact remaining premise

The existing family energy theorem accepted smooth-recovery, physical-equation and
finite-energy witnesses for each original correction state. The new adapter constructs
two of these witnesses internally:

1. `FamilySmoothRecovery.recover_coherent_states` applies the supplied universal
   smooth-recovery theorem to the exact original regional zeros.
2. The supplied universal finite-energy theorem applies to that same map, its
   constructed smoothness proof, and its original pointwise equation.

The paper consumer obtains these universal theorems from
`ContinuationSmoothRecovery.paperSmoothRecovery` and
`ContinuationFiniteEnergy.paperFiniteEnergy`, both applied to the arbitrary supplied
retained frame family `T`. It uses the existing
`ContinuationEnergyConvergence.paperEnergyConvergence` on that same `T`.

The physical continuation equation remains an explicit premise for every original
state and every point of the open strip. No equation is inferred merely from the name
of the completed section. The corresponding action
`continuation-maps--breaking-physical-equation` is owned by issue #144 / PR #146,
and this contribution does not duplicate it.

## Same witnesses and complete quantifiers

Both signs retain the original `N`, proof `T.start ≤ N`, positive decay rate, constant,
state function, full tube-region membership, zero equation and exponential norm bound.
The maps in every input and conclusion are literally
`(T.frames R (hN.trans hR)).tube.map (state R hR)`.

The existential conclusions introduce only proofs of `RecoveredMap` and
`IntegrableOn` for those fixed maps. `RecoveredMap` is a proposition about the given
map, and `nativeRecovery` sets its map field to that given map. A native recovery
formed with different proofs about the same map therefore has definitionally the
same map and energy. No new correction, geometric datum, endpoint, frame, phase,
weight or threshold is chosen.

The conclusion remains a limit on the entire real neck tail `Ici N`, at the filter
induced by the real `atTop` filter. It is not merely a selected subsequential limit.

The compact and moving predicates preserve all allowed breaking pairs and both signs.
The paper match covers the original nine constructors one for one: ordinary,
compactPhysical, compactFinal, ordinaryToIncoming, incomingToOrdinary, selectedCompact,
ordinaryToSelectedIncoming, selectedIncomingToOrdinary, selectedMoving. Each compact
branch uses exactly `T b`; the moving branch uses exactly `T c` and retains its
original direction.

## Expanded checking inventory

The new source adds five definitions and five theorems:

| Definition | Consumer theorem |
| --- | --- |
| `NegativeFamilyEnergyConvergenceFromEquation` | `negativeFamilyEnergyConvergence_from_equation` |
| `PositiveFamilyEnergyConvergenceFromEquation` | `positiveFamilyEnergyConvergence_from_equation` |
| `CompactEnergyConvergenceFromEquation` | `compactEnergyConvergence_from_equation` |
| `MovingEnergyConvergenceFromEquation` | `movingEnergyConvergence_from_equation` |
| `PaperEnergyConvergenceFromEquation` | `paperEnergyConvergence_from_equation` |

The contribution manifest and owned audit now require twenty implementation origins,
ninety-one public heads (seventy-three theorems and eighteen definitions), eighteen
complete definition-body dumps, and twenty-one fresh roots including Audit.
The dynamic audit still enumerates every actual originating declaration, including
private/generated declarations, and recursively permits only `propext`,
`Classical.choice` and `Quot.sound`.

The scoped helper changes only its exact owned-root inventory and source fingerprints.
The workflow, pinned compiler/dependencies, common build gates, strict fresh checks,
warning policy and audit logic remain unchanged.

## Dependency and manuscript boundary

Source review identifies the genuine application inputs as the original coherent
correction family and its same-state physical-equation supplier. The direct analytic
argument does not need physical-jet convergence, coherent class addition, the
whole-strip class-area identity or Hamiltonian end-limit integration. Any blueprint
dependency reduction remains conditional on complete proof/evidence acceptance and
a separately reviewed target-only metadata change. No prerequisite or status is
changed at this source checkpoint.

The manuscript distinguishes its enlarged coefficient label from its genuine
Lagrangian boundary with the planar collar. This review found no manuscript
inference treating the enlarged label as Lagrangian, and no manuscript statement
has been corrected. The documented limitation concerns use of the existing native
class-area interface for the full moving-boundary contract.
