# Independent compiler repair review: moving bubble-free escaping binder

Review status: exact source delta and mathematical contract accepted. A subsequent compiler run is still required.

## Bound sources

- Failed source: `JainFirst/Unconditional/ContinuationLevelClass/MovingBubbleFreeClassReadout.lean`, blob `88c90085f78a86285f74f96e85fc0894983ec5f3`, in source commit `91a17ede16100ea41d8fa54cfe7dfef8a3c06fcf`.
- Proposed replacement: blob `8b47d94efbf3e869c09615859902142d07f941b1`.
- Consumer contract checked against `ConfinedBubbleFreeMatchedClass.lean`, blob `fa9996cff5d7edf21fd625338cf46b7d80ebb1ff`.
- Reported compiler evidence: manual run `48553176861`, job `149175311776`; the unbound `positive` and swapped existential/ray goals were reported from this failed source.

## Exact change

A mechanical string replacement verified the entire old file becomes the proposed new file by just these two operations:

1. Replace the deferred argument `(fun positive ↦ ?_)` with `(fun positive ↦ by ...)`, placing the same escaping extraction proof inside this lambda.
2. Remove that same proof from its old outer bullet.

The two exact endpoint-ray bullets remain in their original false/true order. Every public declaration, assumption, return proposition, import and axiom guard is unchanged. The extraction proof itself is unchanged apart from indentation and its binder attachment.

## Expected consumer type and producer match

After compactness of the end targets, the confined theorem expects `hEsc`: for each Boolean end, a positive concentration threshold that works for every original bounded-energy strip sequence and every shift escaping toward that end, returning a strict selector, a finite concentration set, the original shifted-map lower mass bounds, and the corresponding `NativeEscapingLimit`.

The inspected `retained_cylindrical_escaping_limits` provides a positive cap and the same conclusion for each positive threshold at most that cap. The proof chooses the cap itself, passing its positivity and reflexive upper bound. Its returned strip-location and cardinality bounds are discarded; the strict selector, original concentration inequality and exact native escaping limit are retained. The continuation datum, moving trace, full endpoint labels and compact target are unchanged.

The next two consumer arguments are explicitly `Iic 0 ⊆ exactEndpointLocus ...` and `Ici 1 ⊆ exactEndpointLocus ...`. The false and true instances of `selected_cylindrical_exact_endpoint_ray` give precisely these propositions. Once the escaping proof is attached within the lambda, only those two endpoint goals remain at the outer bullet scope.

This is a proof-elaboration repair, with no new analytic input, replacement sequence, widened label or changed class claim.
