# Compact source elaboration repairs for parameter Fredholmness

This records a narrow repair to three of the fifteen compact dependency modules originally supplied by issue #170 at `13a8d42eaa2f68da16a8aba38afc44d61a694712`. The original source credit and all original Git blob identities are preserved in [compact-peer-source.json](compact-peer-source.json). Twelve copied modules are unchanged.

## Authenticated diagnostic

The failed first build was run `48524570322`, attempt 1, actual checkout `f6cc5fb1a271f7f5d1be399346bfc76df1bcfd96`. The subsequent fixed-scope validation authenticated its complete checkpoint with the unchanged controller and published a small prior-progress packet. Both the large checkpoint and small packet identities are recorded in the source inventory.

The errors are Lean elaboration failures: referenced finite-dimensional section instances were explicitly omitted from proof declarations; the frozen-cap inequalities also left a Boolean conditional unreduced. The operator-coefficient file reported an instance-synthesis error in the same failed declaration context. Its elimination still requires the next compiler result.

## Changes and mathematical scope

- `CompactLimitReadout` retains the two finite-dimensional boundary-model instances already declared in the surrounding section. The germ equality and fibre-derivative conclusion are unchanged.
- `CompactOperatorCoefficients` retains the same instances throughout the coefficient declarations. The principal, potential, completed operator, bounds and operator-equality conclusions are unchanged.
- `CompactCertifiedEnds` retains those instances and explicitly presents the two reduced scalar inequality goals after splitting the original Boolean end. The actual cap remains `|T| + 2` and the evaluated endpoints remain `±(|T| + 3)`.

The boundaryless and manifold instances that are not required by these declaration proofs remain omitted. No data are reselected, no Hamiltonian is replaced, and no spectral, end-jet or Fredholm premise is added to a terminal theorem. The concrete original geometric boundary models already have the retained finite-dimensional instances.

This checkpoint is source repair only. It does not claim successful compilation, completed recursive axiom audits, or mathematical acceptance. The combined contribution must pass the unchanged explicit fresh gate and independent closed-type review.
