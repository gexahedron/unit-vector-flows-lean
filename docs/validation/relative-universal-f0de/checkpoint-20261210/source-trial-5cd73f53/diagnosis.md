# Explicit specialization after the authenticated 1d timeout

This is an inactive source trial. It does not change a theorem statement, coefficient witness, section definition, instance, resource limit, audit or controller. No Lean process was run.

## Actual diagnostic

Original run `48553943660`, artifact `16412426439`, compiled the exact consumer source `5618a9b9d5515e13a79b17ea47b797b3df59091b7ad38cbf1db4bffde6d19f50`. Its authenticated 37,051-byte module log has SHA256 `9544c5cbef3804f660b4a5e6d7d4954ec1077add2dd24c1f700413a7109789bc`. The sole error is a deterministic `whnf` timeout at line 201 column 69, the final `hGeo` argument of the unchanged core application, at the existing 6,000,000-heartbeat limit. The consumer took 764.072 seconds; 43 other modules passed and Audit was blocked.

The second diagnostics block reports 6,666,603 `Prod.snd` reductions, 4,686,218 `DFunLike.coe` reductions, 3,937,572 `BoundedContinuousFunction.toContinuousMap` reductions, 720,603 packet `reference` projections and 583,708 `MovingReferenceReadout.background` reductions. `ReferenceJet` appears 35,252 times. These are reduction counters rather than a time profile. They identify substantial concrete-background and structure expansion during the failing application; they do not prove a specific unequal dictionary or establish that a source change will pass. The earlier missing-instance errors do not reappear in this original log.

## Single source change

The core theorem declares the actual implicit binders `{δ : ℝ}`, `{planes : Bool → ℝ → Submodule ℝ Fibre}`, and `{Z : Type}`. Before its positional application, the candidate supplies:

```lean
(δ := δ) (planes := P.reference.planes)
(Z := ReferenceJet (RemainingDart edge))
```

Those are the values already determined by the literal retained tube, coefficient fields and background. Giving them before those concrete projections are elaborated avoids asking elaboration to recover the abstract types through the large retained background. This is the limited implementation hypothesis for the next trial. It adds no mathematical input, makes no selection, and does not change any operator. The existing selective `dsimp`, final `hGeo`, complete positional argument sequence and final `exact hOnto` remain literal.

The exact one-replacement inverse recovers the entire failed source byte-for-byte. The independent review and fresh strict compiler/Audit result remain necessary; neither source inspection nor these counters establish acceptance.
