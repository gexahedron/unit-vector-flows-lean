# Independent target-root readback repair

Result: PASS for the exact source delta; a successful retry remains required.

Observed root source OriginalAllRootExteriorJunction.lean:
7fd6550873878554ca45f1c1b2da50ca63ab080d → 083b2c921f58bb6d74ea863049d0a367e554453a.

I independently fetched both full sources and read complete packet670513b5147c254faedda0fabd278cf174fd1b76. It binds head1352e13a33e9e0c3e87d50952c400b18fd70e317, run48695749687/job149682317045 attempt1, and raw SHA256fe52f4eb0546dee1ae33315aecf463eeea0bd213def50fb004230504437af81f. Only the hAtInner159 target-point mismatch remains primary; the prior170 clock mismatch has cleared and the axiom errors are its dependent cascades.

The sole proof block changes from
    simpa only [hLabel,sel,Function.comp_def] using hAt.comp hκ.tendsto_atTop
to
    rw [hLabel]
    simpa only [sel,Function.comp_def] using hAt.comp hκ.tendsto_atTop

The diagnostic now displays identical original probe sequences but different spellings of the root point under the neighborhood filter. hLabel is precisely the original selected payload-root equality. The explicit goal rewrite transports both the source center label and the target point by that same equality before normalizing the existing clock. No different target or root is chosen.

Complete-file reversal was checked independently: one exact block replacement, no other bytes. Every public header, strict-selector/family premise, guard, import and option remains unchanged.

The same copied block in CompactOriginalAllRootExteriorJunction.lean is corrected preventively:
bc0e4eec8403c89df40db9a2056602b05cd412ae → d0f31d7a3b5c8ae9b441c5253e7b3c6fa3d39098.
Its whole-file equality under the identical replacement was also checked. No observed compact error is claimed. Source review87a421b7a83380626524ca6aff5ca5da718d91fd and prior clock addendum bbed088d3870ae856c8cd3dc1c8ba00345628fed carry to this final compact source with unchanged mathematical scope.

Owner receipt: d967c70fc043a15fe5d2e2cd8f17689d69ab54a4. No branch or controls were modified by this review.
