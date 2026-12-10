# Independent root centre-rate retention review

Exact sources: OriginalRootRayAnnulus a4618b6812ecaf93ee29a0d0683ae0bd4d727a01 -> a2f5611b50be2f5b53e243afcfdf7143b670d117; OriginalRootOrderedSources a53f92adc1d036fab0b06015c08208dcebebd38b -> b7c0b7ce95d6e287297c21f36c0d0c84ff4521ef.

All four changed public outputs and every changed proof region were independently read against native outer-annulus producer9bca0144cd1af96890027ac2a5398d827601b10e. Each old input block and existing conclusion is retained. The only additional conclusion is the actual raw root-centre error, relative to the SAME selected outer width, tending to zero.

For the boundary ray producer, native9bca already supplies normalized clearance and projected-centre errors. Triangle inequality, division by its positive outer width, and squeeze_zero give the raw-centre rate. For the interior root, compactRootLocalAnchor none is the original centre, so the native centre rate is exactly the required rate.

Both ordered producers preserve the rate on the exact existing preselection and later bands.select. Their equalities B.preselect=tau, B.outer=rho and B.bands.last identify the denominator without selecting a new outer width, changing the filled level or altering the hole schedule. All previous annulus/provenance/ray fields remain.

This additional retained fact is necessary for the intended inside-hole probe adapter: hole/outer -> 0 by itself does not bound the raw-centre error/outer. The proof now retains its actual existing producer rather than adding that rate as an assumption.

Verdict: all four source deltas pass. No source correction requested. This is mathematical/source review only; these drafts are not part of the accepted fifteen-origin build or the frozen next24 batch.
