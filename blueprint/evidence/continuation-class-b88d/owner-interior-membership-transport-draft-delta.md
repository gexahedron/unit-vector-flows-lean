# Interior chart inverse-readback propagated owner delta

File: JainFirst/Unconditional/ContinuationLevelClass/OriginalNativeInteriorNeckWholeMark.lean.
Before: d73bd8d14439be254e2d7eff8a83bc3a7b9c429f.
After: 3d8a5ddd0b099d35edae5e159dac0bc5cd90dd85.

The observed identical inverse-chart rewrite failure in the current boundary helper motivates one exact preventive proof-only replacement. The prior change/rwa block becomes:
exact (congrArg (fun y : M ↦ y ∈ Vmark) (ψ.left_inv (hSource hz))).mp h

The same chart left-inverse equality transports the same established chart-image membership to the original value. All public theorem statements, geometric/analytic assumptions, clocks, targets and guards are unchanged. This isolated interior source is outside the frozen 15-module inventory. No compiler pass is asserted. Independent review is pending.
