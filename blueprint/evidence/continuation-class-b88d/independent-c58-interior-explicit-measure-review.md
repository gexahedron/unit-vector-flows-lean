# Independent compiler-delta review: explicit original complex volume

Reviewed file: `JainFirst/Unconditional/ContinuationLevelClass/OriginalInteriorUnrepresentedWholeMark.lean`.
Before: `38344e088cd5d1a6c71658cb6d505bf91ff257fd`.
After: `ff66a9165e5374fdbce82cb46a011e05265df77e`.

Status: exact source-delta review bound to the complete raw compiler log `7e4930035c18ffafcd055dd422acf2b7c716f144`, source checkpoint `c58a8a9bd1c50dc528fb22f5d52eb2b5f556c165`, run48571171949/job149239307411. The log confirms the underconstrained measure and inferred-have errors at308, followed by the failed-proof guard and unused-section-instance diagnostics. The exact nine section instances are retained while this proof is repaired; their earlier known analytic uses are not replaced with fake uses or suppressed. Replacement compiler acceptance is still pending; no fresh phase ran.

The sole change is:

```lean
have hEqAE := ae_restrict_of_forall_mem (μ := volume) (hTnc n).measurableSet hEq
```

Mechanically removing `(μ := volume)` at this invocation reconstructs the complete prior file. All theorem statements, hypotheses, section instances, other proof expressions, and axiom guards are byte-identical.

The pinned mathlib source `Mathlib/MeasureTheory/Measure/Restrict.lean` at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` declares:

```lean
theorem ae_restrict_of_forall_mem {μ : Measure α} {s : Set α}
    (hs : MeasurableSet s) {p : α → Prop} (h : ∀ x ∈ s, p x) :
    ∀ᵐ (x : α) ∂μ.restrict s, p x
```

Its measure is not determined by the measurable-set proof or the pointwise equality. The local inferred have therefore needs the explicit measure before elaboration proceeds to its later consumer. Here the domain is the genuine complex source and the immediately following IntegrableOn.congr concerns the existing selected shifted bubble density with respect to complex volume restricted to Tn n. The annotation selects that same original measure; it does not change the area, scale factor, source region, original map, or clock.

Independent review passes. This is an elaboration fix only and adds no mathematical assumption.
