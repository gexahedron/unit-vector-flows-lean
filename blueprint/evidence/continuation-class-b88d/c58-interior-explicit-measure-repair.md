# Owner repair: explicit measure in original interior mass preparation

## Exact source

Path: `JainFirst/Unconditional/ContinuationLevelClass/OriginalInteriorUnrepresentedWholeMark.lean`.

Old blob: `38344e088cd5d1a6c71658cb6d505bf91ff257fd`.
Replacement blob: `ff66a9165e5374fdbce82cb46a011e05265df77e`.

This is one proof-only elaboration repair. The complete public theorem proposition, the original selected maps, the signed scale and density, all source19 hypotheses, and every section instance are byte-identical.

## Diagnostic and exact change

The parent reported the current hosted c58 pass reached this theorem and failed at line 308 with “don't know how to synthesize implicit argument μ”, followed by failure to infer the local have type. The exact declaration is the almost-everywhere conversion of hEq, rather than an integral_const_mul call.

Old:
```lean
have hEqAE := ae_restrict_of_forall_mem (hTnc n).measurableSet hEq
```

New:
```lean
have hEqAE := ae_restrict_of_forall_mem (μ := volume) (hTnc n).measurableSet hEq
```

Here hTnc and hEq fix the source as ℂ. The chosen measure is therefore complex planar volume. This is exactly the measure already used by the immediately following IntegrableOn.congr and both set integrals in hPrepare. No integrability, density identity or mass hypothesis changes.

## Pinned API check

Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/MeasureTheory/Measure/Restrict.lean`, lines 645–647:

```lean
theorem ae_restrict_of_forall_mem {μ : Measure α} {s : Set α}
    (hs : MeasurableSet s) {p : α → Prop} (h : ∀ x ∈ s, p x) :
    ∀ᵐ (x : α) ∂μ.restrict s, p x
```

The unconstrained measure is implicit in this API. The new named argument resolves it at the local declaration before later uses are elaborated.

## Evidence scope

This receipt is bound to the exact source blobs and the parent-reported live c58 diagnostic. The full terminal log and exact run/source receipt were still being packaged when this repair was saved; their final binding belongs in the next build-evidence checkpoint.

No compiler success is claimed for the replacement. All nine previously reported unused-section-instance warnings remain treated as potentially cascading from the incomplete proof; no assumptions or linters have been removed or disabled. The current 28-root inventory is unchanged.
