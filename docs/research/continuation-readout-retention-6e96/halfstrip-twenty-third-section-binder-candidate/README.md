# HALF23 section-binder hygiene candidate

This research-only candidate addresses the actual HALF22 missing CentreCovariance declaration. It expands four local notation names at eleven positions in the seven-line section-variable block. Every byte of the theorem declaration and proof remains unchanged, as do imports, options, instances, audit/parser/manifest and controller.

The investigation found the precise variable–notation–variable pattern documented by Lean issues #2257 and #2535. The pinned Lean4.36 `runTermElabM` still elaborates all saved section binders before registering captured section identifiers, then clears replay messages. This supplies a concrete source-level explanation for silent declaration omission and the associated missing tactic information. It is not a compiler reproduction of this candidate. A genuine hosted retry must confirm the effect and may reveal further proof errors.

`REPAIR.json` records the exact1-block/4-alias/11-position reversible change, source/math boundaries, all authenticated original evidence pins, and required unchanged gates. `PRIMARY-PINS.json` binds complete pinned compiler/linter/driver sources and the two upstream primary reports. The already-public selected diagnostics are copied unchanged under `original-evidence/`; no complete original log, index, archive or generated audit is exported.

Root must independently review before promotion or activation. The full #213 action remains open.
