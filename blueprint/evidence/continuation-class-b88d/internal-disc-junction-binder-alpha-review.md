# Owner review: propagated unused readout binder correction

Exact file: JainFirst/Unconditional/ContinuationLevelClass/OriginalInternalDiscJunctionProbe.lean.
Old isolated source: b0d8ad016a10ef863d9d0111c6af2fa710795400.
Corrected isolated source: d124b8f0cb1c8b5f9b1d555135f18915cf4b51a8.

The complete corrected file equals the old file after exactly one insertion: the public universal binder Rmark is renamed _Rmark. There is exactly one matching binder occurrence. The file length increases from 15,133 to 15,134 characters. All proof bytes, the later proof-local intro Rmark, every other hypothesis and conclusion, imports, and axiom guards are unchanged.

The readout is supplied as a universally quantified input but its bound name is not syntactically referenced by the following proposition. Its proof-local name is independently introduced and is still used by the same occupied/vacant proof. This correction therefore preserves the public proposition up to bound-variable alpha equivalence and changes no mathematical assumption.

This is a demonstrated-warning propagation from the current frozen-fifteen OriginalInternalDiscVacantLimit warning, recorded in full run 48622561105 / job 149424512211 / source fba7361aac2ed61e3e287ee32f134e4ff77da211 (complete raw manifest 181e97b9a8b0e1dcf8aa007b5fe3cbced625073d). The junction draft itself is outside that frozen inventory and has not been compiled. No current production file, branch, or inventory was changed by this blob creation. Independent source review and later compilation remain required.
