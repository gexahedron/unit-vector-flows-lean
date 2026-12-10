# Original retained phase: actual physical translation column

**Status: UNCOMPILED research source; independent source review pending.** No Lean, Lake, compiler, fresh receipt or workflow was run for this checkpoint. It is outside production source and every production manifest. Action #213 remains Open.

## What this source proves

The source contains seven public theorem declarations and one private integral helper. This is a source-written inventory, not a generated-declaration audit.

1. `scaled_phase_physicalPatchedColumn_of_vector_readback` derives the exact scalar observation of the production completed column from `physicalPatchedColumn_value_ae`. It needs equality only after applying the patch and comparison to the supplied physical vector. It does not require the entire patch matrix to be a constant inverse alignment.
2. `reference_frame_of_actual_tube_comparison` differentiates equality of the actual current and reference tubes on the current tube's original fibre ball. The actual ambient embedding is used as an immersion to identify the same physical tangent vector in the two prescribed tube frames.
3. `originalReferencePhase_translation_density_continuous` derives continuity of the normalized density from the retained reference window and its original compact interior cutoff. It does not assume that the reference centre agrees with the ordinary component outside that window.
4. `originalReferencePhase_actualPatch_translation_readback` composes the actual spatially varying ordinary-to-current frame with that current-to-reference comparison. The original component translation is read in the original reference frame.
5. `originalReferencePhase_scaled_actualPatch` identifies a supplied original physical functional using its existing whole-region pullback and the same reference chart/radius. It computes its exact moment on the production completed column.
6. The negative and positive error theorems use the same retained normalization and the production scalar weight estimates. They preserve opposite shifts and directional exponents, and conclude the original delta-over-neck error.

The exact moment is

\[
 e^{\delta |a|} L(\operatorname{column}_{a,\alpha}(v))
 = \int \beta(w)\ell(\zeta_S(w))
     e^{\delta|a|-\delta\sqrt{(w_s-a)^2+1}+\alpha w_s}\,dw,
\]

where \(\zeta_S(w)=S.\mathrm{frame}(0,w-a_0)\partial_su(w)\).
For negative breaking \((a,\alpha)=(R,-\delta)\), and for positive breaking \((a,\alpha)=(-R,\delta)\). If the fixed test is supported in \(|w_s|\le B\), \(R>0\), and \(R\ge2B\), the absolute error from one is at most

\[
 \frac{\delta}{R}\int|\beta(w)\ell(\zeta_S(w))|\,dw.
\]

The density and its mass are fixed by the original reference before the neck varies. No exact response-one statement at finite neck is claimed.

## Original phase retention: concrete source inspection

At immutable production revision `ddf9be6c554ab60181fd0a97709930fd7aa34159`, `OriginalReferencePhase u S a0` retains its original inverse chart, exact source and graph, physical centre equality on the reference window, and the normalization on the actual physical longitudinal derivative. The phase choice does not discard these facts.

The compact and moving phase records use an earlier-neck tube S from the SAME retained preglue family. S is not the arbitrary original ordinary `CompletedPhysicalSection C`. The older research packages at 33d/30fe/0653 remain conditional on their explicitly stated C-reference calibration; this checkpoint does not claim that those premises follow from the actual original phase record.

The applicable existing comparison is current-preglue W to original-reference S. `CompactPhase` and `MovingPhase` derive it on the whole original ball from their same-family O3 comparison and full readout naturality. The ordinary-to-current patch may vary spatially. Its frame reading on the particular physical translation is all that the phase calculation uses.

The original equation-continuity selector `continuousRetainedPaperFrames` retains full readout naturality with its SAME projected T. This does not enrich or identify the older weaker `retainedPaperFrames` choice. For an already fixed arbitrary T, its actual same-family naturality/phase certificate must be the supplied original one.

## Explicit remaining attachments

This is a phase-column bridge, not a completed gluing inverse.

- The final theorems consume the ORIGINAL phase functional L and its existing whole-region pullback. They use the original reference S, chart, radius, test and normalization; no phase is selected.
- The same-family current-to-reference fibre comparison and equal radii are explicit geometric inputs. Production compact/moving phase constructors supply them for their existing T and reference. No constant comparison between arbitrary C and S is required.
- The actual ordinary cutoff must be attached through its literal variable frame formula on the compact phase support: `b(w-a)=W.frame(0,w-a) ∘ C.frame(0,w)⁻¹`. The already drafted original-Q cutoff has this formula after deriving Q=0 on the exact ordinary collar and using the original guard plateau. This checkpoint does not silently substitute another Q or assert that caller attachment without its proof.
- The supplied original weighted state v must have its genuine value identity `v_raw(w)=exp(delta*abs(w_s)) • C.frame(0,w)(∂s u(w))`. This is the original translation/kernel attachment, separate from phase normalization. No Fredholm index, kernel or inverse statement is inferred here.
- The source norm and original weight are preserved. The translation occurs only after the production directional map has moved the state to the unweighted carrier; no weighted translation isometry is asserted.
- The residual/coefficient and two-sided splice estimates remain separate. No target operator estimate or desired inverse is a premise or conclusion.

## Source pins

- Logical owner: `JainFirst/Unconditional/ContinuationBreakingSlicedInverse/ReferencePhaseColumn.lean`
- Source SHA-256: `d765928d6ef83f986da80867905bfbed1318cfa41596e8d9efeafc8d5e2f37ae`
- UTF-8 bytes: 20765
- LF-terminated lines: 409
- Parent research checkpoint: `0653c3a6077f301fe9d97edeb645b8387c59fad3`
- Intended inspected production baseline: `ddf9be6c554ab60181fd0a97709930fd7aa34159`

The checkpoint contains only this research source and its records. Existing historical candidates, production files, workflow/controller files and manifests remain unchanged.
