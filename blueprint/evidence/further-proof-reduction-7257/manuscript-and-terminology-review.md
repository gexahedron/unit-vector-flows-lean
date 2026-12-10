# Reconstructed manuscript and terminology acceptance

## Provenance

This combines the completed manuscript, literature-convention and final-text reviews made before the execution-host reset. It records acceptance of that reviewed text and the instructions needed to reconstruct it faithfully. It is not a claim that a newly recovered TeX/PDF or the interrupted post-integration graph was checked after the reset.

The public baseline was main `188fe6093c418124f56034e20da6e59f71b024e6`. The public TeX blob was `989aa144cb30cfc23a40119ad34f10212b403f1c`; its metadata recorded TeX SHA-256 `63c5fdce4fa3d0c79533dab36b26072ad22fa229257c98acdb7dcdda53d7ab66` and PDF SHA-256 `bf128505b1c860bb034d65a3a11ada7b6ab01a3467cea9053d56a99da4579a0f`, revision 46, 54 pages. Those are historical baseline values, not hashes for the revised publication.

The earlier prepared manuscript lived under `/workspace/scratch/abd9a0d4d9dc/transport/paper-cofinal/`. Its `cofinal.patch` was only the difference from an already revised `source.tex` to `cofinal.tex`. Applying that patch directly to the public baseline would omit earlier changes to the abstract, conventions, disc estimate and H compactness/energy/parity. Use the complete public-to-final source difference, then rebuild the actual PDF and all page references and hashes.

## 1. Mathematical text accepted before the reset

The final reviewed text incorporated:

- the abstract's explicit logical order: the relative area-index relation gives fixed-index energy bounds, then compactness and regularity make counts finite;
- precise negative-input matrix and Hamiltonian-sign conventions;
- the original-tube correction estimate giving uniform disc-pre-glue closeness and the same labelled class;
- the self-contained exact-tail proper-ray proof with a pointwise physical-parameter selector;
- generic C0 continuity of the same original Newton zeros, with the disclosed common-radius and weighted-gauge hypotheses;
- general-compactness deductions of composition and end-breaking recovery energy, including the essential prescribed-centre capture;
- the original-metric-topology half-line atlas assembled from regular interior charts, identity IFT charts and covered added-face collars;
- the weighted boundary identity on that compact one-manifold.

No additional mathematical corrections were requested after the final review, except the already agreed clarification “At an identity solution of Fredholm index zero” in the atlas paragraph. This makes its surrounding index-zero scope explicit.

## 2. Continuous correction paragraph: required precision

Write the actual original equation as `F_R:E_R -> Y`, with its physical residual at zero, original derivative `D_R` and inverse `Q_R` on the prescribed phase slice. End breaking includes the real homotopy displacement in `E_R`; composition has no phase restriction. Keep the original weighted source and target norms.

The uniform quadratic remainder and inverse bound give the Newton estimate `norm(x_R) <= 2 M norm(F_R(0))`. The existing defect decay permits a common threshold at which all selected zeros are strictly inside the correction ball. Choose the zeros once.

The equation-continuity radius must be positive and common before choosing the configuration and base neck. The pulled equation must be jointly C0 continuous on that common ball in the original target. An arbitrary base-dependent radius need not contain the selected zero and is insufficient. This is the disclosed correction to the old blueprint contracts; the final prose must not imply the old quantifier order already sufficed.

The forward and inverse source coefficient fields and first spatial derivatives vary in bounded-function norm. Describe the induced operators in the fixed ambient space of weighted first jets; this makes operator-norm continuity meaningful when the original source spaces vary. Their inverse norms are locally bounded. For end breaking extend by identity on the original real displacement.

The original physical phase pulls back to a dual-norm continuous nonzero functional. Project the transported base zero to nearby phase kernels to obtain test points `z_R` in the same original slices and correction balls. Composition uses the transported base zero directly. Joint C0 continuity gives `F_R(z_R) -> 0`, and the a-posteriori contraction estimate `norm(x_R-z_R) <= 2 M norm(F_R(z_R))` gives continuity of the already selected zeros.

No external neck derivative or continuity of the chosen inverse operators is required. State differentiability and the original nonlinear estimates remain required at each neck. The paragraph must not confuse abstract correction continuity with the additional continuity of restored physical maps, which remains a separate Open H obligation.

The final accepted closing sentence was: “The chosen physical normalization, the original weighted spaces and the homotopy displacement are used throughout.” Avoid saying that the pulled-back phase functional itself is constant; it varies with the neck.

## 3. Exact cofinal-ray argument

For a continuous curve in a Hausdorff locally real space that escapes every compact set, the proof constructs a proper injective ray with exact selected tail-image equalities. Last visits and locally real arc barriers give disjoint consecutive compact arcs. Local finiteness gives continuity, escape gives properness, and one-dimensional openness gives the punctured open embedding. The closed-tail argument uses first countability, available from local real charts.

The selector of original times is pointwise only. It is bounded on bounded new prefixes, and new times diverge if and only if the selected old times do. No continuity or smoothness of the selector is claimed. Derivative estimates always retain the original physical variables and parameter.

For disc gluing the original corrected family converges to the same marked disc configuration before any collar is chosen. Native regular charts and uniqueness of represented stable limits give the locally real Hausdorff target and compact escape. Exact cofinality preserves every tail in the original converse-gluing condition. Composition retains the actual homotopy parameter because its first coordinate already gives injectivity.

The exact-ray argument was independently reviewed as sound. Its generic formalization still remains an Open blueprint action; the paper's self-contained mathematical proof must not be presented as a completed Lean implementation.

## 4. End-breaking energy paragraph

The same class identity of the corrected strips and the relative index formula give fixed-parameter index `1+(-1)=0`, so the original uniform energy bound applies before extraction. Local convergence at the unshifted centre identifies the H component.

Explain the only potentially unfamiliar phrase directly: the exhaustion statement says unit windows sufficiently far from all extracted centres carry arbitrarily small energy. Nonstationarity of the prescribed autonomous component gives positive energy in a fixed unit window, so an extracted centre must remain at bounded distance from its prescribed escaping window. Choose a subsequence where that centre offset converges; local jets identify the extracted component with a translate of the original strip. Low-index classification excludes other levels and bubbles. The retained general no-loss energy theorem gives the sum of the two actual energies, and the subsequence criterion gives the original full-family limit.

Do not infer total-energy convergence from physical jets alone, and do not replace the retained general no-loss theorem by unit-window exhaustion. The latter is used only for centre capture.

## 5. Boundary-atlas paragraph

At an index-zero identity solution the same original state derivative is invertible, so parameterized IFT gives the native local graph over nonnegative necks. The inverse coordinate is the original parameter projection.

The added composition and end-breaking tags form a finite closed subset of the original metrizable space; the original unbroken locus, including identity solutions, is therefore open. For an added tag, converse gluing covers nearby unbroken solutions; remove the other finite added tags to see that its embedded extended collar image is a neighborhood. These half-interval neighborhoods and the regular real coordinate neighborhoods assemble a half-line atlas on the same topology.

No separate identity-face count is needed to construct the atlas. Identity identification and its weight remain necessary later for the actual homotopy boundary equation. The generic local-model theorem permits an arbitrary boundary subset and proves boundary finiteness afterward from compactness.

## 6. Standard terminology and conventions

Use “The cobordism comparison” rather than “The two-ended strip argument”: the displayed `V:L -> (L1,L2)` has one end on one side and two on the other. The introduction should call Biran–Cornea's construction the strip construction for Lagrangian cobordisms.

Use “Fredholm index before quotienting by translation” when that distinction is material; “strips of Fredholm index -1” in place of “index-minus-one strips”; and “fixed-parameter Fredholm index” for the H family. Keep complete Hamiltonian chord paths, not only endpoint values. The final source used “intermediate Hamiltonian chord paths” rather than “full intermediate chords”.

The mapping-cone construction must say that its coefficient group consists of degree-two chains modulo degree-three boundaries. An open labelled surface need not represent a homology class because its remaining boundary records its open ends. Introduce “closed labelled class” explicitly for vanishing remaining boundary. Do not call all of this group relative H2.

“Weighted Lagrangian” and “disc weight” are acceptable because they are explicitly defined by relative homology characters. Do not substitute “rank-one local system”: that is different data. “Cofinal” is acceptable with its explicit tail-image definition.

Keep implementation terminology out of the paper. The final accepted replacements were: “finitely many configurations” for “finite configuration carrier”; “induced maps into the fixed ambient space of weighted first jets” for “norm readers”; “class identity for the corrected strips” for “raw class identity”; “unbroken locus” for “native unbroken locus”; and “regular real coordinate charts” for “native real charts”.

The existing convention takes the negative strip end as input and puts weights in row output, column input. Positive-input conventions transpose the finite matrices and reverse composition, giving dual finite complexes over the field; square zero and the cited vanishing/nonvanishing properties remain unchanged. The Hamiltonian convention is stated explicitly; changing the convention for the Hamiltonian vector field corresponds to changing H to minus H.

## 7. Primary-literature checks completed

The author-hosted published Biran–Cornea paper was read at `https://dms.umontreal.ca/~cornea/lcob1-JAMS.pdf`. Its Definition 2.1.1 uses positive and negative ends; Lemma 4.4.1 supplies the relevant triangular Floer-complex/cobordism comparison; Remark 7.1.1 discusses the finite-coefficient situation under the fundamental-group condition. The manuscript's citation and revised terminology agree with these conventions.

The arXiv version `https://arxiv.org/pdf/1109.4984` was also inspected, but the author-hosted published version is the preferable precise reference. The publisher's indexed statement of Oh's 1995 addendum confirms its minimal-Maslov-two scope; the publisher PDF itself did not open, so this review does not claim a full-text verification of that source. Direct access to the author-hosted Floer–Hofer–Salamon PDF failed; no specific new technical assertion is supported solely by a claim to have read it. Existing source citations remain unchanged.

## 8. Statement preservation and publication boundary

The complete final source comparison performed before the reset found all 73 labels and 26 bibliography keys unchanged in order. Both theorem statements, the proposition, all 16 lemmas and both corollaries were unchanged: 21 displayed mathematical statements in total. The expanded prose explains the simplified route without weakening a labelled conclusion.

Those checks apply to the pre-reset reviewed source. The recovered source should repeat the simple label/bibliography/statement comparison before publication. Rebuild the actual PDF and reindex all page references against it; the historical 54-page metadata cannot be reused after inserting the new material. No fresh PDF visual check or new Lean kernel result is asserted by this reconstructed report.
