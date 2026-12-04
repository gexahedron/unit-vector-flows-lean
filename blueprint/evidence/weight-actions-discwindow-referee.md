# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: equation-convergence--disc-window-data

Source: `research/agents/weight_actions/discwindow/referee/REPORT.md`

## Referee report: action `equation-convergence--disc-window-data` (agent `dwref`, 4 Dec 2026)

Transcribed by the coordinator from the referee's final message (the referee's own write was refused); shortened in
wording, complete in findings, verdict and record text. Compiled evidence in this folder: `RefereeCheck.lean`
(sha256 `36feee95…`, strict `leanq.py check`, exit 0, receipt 2026-12-04T16:36:55+0100).

### Verdict

**Accurate with wording.** The Lean under review (`JainFirst/Unconditional/DiscWindowData/`, seven modules) proves
what it claims, with no hidden hypothesis and no statement true only because of a junk value. The general statement
is conditional on the gauge hypothesis `TimeCollapses`, which is discharged unconditionally for the explicit
boundary windows. Recording the action as proved is honest provided the record states the gauge hypothesis as the
producer's obligation.

Receipts of all seven modules (agent `dw`, 15:55:13–16:23:46, exit 0) match the current sources, artifacts and
direct dependencies. No `sorry`, `axiom`, `native_decide`, `admit`. `Audit.lean`: 40 enforced three-axiom guards
(one per public theorem) and 4 hypothesis-free examples.

### The referee's compiled check

1. **Landing clause from the domain clause.** `timeCollapses_of_domainClause`: on a locus of the form closed ∩ open
   (the disc smooth locus is `closedDisc ∩ (node flags)ᶜ`), the compact-set domain clause of `ParametrizedConverges`
   (`Boundary.lean:367-370`, verbatim) implies the open-neighbourhood landing clause of `TimeCollapses`.
   `discVertex_equationConverges_of_producerClauses`: the literal equation clause at a disc vertex follows from the
   domain clause plus the time clause alone.
2. **The hypothesis has content.** `windows_not_collapse_wrong_side`: the windows on the side t₀ = 0 do not satisfy
   `TimeCollapses … 1` on `closedDisc \ {1}`.
3. **Side convention**, against the library strip chart: `window_centre_chart`, `window_centre_time` (for every
   domain, translation σ and scale ε > 0 the window sends the disc point −1 to the strip point (σ, t₀), and the
   pulled-back time there is exactly t₀); `sideLabels_pair` (side 1 carries l₀, side 0 carries l₁).
4. **Real centres.** `boundaryWindowGL_pos_centre`: the window with any positive real centre c equals the window at
   1 with translation σ − log c/π and scale ε/c.
5. Enforced three-axiom guards for the main theorems and the referee's own checks.

### Findings

No H findings.

- **M1. The record must name the gauge hypothesis as the producer's obligation.** A, B and the fit D1 are
  conditional on `TimeCollapses` (`Interfaces.lean:67-74`); only the explicit windows (C, D2) discharge it. The
  producer of minimal-disc limits (`ordinary-low-dimensional-compactification`) must either use these windows at the
  disc vertex (node flag at 1, centre on the side t₀) or prove the time clause for its own gauges. By check 1 the
  landing half already follows from the domain clause; the only remaining obligation is the time clause.
- **M2. The record must say what C covers.** Exactly the gauges
  r_m = χ_{d_m} ∘ (w ↦ e^{−πσ_m} w) ∘ (ζ ↦ (2t₀−1) + ε_m ζ) ∘ (z ↦ i(1+z)/(1−z)), χ_d = `upperGL d`, for any
  domains, translations and scales ε_m > 0 with ε_m → 0, on every locus with unique derivatives in
  `closedDisc \ {1}`. By check 4 every positive real centre is of this form (negative centres by the same
  computation, not compiled), so a bubble point moving along the side t₀ is covered. Not covered by C: a node flag
  other than 1 (needs a fixed disc automorphism; true, not formalized), non-real centres, disc-on-disc bubbles,
  sphere vertices (out of scope). For the minimal-disc faces (`FaceRealization` `.inr`: one stationary main vertex
  and one disc vertex) a producer can always use windows by choosing the disc representative with node flag at 1.
- **L1.** Membership in the class is used only through `P.data s` and `roundBoundaryData`; A holds for every strip
  datum with limit structure J(t₀, ·).
- **L2.** D1/D2 do not tie t₀ to the label of the disc; immaterial since both boundary structures of a member are
  J₀ and the fit assumes J l = J₀.
- **L3.** The native clause needs the bridge `UnaryStripData D l₀ l₁`, `D.pairData l₀ l₁ = P.data s`, `J l = J₀`;
  not part of the action.
- **L4.** The landing clause has to be local (for every m the window sends a boundary point tending to 1 to a
  puncture), so the open-U formulation of `TimeCollapses` is the correct one; C proves it with U = {‖z−1‖ > δ}.
- **L5.** A time stamp in `discwindow/STATE.md` is off by two minutes; the artifacts match the sources.
- **L6 (optional follow-up, informal).** The time clause should follow from clauses a producer has to prove anyway:
  if the parent main vertex uses level gauges r_P and the node-collapse clause holds (`Boundary.lean:360-366`), then
  τ_m = t_{d′} ∘ ψ_m with ψ_m = r_P⁻¹ ∘ r_D converging to the side point uniformly on sphere compacts away from the
  node flag, hence with all derivatives by Cauchy estimates. So `TimeCollapses` does not hide the analytic
  difficulty.
- **L7.** The map clauses along the rescaling gauge and the node-collapse clauses at the disc vertex stay with
  `ordinary-low-dimensional-compactification`.

### Answers

1. **Lean and non-vacuity.** `pulledTime d r z = unaryTime d (affineRead r z)`; `affineRead` is literally the φ of
   `EquationConverges`. `TimeCollapses` (for every compact K ⊆ locus: an open U ⊇ K on which the gauges eventually
   land in the punctured disc, and C^k convergence of the pulled-back time to the constant t₀ within the locus,
   uniformly on K) involves only the gauges and the scalar time. C is not vacuous: `uniqueDiffOn_closedDisc_diff_one`
   is correct, the collapse is proved on every such locus and on `closedDisc \ {1}` itself, the gauges eventually
   land in the punctured disc on locus ∩ U (`boundaryWindow_regular`). No junk value takes effect: points sent to ∞
   are excluded on locus ∩ U for large m; `affineRead` of any sphere automorphism is smooth where its value is
   finite (`contDiffAt_affineRead`); `unaryTime` is smooth on the closed punctured disc; full and within derivatives
   are identified through `UniqueDiffOn`; the convergence is a genuine C^k limit.
2. **Mathematics and conventions.** Manuscript lines 740–768: boundary structures J_{s,0} = J_P, J_{s,1} = J_Q,
   round; all boundary bubbles use these fixed structures. The Lean follows this route. In the coordinate
   w = −e^{−π(s+it)} the side t = 0 is the negative real axis and t = 1 the positive real axis, so the centre is
   c = 2t₀ − 1. Side 1 has time 0 and label l₀, side 0 has time 1 and label l₁. `RepresentsStationaryBubble`
   (`Boundary.lean:482-484`): the `.inl` disc (on L(X 0)) sits at t₀ = 0, the `.inr` disc at t₀ = 1.
3. **Consumer.** D1 `discVertex_equationConverges` gives the equation clause of `ParametrizedConverges` verbatim at
   a `.disc` vertex on `smoothBuildingLocus`, under the bridge, J l = J₀, t₀ ∈ {0,1} and `TimeCollapses`; D2 replaces
   `TimeCollapses` by "1 is a node flag" with the window gauges. Reasonable producer obligations; the difficulty is
   not hidden (L6). Design note 1 (open neighbourhood) is not a problem (check 1).
4. **Arrows.** Uses only the class (`ordinary-stage-data`) and `roundBoundaryData`
   (`ordinary-stage-data--round-boundary-data`). The arrow to `ordinary-low-dimensional-compactification` is right.
5. **Record text.**
   - Title: "Converge stage data on minimal-disc windows" (unchanged).
   - Statement: For every member P of the class 𝒫(a, F, aL) of ordinary-stage-data, every stage s and each boundary
     time t₀ ∈ {0, 1}: along every sequence of unary domains d_m and sphere automorphisms r_m such that, near each
     compact subset of a locus with unique derivatives, r_m eventually maps the locus into the punctured disc of d_m
     and the pulled-back strip time t_{d_m} ∘ r_m converges to t₀ with all derivatives within the locus, uniformly
     on compact subsets, the pulled-back unary one-forms of P(s) converge to 0 and the pulled-back almost complex
     structures converge to the round structure J₀, with all chart derivatives, uniformly on compact subsets of the
     locus. This holds unconditionally along the boundary rescaling windows (the closed disc read in the upper
     half-plane by z ↦ i(1 + z)/(1 − z), so that the node point 1 goes to ∞, then ζ ↦ (2t₀ − 1) + ε_m ζ, then the
     strip translation by σ_m, then the upper half-plane chart of d_m), for any domains d_m, any translations σ_m
     and any scales ε_m > 0 with ε_m → 0, on every locus with unique derivatives in the closed disc minus the node
     point 1.
   - Assumptions: Only the strip datum P(s) and its round boundary structures are used; for any strip datum the
     same holds with limit structure J(t₀, ·). The hypothesis on the gauges concerns only r_m and the scalar strip
     time and is not proved for arbitrary gauges: the producer of minimal-disc limits must use the boundary windows
     at the disc vertex (node flag at 1; t₀ = 0, centre −1, for the disc on the first label; t₀ = 1, centre +1, for
     the second) or prove the time convergence for its own gauges; the landing half follows from the compact domain
     clause of ParametrizedConverges at a disc vertex. The native clause needs a geometry whose unary data on the
     pair are those of P(s) and a disc label with structure J₀; that bridge is not part of this action. Only the
     equation clause at a disc vertex: the map clauses along the rescaling gauge and the node-collapse clauses
     belong to ordinary-low-dimensional-compactification. No regularity, energy, map convergence or selection.
   - Honest as proved: yes, provided the assumptions carry the producer-obligation sentence (M1) and the scope of
     the windows (M2).
