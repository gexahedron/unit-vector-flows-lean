# Equation-passage manuscript insertion

Status: **PASS for mathematical scope, terminology and proof order**.
The two TeX snippets are drafts for the parent editor; this reviewer has
not edited the active manuscript or rebuilt its PDF.

## Placement

Insert `equation-paragraph.tex` immediately before the existing heading
`The low-index possibilities for the relative family.` The insertion
therefore follows the actual relative-family formula, curvature bounds
and initial choice of exponential weight, and precedes any use of the
low-index classification. No labels are added or removed.

Replace the existing passage beginning `The common compact target window
and the energy bound give` and ending `from the corrected families and
every-tail reconstruction.` with `compactness-paragraph.tex`.
Both anchors are unique in the reviewed manuscript.

## Proof order and scope

The new local convergence argument uses uniform small-energy control,
confinement, a supplied finite concentration set and local convergence
of the actual data. It does not use gluing, the low-index classification,
global broken convergence, end attachment or conservation of energy/class.
Placing it before the classification makes that independence visible.

The old compactness sentence was too compressed for this insertion: local
equation passage by itself does not give the full broken compactification.
The proposed replacement explicitly retains ordered-level extraction,
removal of singularities, complete chord limits, and conservation of
energy and relative class as the other ingredients. It then uses the
existing low-index classification and finite rigid fibres. This preserves
the later argument for glued-family energy convergence, which continues
to invoke general conservation; the new paragraph supplies no substitute
energy identity or global class argument.

## Mathematical and notation checks

- The common concentration threshold is chosen initially as
  `ħ=ε_SE/2`, with a radius at most `1/4` and square below `ε_SE/2`.
  The symbol differs from the already fixed exponential weight `δ`.
- The selected comparison members and relative parameter remain fixed.
  The regimes include zero neck, finite translated offsets, both
  separated comparison windows, and all three autonomous possibilities.
  The exact affine parameter is retained until its limit is taken.
- The auxiliary coordinate is real and constant in the source. Its
  boundary factor is the real axis on both strip edges; the source factor
  has heights zero and one. The bounded offset remains in that source
  factor, not in the auxiliary imaginary coordinate.
- The displayed two-form includes the standard auxiliary area form,
  a common sufficiently large multiple of the source area form, and
  the original physical form. Tameness is asserted only near the compact
  graph image. Both product boundary labels are Lagrangian there.
- `G_λ` carries the fixed lower brane to the moving brane, and its inverse
  straightens it. The physical recovery map uses the forward `G_λ`.
  Calling `G_λ` itself a straightening map was avoided.
- The reconstruction map is denoted `Π`, rather than overloading the
  already used Lagrangian symbol `P`. The autonomous case is described
  as a constant **parameter family**, preserving any time dependence.
- The last paragraph proves the assertion for every locally uniform
  limit by the failure-subsequence argument. No uniqueness theorem for
  nonlinear strips is assumed.
- The paper uses ordinary mathematical terms: source graph, almost
  complex structure, product Lagrangian, elliptic estimates, and chart
  derivatives. Implementation names and audit vocabulary are absent.

## Primary reference checked

The elliptic-upgrade claim now cites the existing bibliography key
`RS01`, specifically Appendix C and Lemma C.3 of Robbin--Salamon,
*Asymptotic behaviour of holomorphic strips* (2001).

The published primary PDF was inspected at
<https://ems.press/content/serial-article-files/17481>, pp. 603--606.
Lemma C.3 gives higher derivative bounds on smaller interior or
boundary windows from a first-derivative bound. Its local-coordinate
proof applies to the compact graph image used here; the subsequent
same-sequence convergence follows from compactness and the already
specified value limit. The citation is for those local elliptic estimates,
not for a new varying-family theorem attributed to that paper.

The active bibliography contains a real `RS01` entry. The unused sidebar
definitions `MS12` and `FZ15` do not currently have bibliography entries,
so this insertion does not cite them. Existing citations and bibliography
entries are preserved; one use of the existing `RS01` key is added.

## Validation boundary

The insertion and replacement anchors are unique, TeX braces balance,
and the new snippets contain no labels. The final compilation, pagination,
reading-location rebuild and rendered-page inspection belong to the
parent's integrated manuscript build. Draft and baseline hashes are in
`equation-prose-review.json`.
