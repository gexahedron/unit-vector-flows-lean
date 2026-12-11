# Final bounded audit of relative-family ordered extraction

## Verdict: retain the original open action

This is a read-only follow-up after the local equation and bubble-extraction
deductions. It does not propose another retirement or alter
`continuation-homotopies--parameter-ordered-levels`. The original action
requires one common subsequence with the prescribed central level at finite
neck length, or both canonically recentered comparison levels at infinite
neck length, plus nonstationary autonomous levels. The autonomous centres
must separate from one another and the transition windows; a common cost
must bound their number; the selected levels must exhaust all unit-scale
energy concentrations. The fixed datum, full chords, same source energy,
and same selected witnesses must be retained.

## What can already be reused

The new local equation-passage deduction gives physical local limits,
all chart derivatives, and exact equations for the finite-neck, comparison
window and autonomous regimes. The new bubble deduction supplies a
physical sphere or disc at each retained point of concentration. Neither
deduction gives ordered global profiles, a native unpunctured full-strip
realization, or nonstationarity of the principal map at a punctured profile.

The finite combinatorics are already substantial:

* `JainFirst/Unconditional/ContinuationCentralEquationPassage/MaximalEscapingCentres.lean`,
  `choose_escaping_continuation_centre`, takes an arbitrary window-mass
  function and produces a centre escaping every retained centre.
  `exists_maximal_continuation_centres` produces one common maximal
  family from explicit stability, charge and realization premises.
* `JainFirst/StripLevelsOrder.lean`,
  `exists_subseq_translation_differences` and `level_count_mul_gap_le`,
  supply the ordered-subsequence alternatives and the finite energy
  budget. They do not produce the geometric limits paying the budget.
* `JainFirst/Unconditional/ContinuationCentralEquationPassage/ResidualWindowVanishing.lean`
  proves uniform unit-scale exhaustion for a maximal family with the
  required native realization; the stronger all-window form is in
  `AllResidualWindows.lean`.

Thus new combinatorial compactness theory is not needed. The exact
geometric realization interface remains material.

## The punctured-profile distinction must not be erased

The accepted fixed-datum source deliberately distinguishes an essential
profile from a nonstationary strip. In
`JainFirst/Floer/NativeStripSelectedProfiles.lean`, the record
`NativeSelectedStripProfile.essential` is literally

```
concentration.Nonempty ∨ strip.Nonstationary
```

The general producer `exists_nativeStrip_selected_profiles` retains this
disjunction. `JainFirst/Unconditional/OrderedLevels/Interfaces.lean`
explicitly leaves nonstationarity of a level with a nonempty concentration
set to consumers.

The native continuation theorem
`native_escaping_profile_of_sequence_limit` in
`JainFirst/Unconditional/ContinuationCentralEquationPassage/ChargedEndpointExtraction.lean`
has exactly the same distinction. If its concentration set is empty, the
positive persistent window mass, actual full-strip realization and native
energy gap give a nonstationary strip paying the common charge. If the set
is nonempty, a concentration point pays the charge directly. That second
branch does not assert that the principal autonomous map is nonstationary.

Consequently, a charge supplied by an attached bubble cannot simply be
reported as positive energy of the underlying autonomous strip. Omitting
that entire charged profile is also not justified by the unit-scale
exhaustion conclusion. This audit does not claim that such a profile
actually occurs for the retained low-index sequence; it identifies the
additional exclusion or proof-order argument needed to discharge the
original nonstationarity clause. The separate same-witness class and
index obligations, followed by bubble exclusion, have not been proved by
the local deductions. They cannot be silently assumed here.

## Moving-window attachment also has a cost

`ordered_continuation_core` in
`JainFirst/Unconditional/ContinuationCentralEquationPassage/OrderedContinuationCore.lean`
accepts a sequence in one fixed `ContinuationStrip D` type and retains
one zero centre. Its signed endpoint realization has one fixed datum at
each end and fixed exact endpoint rays. The original infinite-neck
homotopy problem instead has two prescribed, moving transition windows
and three autonomous regions. The finite-neck problem still varies its
actual continuation datum before taking a limit.

The arbitrary-mass maximality lemma makes a finite marked-window
adaptation plausible. One must nevertheless retain both moving marks,
prove that every new centre escaping those marks has the correct actual
autonomous datum and boundary supports, supply the native unpunctured
full-strip realization and its uniform energy gap, and preserve the
same charged family under each common subsequence. None of the fixed
datum wrappers can be applied by changing only their type annotation.
The local family classification resolves the coefficient identification;
it does not by itself discharge the rest of that interface.

## Literature convention

The distinction agrees with the existing analytic sources. Salamon,
*Lectures on Floer homology*, Section 4.1, authored-preprint page 43,
separates extraction of a nonconstant rescaled sphere from the subsequent
full bubble-tree analysis. Frauenfelder--Zehmisch,
*Gromov compactness for holomorphic discs with totally real boundary
conditions*, arXiv:1403.6139v2, Sections 1.3 and 1.5, retain constant
components when the stability and nodal data require them. These
conventions do not supply a theorem that deletes a stationary principal
carrier while preserving the original homotopy action's exhaustion and
same-witness clauses.

Primary locators:

* <https://people.math.ethz.ch/~salamon/PREPRINTS/floer.pdf#page=43>
* <https://arxiv.org/pdf/1403.6139#page=3>

No additional action has been introduced or hidden inside a renamed
producer. The ordered extraction, matching, class/index and energy tasks
remain with their exact original scopes. The independent session's
reserved unbroken-convergence work was not duplicated.
