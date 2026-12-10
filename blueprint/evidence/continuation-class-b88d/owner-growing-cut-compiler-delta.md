# Owner compiler repair: growing full-cut endpoint geometry

Source: OriginalGrowingCutProbeGeometry.lean.
Before: 2ed1abcf33bf999de5b101fab9ac5e2af4fcc3c5.
After: cc535621df6505d80fe138ab27227afa5938656a.

The repair follows the live92ddb diagnostic from run48609328538,
job149377015137. A complete terminal raw-log binding is pending.

Exact changes:
1. Add the normal implementation import of
   JainFirst.Unconditional.ContinuationBreakingPreglue.Coordinates.
   Qualify the four uses of the existing public
   ContinuationBreakingPreglue.stripParameter_strictMono.le_iff_le.
   The original public theorem and its namespace were read in the
   actual defining source, Git blob770c135374c368da3e083e253de6cb78110927c3.
   This avoids relying on the unrelated private Floer helper.
2. Add Function.comp_def to the existing one_div simpa proving
   inverse-radius convergence. It exposes the same composition as the
   expected explicit lambda.
3. Add Function.comp_def to the existing abs_zero simpa for the actual
   parent's refined signed scale. No limit or selector changes.
4. Insert whitespace in the three body occurrences of an absolute-value
   closing bar immediately followed by multiplication. The intended
   real expression is unchanged; the parser no longer sees the |* token.

All three public theorem types were mechanically compared and are
byte-identical. All guards are unchanged. The private growth estimate,
the signed lower/upper geometric inequalities, actual source strip and
full exteriors, the common slow-radius condition, and the original
parent-coordinate limit are mathematically unchanged. No assumptions,
admitted facts, linter suppression, or guard weakening was added.

This is an owner repair note, not independent approval or a compiler
pass. The exact new blob has been sent for independent review and must
pass the ordinary strict build and exhaustive-origin audit.
