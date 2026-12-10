# Sixth geometry compiler repair

**Uncompiled candidate, based on the original486119 failure.**

The actual geometric coefficient bridge requires explicit frozen principal and zeroth families. Its geometrical source domain is Floer.closedStrip, matching the retained coordinate and frame APIs. Two private evaluation helpers also receive only the hypotheses Lean reported as used. The exact inverse of these three repairs restores the old source byte-for-byte.

No actual chart, state, parameter, weight, finite coefficient, physical equation or frame derivative changes. The auxiliary frozen datum is still used only at one source point; no global solution of that datum is asserted. Original fresh/audit acceptance remains pending.
