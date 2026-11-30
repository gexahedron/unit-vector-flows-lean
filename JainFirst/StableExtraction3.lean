module

public import JainFirst.StableExtraction2
public import JainFirst.StableExtraction3Convergence
public import JainFirst.StableExtraction3Exhaustion
public import JainFirst.StableExtraction3PlaneLimit
public import JainFirst.StableExtraction3BoundedDisc
public import JainFirst.StableExtraction3Minimal

/-!
# Stable extraction: rescaled limits and the initial gradient bound

The boundary derivative transport is discharged in finite-set extraction.
Hofer normalization produces nonconstant smooth limits with embedded C¹
convergence, on the half-plane or on exhausting plane domains according to
normalized boundary distance. For a closed ambient form, the sphere gap
excludes the plane branch, and the half-plane compactifies to a full-area disc
with genuine automorphisms. This proves nonconstant C¹ component extraction.

Uniform value convergence also implies a uniform embedded first-derivative
bound without closedness or an area hypothesis. Uniform higher-order chart-jet
bounds remain open. Minimal-disc compactness for a closed form is reduced to
that explicit remaining premise; the frozen nonclosed card is not discharged.
-/

public noncomputable section
