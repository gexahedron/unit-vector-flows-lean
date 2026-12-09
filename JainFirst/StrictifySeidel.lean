module

public import JainFirst.StrictifySeidelBarLimit
public import JainFirst.StrictifySeidelCategoryLimit
public import JainFirst.StrictifySeidelFunctor

/-!
# Checked components of Seidel's strictification recursion

The imported modules contain the literal coordinate cochains (2.4), their parity degrees,
the finite unit conditions, unsigned bar inversion and conjugation, and arity-wise limits
of coordinate changes and category structures. They also identify invertible unary
components with equivalences on Hom cohomology.

This module does not assert Seidel's strictification theorem. The path-compatible
transport to a full parity functor and the single-step calculation (2.5) remain to be
proved. The categorical limit takes an explicit sequence of actual A∞ structures and
explicit finite-stage unit conditions. No general bar comparison or split-generation
conclusion is asserted here.
-/

public noncomputable section
