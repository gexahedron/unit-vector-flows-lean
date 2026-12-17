module

public import JainFirst.Pairwise.NativeCylindricalGraphEndClasses
import all JainFirst.Floer.StripQuotientClass

/-!
# Actual cylindrical end counts from original full graph classes

The homeomorphisms are the constructed original graph-end identifications.
Naturality of their full signed integral classes descends to the original
translation quotient and the entire isolated carrier. Restricting one
chosen ambient evaluation along the literal full-dart inclusion therefore
gives exactly the actual finite cylindrical end counts. No equality to an
independently normalized evaluation or new finiteness assertion is used.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalGraph

open Floer Floer.SplitProduct Floer.V4 GraphTrace
  NativeCylindricalReindex NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)

section CompactQuotient

variable (P : StripData (sphereProductForm (Dart E)))
  (hP : ∀ t x, P.hamiltonian (t, x) = 0) (L₀ L₁ : Set (Dart E → UnitSphere))
  {input output : HamiltonianChord (compactData edge P)
    (compactSupport edge L₀) (compactSupport edge L₁)}

local notation "fi" => fullChord edge P hP L₀ L₁ input
local notation "fo" => fullChord edge P hP L₀ L₁ output

/-- Compact reindexing retains nonstationarity of the same original full strip. -/
theorem compactStrip_nonstationary (u : Strip P fi fo) (hu : u.Nonstationary) :
    (compactStrip edge P hP L₀ L₁ u).Nonstationary := by
  apply (fullStrip_nonstationary_iff edge P hP L₀ L₁ _).mp
  rwa [fullStrip_compactStrip]

/-- The inverse full-dart quotient map uses the original compact strip
representative and the unchanged real translation equivalence. -/
theorem moduliHomeomorph_symm_mk (u : Strip P fi fo) (hu : u.Nonstationary) :
    (moduliHomeomorph edge P hP L₀ L₁).symm (Quotient.mk _ ⟨u, hu⟩) =
      Quotient.mk _ ⟨compactStrip edge P hP L₀ L₁ u,
        compactStrip_nonstationary edge P hP L₀ L₁ u hu⟩ := rfl

end CompactQuotient

/-- Relabelling equal upper supports retains the underlying original
translation-quotient element of every isolated strip. -/
theorem upperIsolatedHomeomorph_val (D : StripData (compactForm edge))
    (L U U' : Set (Compact edge)) (h : U = U')
    {x y : HamiltonianChord D L U} (q : IsolatedStrip x y) :
    (upperIsolatedHomeomorph edge D L U U' h q).val =
      upperModuliHomeomorph edge D L U U' h q.val := by
  subst U'
  rfl

variable {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  (s : Finset E) (he : edge ∉ s) (a : Dart E → Vec3)
  (L₀ : Set (Dart E → UnitSphere))

local notation "Ambient" => CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)
local notation "A" => actualSharedData edge hRef upper hUpper s a
  (R * horizontalTraceRotation.im)
local notation "Q" => actualCompactEnds edge hRef upper hUpper s a
local notation "P" => originalFinalData hRef upper hUpper a
local notation "C₀" => compactSupport edge L₀
local notation "Rest" => remainingStage edge s

section Outgoing

variable {input output : HamiltonianChord (actualCompactEnds edge hRef upper hUpper s a 0)
  (compactSupport edge L₀) (compactSupport edge (originalUpper (R := R) edge s 0))}

local notation "hP₀" => originalFinalData_hamiltonian hRef upper hUpper a (endIndex edge s 0)
local notation "fi" => fullChord edge (P (endIndex edge s 0)) hP₀ L₀
  (originalUpper (R := R) edge s 0) input
local notation "fo" => fullChord edge (P (endIndex edge s 0)) hP₀ L₀
  (originalUpper (R := R) edge s 0) output
local notation "ai" => outgoingGraphChord edge hRef upper hUpper W s a L₀ input
local notation "ao" => outgoingGraphChord edge hRef upper hUpper W s a L₀ output

/-- The full original outgoing quotient class maps through the actual
full-dart fibre inclusion, including its original open chord endpoints. -/
theorem outgoingGraphModuli_polygonClass (q : StripModuli fi fo) :
    (outgoingGraphModuliHomeomorph edge hRef upper hUpper W s a L₀ q).polygonClass =
      outgoingEndClassMap edge W s L₀ q.polygonClass := by
  induction q using Quotient.inductionOn with
  | h u =>
    change (NativeCylindricalActualEnds.outgoingModuliHomeomorph edge hRef upper hUpper W s a C₀ Rest
      (upperModuliHomeomorph edge (Q 0) C₀ _ _ (outgoing_compactUpper edge W s).symm
        ((moduliHomeomorph edge (P (endIndex edge s 0)) hP₀ L₀
          (originalUpper (R := R) edge s 0)).symm (Quotient.mk _ u)))).polygonClass = _
    rw [moduliHomeomorph_symm_mk, upperModuliHomeomorph_mk]
    exact outgoingGraphStrip_polygonClass edge hRef upper hUpper W s a L₀ u.val

/-- The complete outgoing isolated carrier uses the same original
quotient homeomorphism, including the literal upper-support cast. -/
theorem outgoingGraphIsolatedHomeomorph_val (q : IsolatedStrip fi fo) :
    (outgoingGraphIsolatedHomeomorph edge hRef upper hUpper W s a L₀ q).val =
      outgoingGraphModuliHomeomorph edge hRef upper hUpper W s a L₀ q.val := by
  change NativeCylindricalActualEnds.outgoingModuliHomeomorph edge hRef upper hUpper W s a C₀ Rest
    ((upperIsolatedHomeomorph edge (Q 0) C₀ _ _ (outgoing_compactUpper edge W s).symm
      ((isolatedStripHomeomorph edge (P (endIndex edge s 0)) hP₀ L₀
        (originalUpper (R := R) edge s 0)).symm q)).val) = _
  rw [upperIsolatedHomeomorph_val]
  rfl

variable {Z K : Type} [AddCommGroup Z] [CommRing K]
  (eval : PolygonClass (TopCat.of (CobordismFixedBoundaryAmbient
      (RemainingDart edge → UnitSphere)))
    (stripLabels (cobordismFixedBoundaryLower W.outgoingProfile (compactSupport edge L₀))
      (cobordismFixedBoundaryUpper hR (remainingStage edge s))) →ₗ[ℤ] Z)
  (χ : Multiplicative Z →* Kˣ)

/-- Restriction of the same original outgoing ambient evaluation to the
original full graph labels, through the literal full-dart inclusion. -/
def outgoingFullEndEvaluation :
    PolygonClass (TopCat.of (Dart E → UnitSphere))
      (stripLabels L₀ (originalUpper (R := R) edge s 0)) →ₗ[ℤ] Z :=
  eval.comp (outgoingEndClassMap edge W s L₀).hom

theorem outgoingGraphModuli_weight (q : StripModuli fi fo) :
    (χ (Multiplicative.ofAdd
      (eval (outgoingGraphModuliHomeomorph edge hRef upper hUpper W s a L₀ q).polygonClass)) : K) =
      (χ (Multiplicative.ofAdd ((outgoingFullEndEvaluation edge W s L₀ eval) q.polygonClass)) : K) := by
  rw [outgoingGraphModuli_polygonClass]
  rfl

/-- Exact equality of the complete outgoing finite weighted counts,
with the common ambient evaluation restricted to original full graph classes. -/
theorem outgoingFullEnd_weighted_count [Fintype (IsolatedStrip fi fo)]
    [Fintype (IsolatedStrip ai ao)] :
    (∑ q : IsolatedStrip ai ao, (χ (Multiplicative.ofAdd (eval q.val.polygonClass)) : K)) =
      ∑ q : IsolatedStrip fi fo,
        (χ (Multiplicative.ofAdd ((outgoingFullEndEvaluation edge W s L₀ eval) q.val.polygonClass)) : K) := by
  let e := (outgoingGraphIsolatedHomeomorph edge hRef upper hUpper W s a L₀
    (input := input) (output := output)).toEquiv
  calc
    _ = ∑ q : IsolatedStrip fi fo,
        (χ (Multiplicative.ofAdd (eval (e q).val.polygonClass)) : K) := (e.sum_comp _).symm
    _ = _ := Finset.sum_congr rfl fun q _ ↦ by
      change (χ (Multiplicative.ofAdd
        (eval (outgoingGraphIsolatedHomeomorph edge hRef upper hUpper W s a L₀ q).val.polygonClass)) : K) = _
      rw [outgoingGraphIsolatedHomeomorph_val]
      exact outgoingGraphModuli_weight edge hRef upper hUpper W s a L₀ eval χ q.val

/-- The full actual outgoing cylindrical count is defined from
finiteness of its original full graph end alone. -/
def outgoingFullEndWeightedCount [Fintype (IsolatedStrip fi fo)] : K := by
  letI : Fintype (IsolatedStrip ai ao) := Fintype.ofEquiv _
    (outgoingGraphIsolatedHomeomorph edge hRef upper hUpper W s a L₀).toEquiv
  exact ∑ q : IsolatedStrip ai ao, (χ (Multiplicative.ofAdd (eval q.val.polygonClass)) : K)

theorem outgoingFullEndWeightedCount_eq [Fintype (IsolatedStrip fi fo)] :
    outgoingFullEndWeightedCount edge hRef upper hUpper W s a L₀
      (input := input) (output := output) eval χ =
      ∑ q : IsolatedStrip fi fo,
        (χ (Multiplicative.ofAdd ((outgoingFullEndEvaluation edge W s L₀ eval) q.val.polygonClass)) : K) := by
  let : Fintype (IsolatedStrip ai ao) := Fintype.ofEquiv _
    (outgoingGraphIsolatedHomeomorph edge hRef upper hUpper W s a L₀
      (input := input) (output := output)).toEquiv
  exact outgoingFullEnd_weighted_count edge hRef upper hUpper W s a L₀ eval χ

end Outgoing

section Incoming

variable (i : Fin 2)
  {input output : HamiltonianChord (actualCompactEnds edge hRef upper hUpper s a i.succ)
    (compactSupport edge L₀) (compactSupport edge (originalUpper (R := R) edge s i.succ))}

local notation "hPᵢ" => originalFinalData_hamiltonian hRef upper hUpper a (endIndex edge s i.succ)
local notation "fi" => fullChord edge (P (endIndex edge s i.succ)) hPᵢ L₀
  (originalUpper (R := R) edge s i.succ) input
local notation "fo" => fullChord edge (P (endIndex edge s i.succ)) hPᵢ L₀
  (originalUpper (R := R) edge s i.succ) output
local notation "ai" => incomingGraphChord edge hRef upper hUpper W s he a L₀ i input
local notation "ao" => incomingGraphChord edge hRef upper hUpper W s he a L₀ i output

/-- Both complete incoming diagonal quotients retain the original
integral signed class through their actual full-dart fibre inclusions. -/
theorem incomingGraphModuli_polygonClass (q : StripModuli fi fo) :
    (incomingGraphModuliHomeomorph edge hRef upper hUpper W s he a L₀ i q).polygonClass =
      incomingEndClassMap edge W s he L₀ i q.polygonClass := by
  induction q using Quotient.inductionOn with
  | h u =>
    change (NativeCylindricalActualEnds.incomingModuliHomeomorph edge hRef upper hUpper W s a C₀ Rest i
      (upperModuliHomeomorph edge (Q i.succ) C₀ _ _ (incoming_compactUpper edge W s he i).symm
        ((moduliHomeomorph edge (P (endIndex edge s i.succ)) hPᵢ L₀
          (originalUpper (R := R) edge s i.succ)).symm (Quotient.mk _ u)))).polygonClass = _
    rw [moduliHomeomorph_symm_mk, upperModuliHomeomorph_mk]
    exact incomingGraphStrip_polygonClass edge hRef upper hUpper W s he a L₀ i u.val

/-- Each original incoming isolated carrier lies over the same actual
translation quotient after the literal upper-support relabelling. -/
theorem incomingGraphIsolatedHomeomorph_val (q : IsolatedStrip fi fo) :
    (incomingGraphIsolatedHomeomorph edge hRef upper hUpper W s he a L₀ i q).val =
      incomingGraphModuliHomeomorph edge hRef upper hUpper W s he a L₀ i q.val := by
  change NativeCylindricalActualEnds.incomingModuliHomeomorph edge hRef upper hUpper W s a C₀ Rest i
    ((upperIsolatedHomeomorph edge (Q i.succ) C₀ _ _ (incoming_compactUpper edge W s he i).symm
      ((isolatedStripHomeomorph edge (P (endIndex edge s i.succ)) hPᵢ L₀
        (originalUpper (R := R) edge s i.succ)).symm q)).val) = _
  rw [upperIsolatedHomeomorph_val]
  rfl

variable {Z K : Type} [AddCommGroup Z] [CommRing K]
  (eval : PolygonClass (TopCat.of (CobordismFixedBoundaryAmbient
      (RemainingDart edge → UnitSphere)))
    (stripLabels (cobordismFixedBoundaryLower W.incomingProfile (compactSupport edge L₀))
      (cobordismFixedBoundaryUpper hR (remainingStage edge s))) →ₗ[ℤ] Z)
  (χ : Multiplicative Z →* Kˣ)

/-- Restrict one common incoming ambient evaluation to either actual
original full graph end, without choosing an independent normalization. -/
def incomingFullEndEvaluation :
    PolygonClass (TopCat.of (Dart E → UnitSphere))
      (stripLabels L₀ (originalUpper (R := R) edge s i.succ)) →ₗ[ℤ] Z :=
  eval.comp (incomingEndClassMap edge W s he L₀ i).hom

theorem incomingGraphModuli_weight (q : StripModuli fi fo) :
    (χ (Multiplicative.ofAdd
      (eval (incomingGraphModuliHomeomorph edge hRef upper hUpper W s he a L₀ i q).polygonClass)) : K) =
      (χ (Multiplicative.ofAdd ((incomingFullEndEvaluation edge W s he L₀ i eval) q.polygonClass)) : K) := by
  rw [incomingGraphModuli_polygonClass]
  rfl

/-- The exact original finite count in each incoming diagonal block
equals its full graph end count with the restricted common ambient weight. -/
theorem incomingFullEnd_weighted_count [Fintype (IsolatedStrip fi fo)]
    [Fintype (IsolatedStrip ai ao)] :
    (∑ q : IsolatedStrip ai ao, (χ (Multiplicative.ofAdd (eval q.val.polygonClass)) : K)) =
      ∑ q : IsolatedStrip fi fo,
        (χ (Multiplicative.ofAdd ((incomingFullEndEvaluation edge W s he L₀ i eval) q.val.polygonClass)) : K) := by
  let e := (incomingGraphIsolatedHomeomorph edge hRef upper hUpper W s he a L₀ i
    (input := input) (output := output)).toEquiv
  calc
    _ = ∑ q : IsolatedStrip fi fo,
        (χ (Multiplicative.ofAdd (eval (e q).val.polygonClass)) : K) := (e.sum_comp _).symm
    _ = _ := Finset.sum_congr rfl fun q _ ↦ by
      change (χ (Multiplicative.ofAdd
        (eval (incomingGraphIsolatedHomeomorph edge hRef upper hUpper W s he a L₀ i q).val.polygonClass)) : K) = _
      rw [incomingGraphIsolatedHomeomorph_val]
      exact incomingGraphModuli_weight edge hRef upper hUpper W s he a L₀ i eval χ q.val

/-- The entire actual incoming diagonal count is defined from the
finite original full graph end carrier alone. -/
def incomingFullEndWeightedCount [Fintype (IsolatedStrip fi fo)] : K := by
  letI : Fintype (IsolatedStrip ai ao) := Fintype.ofEquiv _
    (incomingGraphIsolatedHomeomorph edge hRef upper hUpper W s he a L₀ i).toEquiv
  exact ∑ q : IsolatedStrip ai ao, (χ (Multiplicative.ofAdd (eval q.val.polygonClass)) : K)

theorem incomingFullEndWeightedCount_eq [Fintype (IsolatedStrip fi fo)] :
    incomingFullEndWeightedCount edge hRef upper hUpper W s he a L₀ i
      (input := input) (output := output) eval χ =
      ∑ q : IsolatedStrip fi fo,
        (χ (Multiplicative.ofAdd ((incomingFullEndEvaluation edge W s he L₀ i eval) q.val.polygonClass)) : K) := by
  let : Fintype (IsolatedStrip ai ao) := Fintype.ofEquiv _
    (incomingGraphIsolatedHomeomorph edge hRef upper hUpper W s he a L₀ i
      (input := input) (output := output)).toEquiv
  exact incomingFullEnd_weighted_count edge hRef upper hUpper W s he a L₀ i eval χ

end Incoming

end JainFirst.Pairwise.NativeCylindricalGraph
