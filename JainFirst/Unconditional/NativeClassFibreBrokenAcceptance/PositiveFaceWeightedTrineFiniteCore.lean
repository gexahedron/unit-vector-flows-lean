module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightReadback
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceMultiplicity

/-! The weighted contribution of a fixed finite positive class fibre for the
actual retained local-S configuration, using the two original strip-orbit weights. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
open JainFirst.Unconditional.NativeRetainedUnaryGeometry JainFirst.Unconditional.Gluing

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

section Trine

variable {K : Type} [Field K]
  {ε : ℝ}
  (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters) (d : PolygonDomain 1)
  (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
  (B : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators))

local notation "DG" => Trine.geometry F aL
local notation "JJ" => Trine.boundaryStructure
local notation "Mu" => Trine.boundaryMaslov
local notation "Lbl" => (![false,true] : Fin 2 → Bool)
local notation "xs" => unaryInputs DG false true input
local notation "Pos" => PositiveFacesOfClass DG JJ Mu Lbl xs output B
local notation "Pairs" => {t : UnaryIsolatedOrbitTriples DG false true input output //
  unaryIsolatedOrbitTripleClass t = B}

/-- The finite positive summand in the original local-S native class is exactly
the sum of products of the two original trine strip-orbit weights. -/
theorem trine_weighted_positive_class_contribution_finite
    (hFin : Finite Pos) :
    ∀ lam : Fin 3 → Kˣ,
      letI : Finite Pos := hFin
      letI : Fintype Pos := Fintype.ofFinite Pos
      letI : Fintype Pairs := Fintype.ofEquiv Pos (trine_positiveNativeFaceEquiv F aL d input output B).symm
      positiveNativeWeightedClassContribution (D := DG) (J := JJ) (μ := Mu) (a := false) (b := true)
        (input := input) (output := output) (B := B) (trineRetainedClassCharacter lam) =
          ∑ t : Pairs, (trineModuliWeight lam t.val.2.2.val : K) * (trineModuliWeight lam t.val.2.1.val : K) := by
  intro lam
  let : Finite Pos := hFin
  let : Fintype Pos := Fintype.ofFinite Pos
  let e := trine_positiveNativeFaceEquiv F aL d input output B
  let : Fintype Pairs := Fintype.ofEquiv Pos e.symm
  change positiveNativeWeightedClassContribution (D := DG) (J := JJ) (μ := Mu) (a := false) (b := true)
    (input := input) (output := output) (B := B) (trineRetainedClassCharacter lam) = _
  rw [positiveNativeWeightedClassContribution_eq_ordered _ e]
  unfold orderedNativeWeightedClassContribution
  refine Finset.sum_congr rfl (fun t _ ↦ ?_)
  rw [trineRetainedClassCharacter_orbit, trineRetainedClassCharacter_orbit]

end Trine


end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_weighted_positive_class_contribution_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_weighted_positive_class_contribution_finite
