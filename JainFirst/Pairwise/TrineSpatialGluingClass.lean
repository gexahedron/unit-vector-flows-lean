module

public import JainFirst.Pairwise.TrineSpatialGluingClassClocks
public import JainFirst.Pairwise.TrineHeightSelectedConservation
public import JainFirst.Floer.StripBreakClassConservation
import all JainFirst.Floer.SignedSquareHomotopy
import all JainFirst.Floer.SignedSquareReparametrization
import all JainFirst.Floer.StripClassConcatenation

/-!
# The signed relative class of the literal trine preglue

The actual comparison clock and the neighborhood retractions of the two
original branes construct a homotopy to the genuine sewn square. It
preserves each curved boundary and fixes both entire exterior chord paths.
Longitudinal reparametrization and signed square subdivision then give
the sum of the two original integral classes, in their source order.
-/

public noncomputable section

open CategoryTheory Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "CI" => ChordInterval
local notation "Square" => CI × CI
local notation "Labels" => stripLabels globalTrine globalEquators

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}

/-- The literal preglue, after a constructed end-fixing length clock,
is homotopic to the actual sewn square through maps with the two original
curved boundary conditions and the full exterior chord paths fixed. -/
theorem eventually_trinePreglue_relative_concatenation
    (u : Strip D middle output) (v : Strip D input middle) (ψ : Chart)
    (hm : middle.val chordStart ∈ ψ.source) (hzero : ψ (middle.val chordStart) = 0) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ m : C(Square,P),
      EqOn (stripMap m)
        (chordFlowChartPreglue D isSymplectic_trineProductForm u v ψ ℓ) Floer.closedStrip →
      (∀ t : CI, m (chordStart,t) = output.val t) →
      (∀ t : CI, m (chordFinish,t) = input.val t) →
      (∀ s : CI, m (s,chordStart) ∈ globalTrine) →
      (∀ s : CI, m (s,chordFinish) ∈ globalEquators) →
      ∃ q : C(CI,CI), q 0 = 0 ∧ q 1 = 1 ∧
        ∃ H : (m.comp (squareLengthReparam q)).Homotopy (u.concatenationMap v),
          (∀ τ s, H (τ,(s,0)) ∈ globalTrine) ∧
          (∀ τ s, H (τ,(s,1)) ∈ globalEquators) ∧
          (∀ τ t, H (τ,(0,t)) = output.val t) ∧
          (∀ τ t, H (τ,(1,t)) = input.val t) := by
  obtain ⟨n,⟨retracts⟩⟩ := exists_trineSquareNeighborhoodRetracts
  obtain ⟨ε,hε,hHomotopy⟩ := retracts.exists_pos_fixed_end_homotopy
    isCompact_globalTrine isCompact_globalEquators
  filter_upwards [eventually_trinePreglue_close_concatenation u v ψ hm hzero hε]
    with ℓ hClock m hmap hOut hIn hLower hUpper
  obtain ⟨q,hq₀,hq₁,hClose⟩ := hClock m hmap hOut hIn
  let W := m.comp (squareLengthReparam q)
  have hW₀ (s : CI) : W (s,0) ∈ globalTrine := hLower (q s)
  have hW₁ (s : CI) : W (s,1) ∈ globalEquators := hUpper (q s)
  obtain ⟨H,hL,hU,hFixed⟩ := hHomotopy W (u.concatenationMap v) hW₀ hW₁
    (u.concatenationMap_lower v) (u.concatenationMap_upper v)
    ((ContinuousMap.dist_lt_iff hε).mp hClose)
  have hWout (t : CI) : W (0,t) = output.val t := by
    change m (q 0,t) = _
    rw [hq₀]
    exact hOut t
  have hWin (t : CI) : W (1,t) = input.val t := by
    change m (q 1,t) = _
    rw [hq₁]
    exact hIn t
  refine ⟨q,hq₀,hq₁,H,hL,hU,?_,?_⟩
  · intro τ t
    exact (hFixed 0 (fun t ↦ (hWout t).trans (u.concatenationMap_start v t).symm)
      τ t).trans (hWout t)
  · intro τ t
    exact (hFixed 1 (fun t ↦ (hWin t).trans (u.concatenationMap_finish v t).symm)
      τ t).trans (hWin t)

/-- Actual pregluing has the sum of the two signed integral classes.
The left strip runs from the exterior output to the matching chord in
the compact-square convention; the right strip follows it. -/
theorem eventually_trinePreglue_signedSquareClass_eq_add
    (u : Strip D middle output) (v : Strip D input middle) (ψ : Chart)
    (hm : middle.val chordStart ∈ ψ.source) (hzero : ψ (middle.val chordStart) = 0) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ (m : C(Square,P))
      (_hmap : EqOn (stripMap m)
        (chordFlowChartPreglue D isSymplectic_trineProductForm u v ψ ℓ) Floer.closedStrip)
      (_hOut : ∀ t : CI, m (chordStart,t) = output.val t)
      (_hIn : ∀ t : CI, m (chordFinish,t) = input.val t)
      (hLower : ∀ s : CI, m (s,chordStart) ∈ globalTrine)
      (hUpper : ∀ s : CI, m (s,chordFinish) ∈ globalEquators),
      signedSquareClass Labels false true m hLower hUpper = u.polygonClass+v.polygonClass := by
  filter_upwards [eventually_trinePreglue_relative_concatenation u v ψ hm hzero]
    with ℓ hℓ m hmap hOut hIn hLower hUpper
  obtain ⟨q,hq₀,hq₁,H,hL,hU,hO,hI⟩ := hℓ m hmap hOut hIn hLower hUpper
  have hClass := signedSquareClass_eq_of_fixed_end_homotopy Labels false true
    (m.comp (squareLengthReparam q)) (u.concatenationMap v)
    (fun s ↦ hLower (q s)) (fun s ↦ hUpper (q s))
    (u.concatenationMap_lower v) (u.concatenationMap_upper v)
    H output.val input.val hL hU hO hI
  have hReparam := signedSquareClass_length_reparam Labels false true m hLower hUpper q hq₀ hq₁
  have hSewn : signedSquareClass Labels false true (u.concatenationMap v)
      (u.concatenationMap_lower v) (u.concatenationMap_upper v) =
      u.polygonClass+v.polygonClass := by
    rw [← openSquareClass_eq_signedSquareClass]
    exact u.concatenationClass_eq_add v
  exact hReparam.symm.trans (hClass.trans hSewn)

end JainFirst.Pairwise.TrineAmbient
