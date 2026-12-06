module

public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonConstruction
public import JainFirst.Unconditional.CylindricalAlignedMembers.Readback
import all JainFirst.Floer.ContinuationCore
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Moving-boundary comparison families at the literal retained cylindrical member

The cylindrical datum in every endpoint collar is exactly
`retainedData hQ W p s b`.  The construction works for every supplied end
parameter `p` and cylindrical parameter `b`, hence in particular for the
parameters selected by the cylindrical regularity action.  It selects no new
height, end family, regular parameter, weight, frame, or cylindrical datum.

Only the projection equation outside the retained tight rectangle is used.
The original nonsplit perturbation in the central region is retained.  The
same full complex structure is used by every continuation parameter, so the
moving lower readback and the open end-neighbourhood readbacks follow from
those of the literal retained cylindrical member.

The test profiles belong to `WB := bufferedWindow W`.  The continuation
support/confinement rectangle is `window (WB.C + 3) (WB.H + 1)`; the ordinary
zero-Hamiltonian tight rectangle remains `window (WB.C + 2) WB.H`.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open JainFirst.Analysis JainFirst.Floer JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationData
  JainFirst.Native.Slice.Block.F3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "RD" => NativeCylindricalReindex.RemainingDart edge
local notation "Compact" => NativeCylindricalReindex.Compact edge
local notation "Icompact" => NativeCylindricalReindex.compactModel edge
local notation "Iedge" => NativeCylindricalAdmissible.Model RD
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "A" => retainedData hQ W p s b

/-- The exact selected datum has the exterior projection equation needed by
the comparison construction, uniformly in both original parameters. -/
theorem retained_exteriorSplit : ExteriorSplit WB A := by
  intro t x hx v
  exact NativeCylindricalAlignedAdmissible.ActualFamily.window_exterior_J
    (retainedFamily hQ W p s) b t x hx v

/-- Construct the comparison family in either direction at the literal
retained member.  Regularity is not needed to construct the family, and no
regular endpoint is selected a second time. -/
theorem exists_retained_family (forward : Bool) :
    Nonempty (Family G φ edge hRef upper hUpper hR WB s a A forward) :=
  exists_family G φ edge hRef upper hUpper hR WB s a A forward
    (retainedData_hamiltonian_zero hQ W s p b)
    (retained_exteriorSplit hQ W s p b)

/-- Both required directions use exactly the same supplied cylindrical
member and its complete endpoints. -/
theorem exists_retained_families :
    ∀ forward : Bool,
      Nonempty (Family G φ edge hRef upper hUpper hR WB s a A forward) :=
  exists_retained_family hQ W s p b

variable {s p b}

/-- Every continuation parameter preserves the complete moving lower
readback, including the planar factor and full-dart compact intertwining.
The retained lower structure is independent of `p`, `b`, and the continuation
parameter `c`. -/
theorem retained_family_lower_structure {forward : Bool}
    (K : Family G φ edge hRef upper hUpper hR WB s a A forward)
    (c : HilbertParameters) (s_len r y : ℝ) (x : Compact)
    (v : TangentSpace Iedge
      ((cobordismFixedPlanarParam
        (PlanarGraphContinuation.height (WB).outgoingProfile (WB).incomingProfile r) y,
          x.1), x.2)) :
    let q := ((cobordismFixedPlanarParam
      (PlanarGraphContinuation.height (WB).outgoingProfile (WB).incomingProfile r) y,
        x.1), x.2)
    (((K.family.data c).complexStructure.tangentEndomorphism ((s_len, 0), q) v).1.1 =
      Complex.I * v.1.1) ∧
    mfderiv Icompact (sphereProductModel (Dart E)) (NativeCylindricalReindex.assemble edge) x
      (((K.family.data c).complexStructure.tangentEndomorphism ((s_len, 0), q) v).1.2,
        ((K.family.data c).complexStructure.tangentEndomorphism ((s_len, 0), q) v).2) =
      (originalLower hRef upper hUpper a).toEndomorphism
        (NativeCylindricalReindex.assemble edge x)
        (mfderiv Icompact (sphereProductModel (Dart E))
          (NativeCylindricalReindex.assemble edge) x (v.1.2, v.2)) := by
  dsimp only
  rw [K.family.sameComplexStructure c]
  exact retainedData_moving_lower hQ W s p b r y x v

/-- On the original open neighbourhood of every complete end fibre, all
continuation members retain the exact full-dart final-frame complex
structure of the same original end-family member `Q.data p`.

This assertion is about the complex structure.  Compactly supported
Hamiltonian perturbations may be nonzero in the interior source core; the
full `H` and `J` endpoint collars are supplied by `K.family.exact_negative`
and `K.family.exact_positive`. -/
theorem retained_family_end_neighborhood_structure {forward : Bool}
    (K : Family G φ edge hRef upper hUpper hR WB s a A forward)
    (c : HilbertParameters) (s_len : ℝ) (i : Fin 3) (t : ℝ)
    {z : ℂ} (hz : z ∈ NativeCylindricalAdmissible.selectedEndNeighborhood WB i)
    (x : Compact) (v : TangentSpace Iedge ((z, x.1), x.2)) :
    let P := memberFinalData (Q := Q) p (endIndex edge s i)
    let q := ((z, x.1), x.2)
    (((K.family.data c).complexStructure.tangentEndomorphism ((s_len, t), q) v).1.1 =
      Complex.I * v.1.1) ∧
    mfderiv Icompact (sphereProductModel (Dart E)) (NativeCylindricalReindex.assemble edge) x
      (((K.family.data c).complexStructure.tangentEndomorphism ((s_len, t), q) v).1.2,
        ((K.family.data c).complexStructure.tangentEndomorphism ((s_len, t), q) v).2) =
      P.complexStructure.tangentEndomorphism
        (t, NativeCylindricalReindex.assemble edge x)
        (mfderiv Icompact (sphereProductModel (Dart E))
          (NativeCylindricalReindex.assemble edge) x (v.1.2, v.2)) := by
  dsimp only
  rw [K.family.sameComplexStructure c]
  exact (retainedData_original_end_neighborhood hQ W s p b i t hz x v).2

/-- Exact-fibre specialization of the preceding open-neighbourhood
readback, retaining the original labelled member and full end path. -/
theorem retained_family_end_fibre_structure {forward : Bool}
    (K : Family G φ edge hRef upper hUpper hR WB s a A forward)
    (c : HilbertParameters) (s_len : ℝ) (i : Fin 3) (t : ℝ)
    (x : Compact)
    (v : TangentSpace Iedge ((nativeCylindricalSelectedEndPoint WB i, x.1), x.2)) :
    let P := memberFinalData (Q := Q) p (endIndex edge s i)
    let q := ((nativeCylindricalSelectedEndPoint WB i, x.1), x.2)
    (((K.family.data c).complexStructure.tangentEndomorphism ((s_len, t), q) v).1.1 =
      Complex.I * v.1.1) ∧
    mfderiv Icompact (sphereProductModel (Dart E)) (NativeCylindricalReindex.assemble edge) x
      (((K.family.data c).complexStructure.tangentEndomorphism ((s_len, t), q) v).1.2,
        ((K.family.data c).complexStructure.tangentEndomorphism ((s_len, t), q) v).2) =
      P.complexStructure.tangentEndomorphism
        (t, NativeCylindricalReindex.assemble edge x)
        (mfderiv Icompact (sphereProductModel (Dart E))
          (NativeCylindricalReindex.assemble edge) x (v.1.2, v.2)) := by
  dsimp only
  rw [K.family.sameComplexStructure c]
  exact (retainedData_original_end hQ W s p b i t x v).2

/-- One affine bound controls the absolute curvature integral for every
continuation parameter and every full native moving-boundary solution.
The compact target and its confinement are supplied by the constructed
family itself; no energy or confined-carrier assumption is introduced. -/
theorem retained_family_curvature_bound {forward : Bool}
    (K : Family G φ edge hRef upper hUpper hR WB s a A forward) :
    ∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ ∀ (c : HilbertParameters)
      {input : HamiltonianChord A
        (movingLowerTrack G edge hRef upper hUpper WB a forward chordFinish)
        (upperBrane edge hR s).support}
      {output : HamiltonianChord A
        (movingLowerTrack G edge hRef upper hUpper WB a forward chordStart)
        (upperBrane edge hR s).support}
      (u : ContinuationStrip (K.family.data c)
        (movingLowerTrack G edge hRef upper hUpper WB a forward)
        (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
      (∫ z in Floer.openStrip,
        |(K.family.data c).curvature z (stripMap u.map z)|) ≤ B₀ + B₁ * ‖c‖ := by
  obtain ⟨B₀, B₁, hB₀, hB₁, hCurv⟩ :=
    K.family.curvature_bound (isCompact_cylindricalCompactPerturbationRegion edge WB)
  refine ⟨B₀, B₁, hB₀, hB₁, ?_⟩
  intro c input output u
  apply hCurv c (stripMap u.map) u.continuous_stripMap
  intro z _
  exact K.uniform_confinement c u (stripParameter z.1, chordParameter z.2)

/-- Fixing any nonnegative Hilbert-parameter radius gives one curvature
allowance for all moving-boundary solutions at all parameters in that ball.
Geometric area and its limit remain separate downstream obligations. -/
theorem retained_family_curvature_bound_on_ball {forward : Bool}
    (K : Family G φ edge hRef upper hUpper hR WB s a A forward)
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : HilbertParameters), ‖c‖ ≤ r →
      ∀ {input : HamiltonianChord A
          (movingLowerTrack G edge hRef upper hUpper WB a forward chordFinish)
          (upperBrane edge hR s).support}
        {output : HamiltonianChord A
          (movingLowerTrack G edge hRef upper hUpper WB a forward chordStart)
          (upperBrane edge hR s).support}
        (u : ContinuationStrip (K.family.data c)
          (movingLowerTrack G edge hRef upper hUpper WB a forward)
          (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
        (∫ z in Floer.openStrip,
          |(K.family.data c).curvature z (stripMap u.map z)|) ≤ B := by
  obtain ⟨B₀, B₁, hB₀, hB₁, hCurv⟩ := retained_family_curvature_bound hQ W K
  refine ⟨B₀ + B₁ * r, add_nonneg hB₀ (mul_nonneg hB₁ hr), ?_⟩
  intro c hc input output u
  exact (hCurv c u).trans (add_le_add_left (mul_le_mul_of_nonneg_left hc hB₁) B₀)

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
