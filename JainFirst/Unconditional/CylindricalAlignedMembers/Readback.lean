module

public import JainFirst.Unconditional.CylindricalAlignedMembers.Construction
public import JainFirst.Pairwise.NativeCylindricalAlignedWindow

/-! Literal end and lower-boundary readbacks, and one confinement rectangle,
on the SAME retained two-parameter family constructed from the actual Q. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalAlignedMembers

open JainFirst.Analysis JainFirst.Floer JainFirst.Pairwise.GraphTrace JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Unconditional.CylindricalEndData JainFirst.Native.Slice.Block.F3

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
local notation "Target" => NativeCylindricalAdmissible.Target RD
local notation "Iedge" => NativeCylindricalAdmissible.Model RD
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "F" => retainedFamily hQ W p s
local notation "A" => retainedData hQ W p s b

theorem retainedData_hamiltonian_zero (t : ℝ) (x : Target) :
    (A).hamiltonian (t, x) = 0 :=
  NativeCylindricalAlignedAdmissible.ActualFamily.hamiltonian_zero F b t x

/-- The complete original end equation of Q(p), in full-dart coordinates,
is retained at every selected end fibre of the same cylindrical member. -/
theorem retainedData_original_end (i : Fin 3) (t : ℝ) (x : Compact)
    (v : TangentSpace Iedge ((nativeCylindricalSelectedEndPoint WB i, x.1), x.2)) :
    let P := memberFinalData (Q := Q) p (endIndex edge s i)
    let q := ((nativeCylindricalSelectedEndPoint WB i, x.1), x.2)
    (A).hamiltonian (t, q) =
        P.hamiltonian (t, NativeCylindricalReindex.assemble edge x) ∧
      ((A).complexStructure.tangentEndomorphism (t, q) v).1.1 = Complex.I * v.1.1 ∧
      mfderiv Icompact (sphereProductModel (Dart E)) (NativeCylindricalReindex.assemble edge) x
        (((A).complexStructure.tangentEndomorphism (t, q) v).1.2,
          ((A).complexStructure.tangentEndomorphism (t, q) v).2) =
        P.complexStructure.tangentEndomorphism
          (t, NativeCylindricalReindex.assemble edge x)
          (mfderiv Icompact (sphereProductModel (Dart E))
            (NativeCylindricalReindex.assemble edge) x (v.1.2, v.2)) := by
  have h := NativeCylindricalAlignedAdmissible.ActualFamily.at_original_end F b i t x v
  simpa only [memberFinal_eq hQ] using h

/-- The entire original end equation is retained on the open neighbourhood
`selectedEndNeighborhood`, which contains the complete selected end fibre.
The openness and containment are the existing geometric neighbourhood lemmas. -/
theorem retainedData_original_end_neighborhood (i : Fin 3) (t : ℝ)
    {z : ℂ} (hz : z ∈ NativeCylindricalAdmissible.selectedEndNeighborhood WB i)
    (x : Compact) (v : TangentSpace Iedge ((z, x.1), x.2)) :
    let P := memberFinalData (Q := Q) p (endIndex edge s i)
    let q := ((z, x.1), x.2)
    (A).hamiltonian (t, q) =
        P.hamiltonian (t, NativeCylindricalReindex.assemble edge x) ∧
      ((A).complexStructure.tangentEndomorphism (t, q) v).1.1 = Complex.I * v.1.1 ∧
      mfderiv Icompact (sphereProductModel (Dart E)) (NativeCylindricalReindex.assemble edge) x
        (((A).complexStructure.tangentEndomorphism (t, q) v).1.2,
          ((A).complexStructure.tangentEndomorphism (t, q) v).2) =
        P.complexStructure.tangentEndomorphism
          (t, NativeCylindricalReindex.assemble edge x)
          (mfderiv Icompact (sphereProductModel (Dart E))
            (NativeCylindricalReindex.assemble edge) x (v.1.2, v.2)) := by
  dsimp only
  have h := NativeCylindricalAlignedAdmissible.ActualFamily.at_end_neighborhood
    F b i t hz x v
  refine ⟨?_, congrArg (fun w ↦ w.1.1) h, ?_⟩
  · rw [retainedData_hamiltonian_zero]
    rfl
  · rw [h]
    change mfderiv Icompact (sphereProductModel (Dart E))
      (NativeCylindricalReindex.assemble edge) x
      ((NativeCylindricalAligned.actualCompactEnds edge (references hQ p) s a i).complexStructure.tangentEndomorphism (t, x) (v.1.2, v.2)) = _
    rw [memberCompactEnds_eq hQ]
    exact compactData_intertwines edge
      (memberFinalData (Q := Q) p (endIndex edge s i)) t x (v.1.2, v.2)

/-- The full moving lower boundary reads back to one fixed original lower
structure, independent of BOTH end-family and cylindrical parameters. -/
theorem retainedData_moving_lower (r y : ℝ) (x : Compact)
    (v : TangentSpace Iedge
      ((cobordismFixedPlanarParam
        (PlanarGraphContinuation.height (WB).outgoingProfile (WB).incomingProfile r) y, x.1), x.2)) :
    let q := ((cobordismFixedPlanarParam
      (PlanarGraphContinuation.height (WB).outgoingProfile (WB).incomingProfile r) y, x.1), x.2)
    ((A).complexStructure.tangentEndomorphism (0, q) v).1.1 = Complex.I * v.1.1 ∧
    mfderiv Icompact (sphereProductModel (Dart E)) (NativeCylindricalReindex.assemble edge) x
      (((A).complexStructure.tangentEndomorphism (0, q) v).1.2,
        ((A).complexStructure.tangentEndomorphism (0, q) v).2) =
      (originalLower hRef upper hUpper a).toEndomorphism
        (NativeCylindricalReindex.assemble edge x)
        (mfderiv Icompact (sphereProductModel (Dart E))
          (NativeCylindricalReindex.assemble edge) x (v.1.2, v.2)) := by
  refine ⟨?_, ?_⟩
  · exact congrArg (fun w ↦ w.1.1)
      (NativeCylindricalAlignedAdmissible.ActualFamily.at_moving_lower F b r y x v)
  · have h := NativeCylindricalAlignedAdmissible.ActualFamily.moving_lower_intertwines
      F b r y x v
    rw [NativeCylindricalAligned.originalLower_eq (references hQ p)
      (.seed hRef upper hUpper) rfl a] at h
    exact h

/-- The same preselected rectangle contains the whole ordinary-strip
carrier for both parameters and every intervening lower graph. -/
theorem retainedData_strip_mem_commonWindow
    (P' : Set Compact) (rest : Set (RD → UnitSphere))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    {input output : HamiltonianChord A
      (cobordismFixedBoundaryLower (NativeCylindricalAdmissible.movingProfile WB r) P')
      (cobordismFixedBoundaryUpper hR rest)} (u : Strip A input output) :
    ∀ q, (u.map q).1.1 ∈ NativeCylindricalAdmissible.commonWindow WB :=
  NativeCylindricalAlignedAdmissible.ActualFamily.strip_mem_commonWindow F b P' rest hr u

end JainFirst.Unconditional.CylindricalAlignedMembers
