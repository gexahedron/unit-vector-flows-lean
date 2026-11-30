module

public import JainFirst.Native.StripAnalysis.TransverseModel
public import TauCeti.Geometry.Symplectic.Lagrangian.TotallyReal

/-!
# A fixed transverse model from a single compatible Lagrangian plane

The second boundary plane is the complex image of the first. The same core
model can be used for every strip while the end models run over the fixed
finite list of chords.
-/

public noncomputable section

open Module TauCeti

namespace JainFirst.Native.StripAnalysis.StripTransverseModel

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : AlmostComplexStructure V} {L : Submodule ℝ V}

/-- The compatible complex image of a Lagrangian plane is Lagrangian. -/
theorem isLagrangian_map_complex (hJ : ω.Compatible J) (hL : ω.IsLagrangian L) :
    ω.IsLagrangian (L.map J.toLinearMap) := by
  have hI : ω.IsIsotropic (L.map J.toLinearMap) := by
    apply SymplecticForm.isIsotropic_iff.2
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    exact (hJ.invariant_apply v w).trans (SymplecticForm.isIsotropic_iff.1 hL.isIsotropic v hv w hw)
  apply hI.isLagrangian_of_finrank
  rw [← (Submodule.equivMapOfInjective J.toLinearMap J.injective L).finrank_eq]
  exact hL.two_mul_finrank

/-- Fixed transverse comparison pair (L, J L) for compact-core charts. -/
def orthogonalCore (hJ : ω.Compatible J) (hL : ω.IsLagrangian L) : StripTransverseModel V where
  form := ω
  complexStructure := J
  lowerPlane := L
  upperPlane := L.map J.toLinearMap
  compatible := hJ
  lowerLagrangian := hL
  upperLagrangian := isLagrangian_map_complex hJ hL
  transverse := hL.isIsotropic.disjoint_map_of_tames hJ.tames

end JainFirst.Native.StripAnalysis.StripTransverseModel
