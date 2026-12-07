module

public import JainFirst.Native.StripAnalysis.TransverseModel
public import JainFirst.Native.BlockF2CompatibleStripInverse
public import TauCeti.Geometry.Symplectic.Lagrangian.TotallyReal
public import TauCeti.Geometry.Symplectic.Lagrangian.Constructions

/-! The compact cutoff core uses a fixed auxiliary constant model at
zero *normalized* weight. Its transverse pair is generated from one
actual Lagrangian plane and compatible ACS, so no additional endpoint
gap or new original weight is selected. -/

@[expose] public noncomputable section

open TauCeti
open scoped ENNReal

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open NativeInterface.V2 Native.StripAnalysis Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem exists_continuation_coreModel_of_one_actual_plane
    (σ : SymplecticForm V) (J : AlmostComplexStructure V) (P : Submodule ℝ V)
    (hJ : σ.Compatible J) (hP : σ.IsLagrangian P) :
    ∃ c : StripTransverseModel V, (stripConstantPrincipal (c.principal 0) 0 c.planes 4).IsInvertible := by
  let e := J.linearEquiv
  have he (v w : V) : (σ.transport e) v w = σ v w := by
    rw [SymplecticForm.transport_apply, ← hJ.invariant_apply (e.symm v) (e.symm w)]
    change σ (e (e.symm v)) (e (e.symm w)) = _
    rw [e.apply_symm_apply,e.apply_symm_apply]
  have hσ : σ.transport e = σ := by
    apply SymplecticForm.toBilinForm_injective
    ext v w
    exact he v w
  have hP' : σ.IsLagrangian (P.map J.toLinearMap) := by
    have H := hP.map_transport (e := e)
    rw [hσ] at H
    exact H
  have hTrans := hP.isIsotropic.disjoint_map_of_tames hJ.tames
  let c : StripTransverseModel V := ⟨σ,J,P,P.map J.toLinearMap,hJ,hP,hP',hTrans⟩
  obtain ⟨ε,hε,hInv⟩ := exists_smallWeight_stripConstantPrincipal_isInvertible hJ hP hP' hTrans
  exact ⟨c,hInv 0 (by simpa using hε)⟩

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
