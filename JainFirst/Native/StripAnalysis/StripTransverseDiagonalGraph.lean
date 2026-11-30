module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Geometry.Symplectic.CompatibleMetric
public import TauCeti.Geometry.Symplectic.Lagrangian.TotallyReal

/-!
# Spectral coordinates for an actual transverse Lagrangian pair

Projection onto the complex image of the lower plane identifies the upper plane with the
graph of a real symmetric operator. Its orthonormal eigenvectors are the simultaneous
rotation axes of the two given planes.
-/

public noncomputable section

open Filter Function Module Set TauCeti
open scoped RealInnerProductSpace

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : AlmostComplexStructure V}
  {L U : Submodule ℝ V}

/-- For the compatible Hilbert metric the complex image of a Lagrangian plane is its
real orthogonal complement. -/
theorem lagrangian_map_complex_eq_orthogonal
    (hM : ∀ v w : V, ⟪v, w⟫ = ω v (J w)) (hL : ω.IsLagrangian L) :
    L.map J.toLinearMap = Lᗮ := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, hv, rfl⟩
    rw [Submodule.mem_orthogonal]
    intro w hw
    change ⟪w, J v⟫ = 0
    rw [hM, J.apply_apply]
    change ω.toBilinForm w (-v) = 0
    have hz := SymplecticForm.isIsotropic_iff.mp hL.isIsotropic w hw v hv
    change ω.toBilinForm w v = 0 at hz
    rw [map_neg, hz, neg_zero]
  · have hrank := (Submodule.equivMapOfInjective J.toLinearMap J.injective L).finrank_eq
    have horth := L.finrank_add_finrank_orthogonal
    have hLrank := hL.two_mul_finrank
    omega

/-- Diagonalize the graph of the upper plane in a genuine orthonormal basis of the lower
plane for the compatible metric. All lower and upper vectors are in the original fibre. -/
theorem exists_transverse_lagrangian_diagonal_graph
    (hJ : ω.Compatible J) (hM : ∀ v w : V, ⟪v, w⟫ = ω v (J w))
    (hL : ω.IsLagrangian L) (hU : ω.IsLagrangian U) (hLU : Disjoint L U)
    {n : ℕ} (hn : Module.finrank ℝ L = n) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ L) (ev : Fin n → ℝ),
      Submodule.span ℝ (range (fun i ↦ ev i • (b i : V) + J (b i : V))) = U := by
  classical
  have hOrth : L.map J.toLinearMap = Lᗮ := lagrangian_map_complex_eq_orthogonal hM hL
  have hDim : Module.finrank ℝ U = Module.finrank ℝ Lᗮ := by
    have h₁ := hU.two_mul_finrank
    have h₂ := hL.two_mul_finrank
    have h₃ := L.finrank_add_finrank_orthogonal
    omega
  let j₀ : L →ₗ[ℝ] Lᗮ := (J.toLinearMap ∘ₗ L.subtype).codRestrict Lᗮ
    (fun v ↦ hOrth ▸ Submodule.mem_map_of_mem v.property)
  have hjInj : Injective j₀ := fun v w h ↦ Subtype.ext (J.injective (congrArg Subtype.val h))
  have hjSur : Surjective j₀ := by
    intro w
    obtain ⟨v, hv, hw⟩ : (w : V) ∈ L.map J.toLinearMap := hOrth.symm ▸ w.property
    exact ⟨⟨v, hv⟩, Subtype.ext hw⟩
  let j : L ≃ₗ[ℝ] Lᗮ := LinearEquiv.ofBijective j₀ ⟨hjInj, hjSur⟩
  have hj (v : L) : (j v : V) = J v := rfl
  let P : U →ₗ[ℝ] Lᗮ := (Lᗮ.orthogonalProjectionOnto).toLinearMap ∘ₗ U.subtype
  have hPker : LinearMap.ker P = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro w hw
    have hw' : P w = 0 := LinearMap.mem_ker.mp hw
    have hProj : Lᗮ.starProjection (w : V) = 0 := congrArg Subtype.val hw'
    have hval : (w : V) = L.starProjection (w : V) := by
      rw [Submodule.starProjection_orthogonal_val, sub_eq_zero] at hProj
      exact hProj
    have hwL : (w : V) ∈ L := hval.symm ▸ (L.orthogonalProjectionOnto (w : V)).property
    exact Subtype.ext ((Submodule.disjoint_def.mp hLU) (w : V) hwL w.property)
  have hPi : Injective P := LinearMap.ker_eq_bot.mp hPker
  have hPs : Surjective P := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hPi
  let Q := LinearEquiv.ofBijective P ⟨hPi, hPs⟩
  let e : L ≃ₗ[ℝ] U := j.trans Q.symm
  let A : L →ₗ[ℝ] L := L.orthogonalProjectionOnto.toLinearMap ∘ₗ U.subtype ∘ₗ e.toLinearMap
  have hGraph (v : L) : (e v : V) = (A v : V) + J v := by
    have h : Lᗮ.starProjection (e v : V) = J v := by
      change (P (e v) : V) = J v
      have hq : Q (Q.symm (j v)) = j v := Q.apply_symm_apply _
      exact (congrArg Subtype.val hq).trans (hj v)
    calc
      (e v : V) = L.starProjection (e v : V) + Lᗮ.starProjection (e v : V) :=
        (L.starProjection_add_starProjection_orthogonal _).symm
      _ = (A v : V) + J v := by rw [h]; rfl
  have hSymm : A.IsSymmetric := by
    intro v w
    have h := SymplecticForm.isIsotropic_iff.mp hU.isIsotropic _ (e v).property _ (e w).property
    rw [hGraph, hGraph] at h
    have h₁ := SymplecticForm.isIsotropic_iff.mp hL.isIsotropic _ (A v).property _ (A w).property
    have h₂ := SymplecticForm.isIsotropic_iff.mp hL.isIsotropic _ v.property _ w.property
    simp only [map_add, LinearMap.add_apply, h₁, hJ.invariant_apply, h₂, zero_add, add_zero] at h
    have h₃ := ω.neg_eq (J (v : V)) (A w : V)
    change ⟪(A v : V), (w : V)⟫ = ⟪(v : V), (A w : V)⟫
    rw [real_inner_comm (A w : V) (v : V), hM, hM]
    linarith
  let b := hSymm.eigenvectorBasis hn
  let ev := hSymm.eigenvalues hn
  have hEig (i : Fin n) : A (b i) = ev i • b i := hSymm.apply_eigenvectorBasis hn i
  refine ⟨b, ev, ?_⟩
  have hcol (i : Fin n) : ev i • (b i : V) + J (b i : V) = (e (b i) : V) := by
    rw [hGraph, hEig, Submodule.coe_smul]
  simp only [hcol]
  change Submodule.span ℝ (range ((U.subtype ∘ₗ e.toLinearMap) ∘ b)) = U
  rw [Set.range_comp, ← Submodule.map_span, ← OrthonormalBasis.coe_toBasis,
    Basis.span_eq, Submodule.map_top, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]

end JainFirst.Native.StripAnalysis

