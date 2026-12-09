module

public import JainFirst.ParityHomologyContraction
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Contractions adapted to a prescribed cycle

A special contraction onto a complex with zero differential can be adjusted to choose a
specified cycle as the representative of its class. The adjustment preserves the projection
and all three side conditions. For parity complexes it also preserves the degrees, provided
the scalar functional used in the adjustment vanishes on the odd part.

The nonzero-class condition is necessary: no functional taking a boundary to one can be a
chain map to the ground field with zero differential. This file does not assume that units
have nonzero classes.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Strictify

open TauCeti

universe w v v'

variable {K : Type w} [Field K] {M : Type v} {N : Type v'}
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {d : Module.End K M} (c : LinearSpecialContraction d (0 : Module.End K N))

private theorem differential_homotopy_cycle {e : M} (he : d e = 0) :
    d (c.homotopy e) = e - c.incl (c.proj e) := by
  have h := LinearMap.congr_fun c.dM_comp_homotopy_add_homotopy_comp_dM e
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, he, map_zero, add_zero] using h

/-- Adjust the inclusion and homotopy of a special contraction to select a given cycle.
The projection is unchanged. -/
@[expose]
def adaptCycle (hd : d ∘ₗ d = 0) (e : M) (_he : d e = 0)
    (π : Module.Dual K N) : LinearSpecialContraction d (0 : Module.End K N) where
  incl := c.incl + π.smulRight (d (c.homotopy e))
  proj := c.proj
  homotopy := c.homotopy - (π ∘ₗ c.proj).smulRight (c.homotopy e)
  dM_comp_incl := by
    ext x
    have hdd : d (d (c.homotopy e)) = 0 := LinearMap.congr_fun hd _
    simp [hdd]
  proj_comp_dM := c.proj_comp_dM
  proj_comp_incl := by
    ext x
    simp
  dM_comp_homotopy_add_homotopy_comp_dM := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.smulRight_apply, map_sub, map_smul,
      c.proj_dM_apply, LinearMap.zero_apply, map_zero, zero_smul, sub_zero]
    have h := LinearMap.congr_fun c.dM_comp_homotopy_add_homotopy_comp_dM x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply] at h
    calc
      _ = d (c.homotopy x) + c.homotopy (d x) -
          π (c.proj x) • d (c.homotopy e) := by abel
      _ = _ := by rw [h]; abel
  homotopy_comp_incl := by
    ext x
    simp
  proj_comp_homotopy := by
    ext x
    simp
  homotopy_comp_homotopy := by
    ext x
    simp

/-- Adapting a contraction leaves its projection unchanged. -/
@[simp]
theorem adaptCycle_proj (hd : d ∘ₗ d = 0) (e : M) (he : d e = 0)
    (π : Module.Dual K N) : (adaptCycle c hd e he π).proj = c.proj := rfl

/-- A scalar functional taking the prescribed class to one makes its representative exact. -/
theorem adaptCycle_incl_proj (hd : d ∘ₗ d = 0) (e : M) (he : d e = 0)
    (π : Module.Dual K N) (hπ : π (c.proj e) = 1) :
    (adaptCycle c hd e he π).incl ((adaptCycle c hd e he π).proj e) = e := by
  change c.incl (c.proj e) + π (c.proj e) • d (c.homotopy e) = e
  rw [hπ, one_smul, differential_homotopy_cycle c he]
  abel

/-- The adapted homotopy annihilates the prescribed cycle. -/
theorem adaptCycle_homotopy_cycle (hd : d ∘ₗ d = 0) (e : M) (he : d e = 0)
    (π : Module.Dual K N) (hπ : π (c.proj e) = 1) :
    (adaptCycle c hd e he π).homotopy e = 0 := by
  change c.homotopy e - π (c.proj e) • c.homotopy e = 0
  rw [hπ, one_smul, sub_self]

section Parity

variable (G : InternalGrading K M (ZMod 2)) (H : InternalGrading K N (ZMod 2))

/-- A nonzero even vector admits a scalar retraction which vanishes on odd vectors. -/
theorem exists_even_retraction {e : N} (he : e ∈ H.piece 0) (hne : e ≠ 0) :
    ∃ π : Module.Dual K N, π e = 1 ∧ ∀ x ∈ H.piece 1, π x = 0 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hne
  refine ⟨φ ∘ₗ H.parityProjection 0, ?_, ?_⟩
  · simpa only [LinearMap.comp_apply, InternalGrading.parityProjection_apply,
      DirectSum.decompose_of_mem_same H.piece he] using hφ
  · intro x hx
    simp only [LinearMap.comp_apply, InternalGrading.parityProjection_apply,
      DirectSum.decompose_of_mem_ne H.piece hx (by decide : (1 : ZMod 2) ≠ 0),
      map_zero]

variable (hi : TauCeti.LinearMap.IsHomogeneous c.incl H.piece G.piece (0 : ZMod 2))
  (hp : TauCeti.LinearMap.IsHomogeneous c.proj G.piece H.piece (0 : ZMod 2))
  (hh : TauCeti.LinearMap.IsHomogeneous c.homotopy G.piece G.piece (1 : ZMod 2))
  (hdg : TauCeti.LinearMap.IsHomogeneous d G.piece G.piece (1 : ZMod 2))

include hi hh hdg in
/-- The adapted inclusion remains even. -/
theorem adaptCycle_incl_isHomogeneous (hd : d ∘ₗ d = 0) (e : M) (he : d e = 0)
    (heg : e ∈ G.piece 0) (π : Module.Dual K N)
    (hπ : ∀ x ∈ H.piece 1, π x = 0) :
    TauCeti.LinearMap.IsHomogeneous (adaptCycle c hd e he π).incl
      H.piece G.piece (0 : ZMod 2) := by
  apply TauCeti.LinearMap.isHomogeneous_def.mpr
  intro p x hx
  change c.incl x + π x • d (c.homotopy e) ∈ G.piece (p + 0)
  apply Submodule.add_mem _ (hi.map_mem hx)
  have hde : d (c.homotopy e) ∈ G.piece 0 := by
    simpa only [zero_add, show (1 : ZMod 2) + 1 = 0 by decide] using
      hdg.map_mem (hh.map_mem heg)
  fin_cases p
  · exact Submodule.smul_mem _ _ hde
  · rw [hπ x hx, zero_smul]
    exact Submodule.zero_mem _

include hp hh in
/-- The adapted homotopy remains odd. -/
theorem adaptCycle_homotopy_isHomogeneous (hd : d ∘ₗ d = 0) (e : M) (he : d e = 0)
    (heg : e ∈ G.piece 0) (π : Module.Dual K N)
    (hπ : ∀ x ∈ H.piece 1, π x = 0) :
    TauCeti.LinearMap.IsHomogeneous (adaptCycle c hd e he π).homotopy
      G.piece G.piece (1 : ZMod 2) := by
  apply TauCeti.LinearMap.isHomogeneous_def.mpr
  intro p x hx
  change c.homotopy x - π (c.proj x) • c.homotopy e ∈ G.piece (p + 1)
  apply Submodule.sub_mem _ (hh.map_mem hx)
  have hhe : c.homotopy e ∈ G.piece 1 := by simpa using hh.map_mem heg
  fin_cases p
  · exact Submodule.smul_mem _ _ hhe
  · have hpx : c.proj x ∈ H.piece 1 := by simpa using hp.map_mem hx
    rw [hπ _ hpx, zero_smul]
    exact Submodule.zero_mem _

end Parity

end JainFirst.Strictify
