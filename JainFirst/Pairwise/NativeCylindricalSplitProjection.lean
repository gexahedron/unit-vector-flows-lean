module

public import JainFirst.Pairwise.NativeCylindricalSplitData
public import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-! Projection holomorphicity is derived from the actual constructed datum
and actual native strip equation, not assumed as a projected-CR certificate. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSplit

open Floer NativePlanarBarrier

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  (h₀ : σ.Compatible J₀) (Q : Fin 3 → StripData σ) (c : ℝ)

local notation "IA" => ModelWithCorners.prod (𝓘(ℝ, ℂ)) I

def planarProjection : C^∞⟮IA, ℂ × M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨Prod.fst, contMDiff_fst⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem planarProjection_mvfderiv (p : ℂ × M) (v : TangentSpace IA p) :
    mvfderiv IA (planarProjection (I := I)) p v = v.1 := by
  change mvfderiv IA ((id : ℂ → ℂ) ∘ Prod.fst) p v = v.1
  rw [mvfderiv_comp_fst_apply, mvfderiv_eq_fderiv, fderiv_id]
  rfl

theorem data_projection_J (t : ℝ) (p : ℂ × M) (v : TangentSpace IA p) :
    mvfderiv IA (planarProjection (I := I)) p
      ((data h₀ Q c).complexStructure.tangentEndomorphism (t, p) v) =
      Complex.I * mvfderiv IA (planarProjection (I := I)) p v := by
  rw [planarProjection_mvfderiv, data_planar_block, planarProjection_mvfderiv]

theorem data_projection_H (t : ℝ) (p : ℂ × M) :
    mvfderiv IA (planarProjection (I := I)) p
      ((ambientForm (σ := σ) : SmoothTwoForm IA (ℂ × M)).hamiltonianVectorField
        (fun x ↦ (data h₀ Q c).hamiltonian (t, x)) p) = 0 := by
  rw [data_hamiltonianVectorField, map_zero]

/-- Every actual native strip for this baseline has holomorphic planar
projection on the whole open strip. No regularity or confinement is inferred. -/
theorem projected_strip_analyticAt {L₀ L₁ : Set (ℂ × M)}
    {input output : HamiltonianChord (data h₀ Q c) L₀ L₁}
    (u : Strip (data h₀ Q c) input output) {z : ℂ}
    (hz : z.im ∈ Ioo (0 : ℝ) 1) :
    AnalyticAt ℂ (complexStripMap
      (NativePlanarProjection.projectedMap (planarProjection (I := I)) u)) z := by
  apply NativePlanarProjection.projectedMap_analyticAt
    (planarProjection (I := I)) u isOpen_univ
    (fun t p _ v ↦ data_projection_J h₀ Q c t p v)
    (fun t p _ ↦ data_projection_H h₀ Q c t p) hz
  exact mem_univ _

end JainFirst.Pairwise.NativeCylindricalSplit
