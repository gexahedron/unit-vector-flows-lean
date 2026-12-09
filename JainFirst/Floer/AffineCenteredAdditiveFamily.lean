module

public import JainFirst.Floer.AffineCenteredAdditiveRestrictions
public import JainFirst.Floer.AffineEndRadiiExistence
import all JainFirst.Floer.AffinePositiveHamiltonianSmooth
import all JainFirst.NativeInterface.Coherence

/-! The explicit exact centered Hamiltonian family on the smoothly compressed affine charts. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

variable {O : Type} (T : DomainTree O) (hT : T.Valid) {b : ℕ}

/-- Every fixed marked tree admits separated prepared radii on all its vertices. -/
theorem exists_affineTreeEndRadii : Nonempty (T.AffineTreeEndRadii hT) := by
  have hR (v : Fin (T.edges + 1)) : Nonempty (AffineEndRadii (T.domain v)
      ((by decide : (1 : ℕ) ≤ 2).trans (hT.1 v))) := by
    let D := T.domain v
    obtain ⟨R,_⟩ := AffineEndRadii.exists_between D ((by decide : (1 : ℕ) ≤ 2).trans (hT.1 v))
      (fun _ ↦ 0) (fun _ ↦ le_rfl) (fun i j hij ↦ by
        simp only [mul_zero, add_zero, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_pos]
        exact sub_ne_zero.mpr ((coordinate_strictMono D).injective.ne hij)) 1 one_pos
    exact ⟨R⟩
  exact ⟨fun v ↦ Classical.choice (hR v)⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (R : T.AffineTreeEndRadii hT)
  (P : ∀ v : Fin (T.edges + 1), Fin (T.arity v + 1) → StripData form)
  (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)

local notation "Param" => SewingParameters T.edges b
local notation "q" => T.affineMarginSewingParameters hT R
local notation "D" => fun v ↦ AffineEndRadii.polygonData (R v) (P v) J hJ

def compressedCenteredAdditiveForm (p : Param) (y : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  T.affineTreeAdditiveHamiltonianForm hT D P (q p) y x

/-- Smoothness of the literal explicit form in the parameter and source point. -/
theorem compressedCenteredAdditiveForm_smooth (w : ℂ) :
    ContMDiffOn (𝓘(ℝ,Param).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
      (fun u : Param × ℂ × M ↦ T.compressedCenteredAdditiveForm hT R P J hJ u.1 u.2.1 u.2.2 w)
      {u | ∃ hp : SewingPositive u.1,
        u.2.1 ∈ (T.affineParentDomain hT (q u.1) (T.affineMarginSewingParameters_positive hT R u.1 hp)).surface} := by
  let F (u : Param × ℂ × M) : Param × ℂ × M := (q u.1,u.2)
  have hQ : ContMDiff (𝓘(ℝ,Param).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ,Param) ∞
      (fun u : Param × ℂ × M ↦ q u.1) :=
    (T.affineMarginSewingParameters_contDiff hT R).contMDiff.comp contMDiff_fst
  have hF : ContMDiff (𝓘(ℝ,Param).prod (𝓘(ℝ,ℂ).prod I)) (𝓘(ℝ,Param).prod (𝓘(ℝ,ℂ).prod I)) ∞ F :=
    hQ.prodMk contMDiff_snd
  apply (T.affineTreeAdditiveHamiltonianForm_smooth hT D P w).comp hF.contMDiffOn
  rintro u ⟨hp,hz⟩
  exact ⟨T.affineMarginSewingParameters_positive hT R _ hp,hz⟩

/-- Exact (H(t)\,dt\) gluing on all centered cuts of every positive compressed input. -/
theorem compressedCenteredAdditiveForm_pullback
    (hPair : ∀ e : Fin T.edges, P (T.parent e) (T.slot e).succ = P e.succ 0)
    (p : Param) (hp : SewingPositive p) (v : Fin (T.edges + 1)) (z : ℂ) :
    let hq := T.affineMarginSewingParameters_positive hT R p hp
    let A := T.affineContract hT (q p) (fun e ↦ (hq e).le)
    let C := T.affineCenteredCutFamily hT R (q p) hq (T.affineMarginSewingParameters_inner_lt_outer hT R p hp)
    z ∈ C.region v → ∀ x w,
      T.compressedCenteredAdditiveForm hT R P J hJ p ((A.gauge v).toFun z) x
        (fderivWithin ℝ (A.gauge v).toFun closedDisc z w) = (D v).hamiltonianForm z x w :=
  T.affineTreeAdditiveHamiltonianForm_centeredPullback hT R P J hJ (q p)
    (T.affineMarginSewingParameters_positive hT R p hp) (T.affineMarginSewingParameters_inner_lt_outer hT R p hp) hPair v

end JainFirst.NativeInterface.V2.DomainTree
