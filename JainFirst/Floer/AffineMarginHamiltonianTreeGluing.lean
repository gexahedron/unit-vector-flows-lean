module

public import JainFirst.Floer.AffineMarginHamiltonianTreeSmooth
public import JainFirst.NativeInterface.V2.AffineFibreExclusiveHamiltonian
public import JainFirst.NativeInterface.V2.AffineTreeMarginTopology
import all JainFirst.NativeInterface.V2.AffineTreePatches

/-! Glue actual matching Hamiltonians on the repaired affine family. -/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- For exact matching on actual thin intersections, there is a jointly
smooth Hamiltonian form with the prescribed pullbacks on all repaired cuts. -/
theorem affineMarginHamiltonianForm_exists (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (D : ∀ v : Fin (T.edges + 1), PolygonData (T.domain v) form)
    (hmatch : ∀ (p : SewingParameters T.edges b) (hp : SewingPositive p),
      let hnn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
      let A := T.affineContract hT p hnn
      let C := T.affineMarginCutFamily hT p hnn
      ∀ u v : Fin (T.edges + 1), u ≠ v → ∀ z : ℂ,
        let f := (A.gauge u).trans (A.gauge v).symm
        z ∈ C.thin u → f.toFun z ∈ C.thin v → ∀ x w,
          (D v).hamiltonianForm (f.toFun z) x (fderivWithin ℝ f.toFun closedDisc z w) = (D u).hamiltonianForm z x w) :
    ∃ K : SewingParameters T.edges b → ℂ → M → ℂ →L[ℝ] ℝ,
      (∀ w : ℂ, ContMDiffOn (𝓘(ℝ, SewingParameters T.edges b × ℂ).prod I) 𝓘(ℝ) ∞
        (fun q : (SewingParameters T.edges b × ℂ) × M ↦ K q.1.1 q.1.2 q.2 w)
        (T.affinePositiveSurface hT b ×ˢ univ)) ∧
      ∀ (p : SewingParameters T.edges b) (hp : SewingPositive p) (v : Fin (T.edges + 1)) (z : ℂ),
        let hnn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
        let g := (T.affineContract hT p hnn).gauge v
        z ∈ (T.affineMarginCutFamily hT p hnn).region v → ∀ x w,
          K p (g.toFun z) x (fderivWithin ℝ g.toFun closedDisc z w) = (D v).hamiltonianForm z x w := by
  classical
  have hF (p : SewingParameters T.edges b) (hp : SewingPositive p) :
      ∃ F : ℂ → M → ℂ →L[ℝ] ℝ, ∀ (v : Fin (T.edges + 1)) (z : ℂ),
        let hnn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
        let g := (T.affineContract hT p hnn).gauge v
        z ∈ (T.affineMarginCutFamily hT p hnn).region v → ∀ x w,
          F (g.toFun z) x (fderivWithin ℝ g.toFun closedDisc z w) = (D v).hamiltonianForm z x w := by
    let hnn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
    let A := T.affineContract hT p hnn
    let C := T.affineMarginCutFamily hT p hnn
    obtain ⟨F,_,h⟩ := C.hamiltonianForm_exists (T.affineMarginCutFamily_openRegions hT p hnn) 0 D
      (fun u v hne z ↦ hmatch p hp u.val v.val hne z)
    refine ⟨F,?_⟩
    intro v z
    dsimp only
    intro hz x w
    have hv : A.contraction.vertex v = 0 := affinePositiveVertex_eq_zero T hT p hp (A.contraction.vertex v)
    exact h ⟨v,hv⟩ z hz x w
  let K (p : SewingParameters T.edges b) : ℂ → M → ℂ →L[ℝ] ℝ :=
    if hp : SewingPositive p then Classical.choose (hF p hp) else fun _ _ ↦ 0
  have hK (p : SewingParameters T.edges b) (hp : SewingPositive p) (v : Fin (T.edges + 1)) (z : ℂ) :
      let hnn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
      let g := (T.affineContract hT p hnn).gauge v
      z ∈ (T.affineMarginCutFamily hT p hnn).region v → ∀ x w,
        K p (g.toFun z) x (fderivWithin ℝ g.toFun closedDisc z w) = (D v).hamiltonianForm z x w := by
    dsimp only
    intro hz x w
    rw [show K p = Classical.choose (hF p hp) from dite_eq_left hp]
    exact Classical.choose_spec (hF p hp) v z hz x w
  exact ⟨K,T.affineMarginHamiltonianForm_family_smooth hT D K hK,hK⟩

end JainFirst.NativeInterface.V2.DomainTree
