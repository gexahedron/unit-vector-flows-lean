module

public import JainFirst.Floer.AffineBodyInverse
public import JainFirst.Floer.AffinePositiveTransportedHamiltonian
public import JainFirst.Floer.MovingHamiltonianPullback
import all JainFirst.Floer.AffinePositiveTransportedHamiltonian
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.SewingHamiltonianGluing
import all JainFirst.NativeInterface.Coherence

/-! Transport the actual moving component covectors throughout the positive affine family. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (T : DomainTree O) (hT : T.Valid)

local notation "B" => SewingParameters T.edges T.bodyCount
local notation "U" => (fun p : B ↦ T.withComponentDomains (T.bodyDomains hT (Prod.snd p)))
local notation "hU" => (fun p : B ↦ withComponentDomains_valid hT (T.bodyDomains hT (Prod.snd p)))
local notation "Pₘ" => ModelWithCorners.prod (𝓘(ℝ,B)) (ModelWithCorners.prod (𝓘(ℝ,ℂ)) I)

def affineBodyRawPositiveSurface : Set (B × ℂ) :=
  {p | ∃ hp : SewingPositive p.1, p.2 ∈ ((U p.1).affineParentDomain (hU p.1) p.1 hp).surface}

variable {n : ℕ} {d : (Fin T.bodyCount → ℝ) → Domain n}

/-- The moving source form in the same positive parent coordinates as the actual affine gauge. -/
def affineBodyTransportedForm (v : Fin (T.edges + 1))
    (D : ∀ u, PolygonData (d u) form) (p : B) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  (U p).affinePositiveTransportedForm (hU p) v (D p.2) p z x

/-- Smoothness on the entire actual positive parent, including the source boundary. -/
theorem affineBodyTransportedForm_smooth (v : Fin (T.edges + 1))
    (D : ∀ u, PolygonData (d u) form)
    (hF : ∀ w, ContMDiffOn Pₘ 𝓘(ℝ) ∞
      (fun q : B × ℂ × M ↦ (D q.1.2).hamiltonianForm q.2.1 q.2.2 w)
      {q | q.2.1 ∈ (T.bodyDomains hT q.1.2 v).surface}) (w : ℂ) :
    ContMDiffOn Pₘ 𝓘(ℝ) ∞
      (fun q : B × ℂ × M ↦ T.affineBodyTransportedForm hT v D q.1 q.2.1 q.2.2 w)
      {q | (q.1,q.2.1) ∈ T.affineBodyRawPositiveSurface hT} := by
  let g := T.affineBodyPathInverse hT v
  let S := T.affineBodyRawPositiveSurface hT
  let Q : Set (B × ℂ) := {q | q.2 ∈ (T.bodyDomains hT q.1.2 v).surface}
  let F (p : B) (z : ℂ) (x : M) := (D p.2).hamiltonianForm z x
  have hg (q : B × ℂ) (hq : q ∈ S) : ContDiffAt ℝ ∞ g q := by
    obtain ⟨hp,hz⟩ := hq
    exact T.affineBodyPathInverse_contDiffAt hT v q.1 hp hz
  have hMap : MapsTo (fun q : B × ℂ ↦ (q.1,g q)) S Q := by
    rintro ⟨p,z⟩ ⟨hp,hz⟩
    exact T.affineBodyPathInverse_mem_surface hT v p hp hz
  refine (hamiltonianForm_movingPullback_smooth F (D := Q) hF hg hMap w).congr ?_
  rintro ⟨p,z,x⟩ ⟨hp,hz⟩
  change SewingPositive p at hp
  change z ∈ ((U p).affineParentDomain (hU p) p hp).surface at hz
  let f := ((U p).affineContract (hU p) p (fun e ↦ (hp e).le)).gauge v
  rw [affineBodyTransportedForm, affinePositiveTransportedForm, dite_eq_left hp]
  change (D p.2).hamiltonianForm (f.invFun z) x (fderivWithin ℝ f.invFun closedDisc z w) =
    (D p.2).hamiltonianForm (g (p,z)) x (fderiv ℝ (fun y ↦ g (p,y)) z w)
  have he : EqOn f.symm.toFun (fun y ↦ g (p,y)) ((U p).affineParentDomain (hU p) p hp).surface :=
    fun y hy ↦ (T.affineBodyPathInverse_eq_actual hT v p hp hy).symm
  have hδ : ContDiffAt ℝ ∞ (fun y ↦ g (p,y)) z :=
    (T.affineBodyPathInverse_contDiffAt hT v p hp hz).comp z
      ((contDiffAt_const (c := p)).prodMk contDiffAt_id)
  have hpartial : fderivWithin ℝ f.invFun closedDisc z = fderiv ℝ (fun y ↦ g (p,y)) z :=
    discAutomorphism_fderivWithin_eq_formula f.symm he hz (hδ.differentiableAt (by simp))
  have hPoint : f.invFun z = g (p,z) := (T.affineBodyPathInverse_eq_actual hT v p hp hz).symm
  exact congrArg₂ (fun y u : ℂ ↦ (D p.2).hamiltonianForm y x u) hPoint
    (congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L w) hpartial)

end JainFirst.NativeInterface.V2.DomainTree
