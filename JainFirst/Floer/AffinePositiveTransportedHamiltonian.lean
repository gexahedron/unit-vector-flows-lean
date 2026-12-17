module

public import JainFirst.Floer.AffinePositiveHamiltonianSmooth
public import JainFirst.NativeInterface.V2.AffineTreeMarks
import all JainFirst.Floer.AffinePositiveHamiltonianSmooth
import all JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.V2.SewingHamiltonianGluing
import all JainFirst.NativeInterface.Coherence

/-! An original Hamiltonian covector transports smoothly across the entire positive affine parent. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer

variable {O E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n}
  (T : DomainTree O) (hT : T.Valid) {b : ℕ}

/-- At a positive parameter, express the chosen form in the actual affine parent coordinates. -/
def affinePositiveTransportedForm (v : Fin (T.edges + 1)) (D : PolygonData d form)
    (p : SewingParameters T.edges b) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ := by
  classical
  exact
    if hp : SewingPositive p then
      sewingImageHamiltonianForm D ((T.affineContract hT p (fun i ↦ (hp i).le)).gauge v) z x
    else 0

/-- All original marks survive in the common parent gauge. Thus one source
form can be transported smoothly on the entire positive parent, even outside
its owning cut. This also applies to a two-mark neck containing the source. -/
theorem affinePositiveTransportedForm_smooth (v : Fin (T.edges + 1)) (D : PolygonData d form)
    (hD : (T.domain v).surface ⊆ d.surface) (w : ℂ) :
    ContMDiffOn (𝓘(ℝ,SewingParameters T.edges b).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
      (fun q : SewingParameters T.edges b × ℂ × M ↦ T.affinePositiveTransportedForm hT v D q.1 q.2.1 q.2.2 w)
      {q | (q.1,q.2.1) ∈ T.affinePositiveSurface hT b} := by
  let S := T.affinePositiveSurface hT b
  have hInv (q : SewingParameters T.edges b × ℂ) (hq : q ∈ S) : ContDiffAt ℝ ∞ (T.affinePathInverse hT v) q := by
    obtain ⟨hp,hz⟩ := hq
    exact T.affinePathInverse_contDiffAt hT q.1 hp v hz
  have hMap : MapsTo (T.affinePathInverse hT v) S d.surface := by
    rintro ⟨p,z⟩ ⟨hp,hz⟩
    rw [T.affinePathInverse_eq_actual hT p hp v hz]
    let hnn : ∀ i, 0 ≤ p.1 i := fun i ↦ (hp i).le
    let A := T.affineContract hT p hnn
    have hV := affinePositiveVertex_eq_zero T hT p hp (A.contraction.vertex v)
    have hZ : z ∈ (A.contraction.tree.domain (A.contraction.vertex v)).surface := by
      rw [hV, ← affineParentDomain_surface T hT p hp]
      exact hz
    exact hD (T.affineContract_inverse_maps_surface hT p hnn v hZ)
  refine (polygonHamiltonian_pullbackFamily_smooth D hInv hMap w).congr ?_
  rintro ⟨p,z,x⟩ ⟨hp,hz⟩
  change SewingPositive p at hp
  change z ∈ (T.affineParentDomain hT p hp).surface at hz
  let g := (T.affineContract hT p (fun i ↦ (hp i).le)).gauge v
  rw [affinePositiveTransportedForm, dite_eq_left hp]
  change D.hamiltonianForm (g.invFun z) x (fderivWithin ℝ g.invFun closedDisc z w) =
    D.hamiltonianForm (T.affinePathInverse hT v (p,z)) x (fderiv ℝ (fun w₀ ↦ T.affinePathInverse hT v (p,w₀)) z w)
  rw [T.affinePathInverse_eq_actual hT p hp v hz, ← T.affinePathInverse_fderivWithin_actual hT p hp v hz]

end JainFirst.NativeInterface.V2.DomainTree
