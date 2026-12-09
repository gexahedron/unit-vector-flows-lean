module

public import JainFirst.Floer.AffinePositiveTransportedHamiltonian
public import JainFirst.Floer.AffineTreeNeckHamiltonian
import all JainFirst.Floer.AffineMarginHamiltonianGluing
import all JainFirst.Floer.AffinePositiveHamiltonianSmooth
import all JainFirst.Floer.AffinePositiveTransportedHamiltonian
import all JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.V2.SewingHamiltonianGluing
import all JainFirst.NativeInterface.Coherence
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! Transport all source forms to the positive affine parent and subtract one common neck for each edge. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

variable {O E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (T : DomainTree O) (hT : T.Valid) {b : ℕ}

def affineRootNeckData (P : ∀ v : Fin (T.edges + 1), Fin (T.arity v + 1) → StripData form)
    (e : Fin T.edges) : PolygonData (affineNeckDomain (T.domain (T.parent e)) (T.slot e)) form :=
  UnaryStrip.polygonData (P (T.parent e) (T.slot e).succ) _

def affineChildNeckData (P : ∀ v : Fin (T.edges + 1), Fin (T.arity v + 1) → StripData form)
    (e : Fin T.edges) : PolygonData (affineNeckDomain (T.domain e.succ) (T.affineFirstInput hT e.succ)) form :=
  UnaryStrip.polygonData (P e.succ 0) _

/-- An explicit parent covector on the positive affine family. -/
def affineTreeAdditiveHamiltonianForm (D : ∀ v : Fin (T.edges + 1), PolygonData (T.domain v) form)
    (P : ∀ v : Fin (T.edges + 1), Fin (T.arity v + 1) → StripData form)
    (p : SewingParameters T.edges b) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  (∑ v, T.affinePositiveTransportedForm hT v (D v) p z x) -
    ∑ e, T.affinePositiveTransportedForm hT (T.parent e) (T.affineRootNeckData P e) p z x

/-- The actual additive covector is jointly smooth on the entire positive parent family. -/
theorem affineTreeAdditiveHamiltonianForm_smooth
    (D : ∀ v : Fin (T.edges + 1), PolygonData (T.domain v) form)
    (P : ∀ v : Fin (T.edges + 1), Fin (T.arity v + 1) → StripData form) (w : ℂ) :
    ContMDiffOn (𝓘(ℝ,SewingParameters T.edges b).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
      (fun q : SewingParameters T.edges b × ℂ × M ↦ T.affineTreeAdditiveHamiltonianForm hT D P q.1 q.2.1 q.2.2 w)
      {q | (q.1,q.2.1) ∈ T.affinePositiveSurface hT b} := by
  simp only [affineTreeAdditiveHamiltonianForm, sub_apply, sum_apply]
  refine (contMDiffOn_finsetSum fun v _ ↦ T.affinePositiveTransportedForm_smooth hT v (D v) subset_rfl w).sub ?_
  exact contMDiffOn_finsetSum fun e _ ↦ T.affinePositiveTransportedForm_smooth hT (T.parent e)
    (T.affineRootNeckData P e) (surface_subset_affineNeck (T.domain (T.parent e)) (T.slot e)) w

/-- The actual transported nodal contribution equals the transported child
outgoing contribution for the common edge pair. -/
theorem affinePositiveTransported_neck_eq
    (P : ∀ v : Fin (T.edges + 1), Fin (T.arity v + 1) → StripData form)
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (e : Fin T.edges)
    (hpair : P (T.parent e) (T.slot e).succ = P e.succ 0)
    {z : ℂ} (hz : z ∈ (T.affineParentDomain hT p hp).surface) (x : M) :
    T.affinePositiveTransportedForm hT (T.parent e) (T.affineRootNeckData P e) p z x =
      T.affinePositiveTransportedForm hT e.succ (T.affineChildNeckData hT P e) p z x := by
  let hnn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
  let A := T.affineContract hT p hnn
  have hV := affinePositiveVertex_eq_zero T hT p hp (A.contraction.vertex e.succ)
  have hZ : z ∈ (A.contraction.tree.domain (A.contraction.vertex e.succ)).surface := by
    rw [hV, ← affineParentDomain_surface T hT p hp]
    exact hz
  ext v
  simp only [affinePositiveTransportedForm, dite_eq_left hp, sewingImageHamiltonianForm, ContinuousLinearMap.comp_apply,
    affineRootNeckData, affineChildNeckData, neckPolygonData_form, hpair]
  exact T.affineContract_neckCovector_on_fibre hT (P e.succ 0).hamiltonian p hnn e (hp e) z hZ x v

/-- Subtracting the parent neck at each edge is literally the same as
subtracting the associated child outgoing form in the common coordinates. -/
theorem affineTreeAdditiveHamiltonianForm_telescopes
    (D : ∀ v : Fin (T.edges + 1), PolygonData (T.domain v) form)
    (P : ∀ v : Fin (T.edges + 1), Fin (T.arity v + 1) → StripData form)
    (hpair : ∀ e : Fin T.edges, P (T.parent e) (T.slot e).succ = P e.succ 0)
    (p : SewingParameters T.edges b) (hp : SewingPositive p)
    {z : ℂ} (hz : z ∈ (T.affineParentDomain hT p hp).surface) (x : M) :
    T.affineTreeAdditiveHamiltonianForm hT D P p z x =
      (∑ v, T.affinePositiveTransportedForm hT v (D v) p z x) -
        ∑ e : Fin T.edges, T.affinePositiveTransportedForm hT e.succ (T.affineChildNeckData hT P e) p z x := by
  unfold affineTreeAdditiveHamiltonianForm
  exact congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun e _ ↦ T.affinePositiveTransported_neck_eq hT P p hp e (hpair e) hz x)

/-- The additive form is the transported root plus the difference between
each transported child form and its own outgoing form. -/
theorem affineTreeAdditiveHamiltonianForm_root_add_children
    (D : ∀ v : Fin (T.edges + 1), PolygonData (T.domain v) form)
    (P : ∀ v : Fin (T.edges + 1), Fin (T.arity v + 1) → StripData form)
    (hpair : ∀ e : Fin T.edges, P (T.parent e) (T.slot e).succ = P e.succ 0)
    (p : SewingParameters T.edges b) (hp : SewingPositive p)
    {z : ℂ} (hz : z ∈ (T.affineParentDomain hT p hp).surface) (x : M) :
    T.affineTreeAdditiveHamiltonianForm hT D P p z x =
      T.affinePositiveTransportedForm hT 0 (D 0) p z x +
        ∑ e : Fin T.edges, (T.affinePositiveTransportedForm hT e.succ (D e.succ) p z x -
          T.affinePositiveTransportedForm hT e.succ (T.affineChildNeckData hT P e) p z x) := by
  rw [T.affineTreeAdditiveHamiltonianForm_telescopes hT D P hpair p hp hz x,
    Fin.sum_univ_succ, Finset.sum_sub_distrib, add_sub_assoc]

end JainFirst.NativeInterface.V2.DomainTree
