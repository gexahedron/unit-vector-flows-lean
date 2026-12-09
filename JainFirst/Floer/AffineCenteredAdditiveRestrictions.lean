module

public import JainFirst.Floer.AffineCenteredCutFamily
public import JainFirst.Floer.AffineCenteredTreeSum
public import JainFirst.Floer.AffineTreeAdditiveHamiltonian
import all JainFirst.Floer.AffineCenteredCutFamily
import all JainFirst.Floer.AffineMarginHamiltonianGluing
import all JainFirst.Floer.AffinePositiveTransportedHamiltonian
import all JainFirst.Floer.AffineTreeAdditiveHamiltonian
import all JainFirst.Floer.AffineTreeCenteredMargins
import all JainFirst.Floer.OneNodeHamiltonianCoordinates
import all JainFirst.NativeInterface.V2.SewingHamiltonianGluing
import all JainFirst.NativeInterface.Coherence

/-! The explicit additive tree Hamiltonian has exact restrictions on the simultaneous centered cuts. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (T : DomainTree O) (hT : T.Valid) {b : ℕ} (R : T.AffineTreeEndRadii hT)
  (P : ∀ v : Fin (T.edges + 1), Fin (T.arity v + 1) → StripData form)
  (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
  (p : SewingParameters T.edges b) (hp : SewingPositive p)

local notation "A₀" => T.affineContract hT p (fun e ↦ le_of_lt (hp e))
local notation "S" => PolygonDomain.surface (T.affineParentDomain hT p hp)
local notation "D" => fun v ↦ AffineEndRadii.polygonData (R v) (P v) J hJ

private theorem centeredTransported_parent_plateau (e : Fin T.edges) {y : ℂ}
    (hy : y ∈ T.affineCenteredOuterCollar hT R p hp e) (x : M) :
    T.affinePositiveTransportedForm hT (T.parent e) (D (T.parent e)) p y x =
      T.affinePositiveTransportedForm hT (T.parent e) (T.affineRootNeckData P e) p y x := by
  let v := T.parent e
  let g := (A₀).gauge v
  have hCap : ‖outputHalfPlaneCoordinate (T.domain v) (g.invFun y) - (finiteCoordinate (T.domain v) (T.slot e) : ℂ)‖ ≤
      (R v).input (T.slot e) := hy.2.le
  have hF : (D v).hamiltonianForm (g.invFun y) x = (T.affineRootNeckData P e).hamiltonianForm (g.invFun y) x := by
    rw [(R v).polygonData_form, (R v).preparedForm_input (P v) (T.slot e) x hCap,
      affineRootNeckData, neckPolygonData_form]
  simp only [affinePositiveTransportedForm, dite_eq_left hp, sewingImageHamiltonianForm]
  change ((D v).hamiltonianForm (g.invFun y) x).comp _ = ((T.affineRootNeckData P e).hamiltonianForm (g.invFun y) x).comp _
  rw [hF]

private theorem centeredTransported_child_exterior (e : Fin T.edges) {y : ℂ}
    (hy : y ∈ S) (hE : y ∉ T.affineCenteredInnerCollar hT R p hp e) (x : M) :
    T.affinePositiveTransportedForm hT e.succ (D e.succ) p y x =
      T.affinePositiveTransportedForm hT e.succ (T.affineChildNeckData hT P e) p y x := by
  let g := (A₀).gauge e.succ
  let C := T.domain e.succ
  have hY : y ∈ ((A₀).contraction.tree.domain ((A₀).contraction.vertex e.succ)).surface := by
    rw [T.fibreSurface_eq_positiveSurface hT p hp e.succ]
    exact hy
  have hIn : T.edgeDilation hT p.1 e * (R e.succ).output < T.affineCenteredNodeDistance hT p (fun f ↦ (hp f).le) e y :=
    lt_of_not_ge (fun h ↦ hE ⟨hy,h⟩)
  have hD := T.affineContract_neckCoordinate_on_fibre hT p (fun f ↦ (hp f).le) e (hp e) y hY
  change T.affineCenteredNodeDistance hT p (fun f ↦ (hp f).le) e y = _ at hD
  rw [hD] at hIn
  have hM := lt_of_mul_lt_mul_left hIn (edgeDilation_pos T hT p.1 (fun f ↦ (hp f).le) e (hp e)).le
  have hEx (j : Fin (T.arity e.succ)) : 2 * (R e.succ).input j ≤
      ‖outputHalfPlaneCoordinate C (g.invFun y) - (finiteCoordinate C j : ℂ)‖ :=
    ((R e.succ).outputExterior_away_inputCaps j hM.le).le
  have hF : (D e.succ).hamiltonianForm (g.invFun y) x = (T.affineChildNeckData hT P e).hamiltonianForm (g.invFun y) x := by
    rw [(R e.succ).polygonData_form, (R e.succ).preparedForm_exterior (P e.succ) x hEx,
      affineChildNeckData, neckPolygonData_form]
    rfl
  simp only [affinePositiveTransportedForm, dite_eq_left hp, sewingImageHamiltonianForm]
  change ((D e.succ).hamiltonianForm (g.invFun y) x).comp _ = ((T.affineChildNeckData hT P e).hamiltonianForm (g.invFun y) x).comp _
  rw [hF]

/-- On each actual centered image, the explicit additive form is the
transported form of the corresponding original component. -/
theorem affineTreeAdditiveHamiltonianForm_centeredImage
    (hBound : ∀ e, T.edgeDilation hT p.1 e * (R e.succ).output < T.affineEdgeOuterRadius hT R e)
    (hPair : ∀ e : Fin T.edges, P (T.parent e) (T.slot e).succ = P e.succ 0)
    (v : Fin (T.edges + 1)) {y : ℂ} (hy : y ∈ T.affineCenteredImageRegion hT R p hp v) (x : M) :
    T.affineTreeAdditiveHamiltonianForm hT D P p y x = T.affinePositiveTransportedForm hT v (D v) p y x := by
  let outer := T.affineCenteredOuterCollar hT R p hp
  let inner := T.affineCenteredInnerCollar hT R p hp
  let F (v : Fin (T.edges + 1)) := T.affinePositiveTransportedForm hT v (D v) p y x
  let N (e : Fin T.edges) := T.affinePositiveTransportedForm hT e.succ (T.affineChildNeckData hT P e) p y x
  rw [T.affineTreeAdditiveHamiltonianForm_root_add_children hT D P hPair p hp hy.1 x]
  change F 0 + ∑ e, (F e.succ - N e) = F v
  refine T.rootedCollarRegion_telescope hT outer inner (T.affineCenteredInner_subset_outer hT R p hp hBound)
    (T.affineCenteredCollars_nested hT R p hp) (T.affineCenteredOuter_siblings_disjoint hT R p hp) F N ?_ ?_ v hy.2
  · intro e he
    exact (T.centeredTransported_parent_plateau hT R P J hJ p hp e he x).trans
      (T.affinePositiveTransported_neck_eq hT P p hp e (hPair e) hy.1 x)
  · intro e he
    exact T.centeredTransported_child_exterior hT R P J hJ p hp e hy.1 he x

/-- Literal source pullback on every centered cut of the actual affine parent. -/
theorem affineTreeAdditiveHamiltonianForm_centeredPullback
    (hBound : ∀ e, T.edgeDilation hT p.1 e * (R e.succ).output < T.affineEdgeOuterRadius hT R e)
    (hPair : ∀ e : Fin T.edges, P (T.parent e) (T.slot e).succ = P e.succ 0)
    (v : Fin (T.edges + 1)) {z : ℂ} (hz : z ∈ (T.affineCenteredCutFamily hT R p hp hBound).region v) (x : M) (w : ℂ) :
    T.affineTreeAdditiveHamiltonianForm hT D P p (((A₀).gauge v).toFun z) x
      (fderivWithin ℝ ((A₀).gauge v).toFun closedDisc z w) = (D v).hamiltonianForm z x w := by
  let g := (A₀).gauge v
  let C := T.affineCenteredCutFamily hT R p hp hBound
  have hy : g.toFun z ∈ T.affineCenteredImageRegion hT R p hp v := by
    rw [← T.affineCenteredCutFamily_image_eq hT R p hp hBound]
    exact ⟨z,hz,rfl⟩
  have h := T.affineTreeAdditiveHamiltonianForm_centeredImage hT R P J hJ p hp hBound hPair v hy x
  have hz' := (C.region_subset_surface v hz).1
  rw [h, affinePositiveTransportedForm, dite_eq_left hp]
  change (D v).hamiltonianForm (g.invFun (g.toFun z)) x
    (fderivWithin ℝ g.invFun closedDisc (g.toFun z) (fderivWithin ℝ g.toFun closedDisc z w)) = _
  rw [g.inverse.1 hz', inverse_differential g hz' w]

end JainFirst.NativeInterface.V2.DomainTree
