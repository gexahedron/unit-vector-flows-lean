module

public import JainFirst.Floer.AffineTreeCenteredMargins
public import JainFirst.Floer.AffinePreparedPairStructures
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.AffinePreparedPairStructures
import all JainFirst.Floer.AffineTreeCenteredMargins
import all JainFirst.Floer.AffineTreeNeckHamiltonian
import all JainFirst.NativeInterface.V2.SewingHamiltonianGluing

/-! Exact matching of the prescribed compatible structures on actual centered necks. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer Floer.UnaryStrip MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid) {b : ℕ}

/-- The transverse strip time is identical in the two moving marked neck frames. -/
theorem affineContract_neckTime_on_fibre (p : SewingParameters T.edges b) (hp : ∀ i, 0 ≤ p.1 i)
    (e : Fin T.edges) (he : 0 < p.1 e) :
    let A := T.affineContract hT p hp
    let G := A.gauge (T.parent e)
    let F := A.gauge e.succ
    ∀ y ∈ (A.contraction.tree.domain (A.contraction.vertex e.succ)).surface,
      affineNeckTime (T.domain (T.parent e)) (T.slot e) (G.invFun y) =
        affineNeckTime (T.domain e.succ) (T.affineFirstInput hT e.succ) (F.invFun y) := by
  intro A G F y hy
  have hChild : F.invFun y ∈ (T.domain e.succ).surface := T.affineContract_inverse_maps_surface hT p hp e.succ hy
  have hNeck := surface_subset_affineNeck (T.domain e.succ) (T.affineFirstInput hT e.succ) hChild
  have h := unaryTime_automorphism _ _ (F.trans G.symm) (T.affineContract_neck_marks hT p hp e he) hNeck
  change affineNeckTime (T.domain (T.parent e)) (T.slot e) ((F.trans G.symm).toFun (F.invFun y)) = _ at h
  rwa [on_image_transition hy.1] at h

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

/-- The actual parent input cap and child output exterior give exactly the
same structure on their overlap for arbitrary matching pair paths. -/
theorem affineCenteredOverlap_structure (R : T.AffineTreeEndRadii hT)
    (P : ∀ v : Fin (T.edges + 1), Fin (T.arity v + 1) → StripData form) (h₀ : form.Compatible J₀)
    (p : SewingParameters T.edges b) (hp : ∀ i, 0 ≤ p.1 i) (e : Fin T.edges) (he : 0 < p.1 e)
    (hpair : P (T.parent e) (T.slot e).succ = P e.succ 0) :
    let A := T.affineContract hT p hp
    let G := A.gauge (T.parent e)
    let F := A.gauge e.succ
    ∀ y ∈ (A.contraction.tree.domain (A.contraction.vertex e.succ)).surface,
      T.edgeDilation hT p.1 e * (R e.succ).output < T.affineCenteredNodeDistance hT p hp e y →
      T.affineCenteredNodeDistance hT p hp e y < T.affineEdgeOuterRadius hT R e →
      ((R (T.parent e)).polygonDataWithPairStructures (P (T.parent e)) h₀).complexStructure (G.invFun y) =
        ((R e.succ).polygonDataWithPairStructures (P e.succ) h₀).complexStructure (F.invFun y) := by
  intro A G F y hy hIn hOut
  let C := T.domain e.succ
  have hs := edgeDilation_pos T hT p.1 hp e he
  have hIn' : (R e.succ).output <
      ‖outputHalfPlaneCoordinate C (F.invFun y) - (finiteCoordinate C (T.affineFirstInput hT e.succ) : ℂ)‖ := by
    have hD := T.affineContract_neckCoordinate_on_fibre hT p hp e he y hy
    change T.affineCenteredNodeDistance hT p hp e y = _ at hD
    rw [hD] at hIn
    exact lt_of_mul_lt_mul_left hIn hs.le
  have hEx (j : Fin (T.arity e.succ)) : 2 * (R e.succ).input j ≤
      ‖outputHalfPlaneCoordinate C (F.invFun y) - (finiteCoordinate C j : ℂ)‖ :=
    ((R e.succ).outputExterior_away_inputCaps j hIn'.le).le
  have hRt : ‖outputHalfPlaneCoordinate (T.domain (T.parent e)) (G.invFun y) -
      (finiteCoordinate (T.domain (T.parent e)) (T.slot e) : ℂ)‖ ≤ (R (T.parent e)).input (T.slot e) := hOut.le
  change (R (T.parent e)).preparedStructure (P (T.parent e)) h₀ (G.invFun y) =
    (R e.succ).preparedStructure (P e.succ) h₀ (F.invFun y)
  rw [(R (T.parent e)).preparedStructure_input (P (T.parent e)) h₀ (T.slot e) hRt,
    (R e.succ).preparedStructure_exterior (P e.succ) h₀ hEx, hpair]
  congr 1
  exact T.affineContract_neckTime_on_fibre hT p hp e he y hy

end JainFirst.NativeInterface.V2.DomainTree

