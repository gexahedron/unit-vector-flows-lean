module

public import JainFirst.Floer.AffineCenteredCutFamily
public import JainFirst.NativeInterface.V2.AffineTreeCutTopology
import all JainFirst.Floer.AffineCenteredCutFamily
import all JainFirst.Floer.AffineCenteredTreeRegions
import all JainFirst.Floer.AffineTreeCenteredMargins
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineTreeCutTopology
import all JainFirst.NativeInterface.Coherence

/-! Relative openness of the centered cut cover on the actual closed punctured parent. -/

public noncomputable section

open Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

variable {O : Type} (T : DomainTree O)

theorem rootedCollarRegion_open {X : Type} [TopologicalSpace X] (outer inner : Fin T.edges → Set X)
    (hO : ∀ e, IsOpen (outer e)) (hI : ∀ e, IsClosed (inner e)) (v : Fin (T.edges + 1)) :
    IsOpen (T.rootedCollarRegion outer inner v) := by
  have hin : IsOpen (T.incomingCollar outer v) := by
    cases v using Fin.cases
    · simpa only [incomingCollar_zero] using (isOpen_univ : IsOpen (univ : Set X))
    · rename_i e
      simpa only [incomingCollar_succ] using hO e
  let U (e : Fin T.edges) : Set X := {y | T.parent e = v → y ∉ inner e}
  have hU (e : Fin T.edges) : IsOpen (U e) := by
    by_cases he : T.parent e = v
    · rw [show U e = (inner e)ᶜ by ext y; simp [U,he]]
      exact (hI e).isOpen_compl
    · rw [show U e = univ by ext y; simp [U,he]]
      exact isOpen_univ
  have heq : T.rootedCollarRegion outer inner v = T.incomingCollar outer v ∩ ⋂ e, U e := by
    ext y
    simp only [rootedCollarRegion, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, U]
  rw [heq]
  exact hin.inter (isOpen_iInter_of_finite hU)

variable (hT : T.Valid) {b : ℕ} (R : T.AffineTreeEndRadii hT)
  (p : SewingParameters T.edges b) (hp : SewingPositive p)

local notation "A₀" => T.affineContract hT p (fun e ↦ le_of_lt (hp e))
local notation "S" => PolygonDomain.surface (T.affineParentDomain hT p hp)
local notation "distance" => T.affineCenteredNodeDistance hT p (fun e ↦ le_of_lt (hp e))

private theorem centeredNodeDistance_continuous (e : Fin T.edges) :
    Continuous (fun y : S ↦ distance e y.val) := by
  let v := T.parent e
  let D := T.domain v
  let G := (A₀).gauge v
  have hG : Continuous (fun y : S ↦ G.invFun y.val) :=
    continuousOn_iff_continuous_domRestrict.mp (G.continuous_inv.mono (fun _ hy ↦ hy.1))
  have hW : Continuous (fun y : S ↦ outputHalfPlaneCoordinate D (G.invFun y.val)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hy : y.val ∈ ((A₀).contraction.tree.domain ((A₀).contraction.vertex v)).surface := by
      rw [T.fibreSurface_eq_positiveSurface hT p hp v]
      exact y.property
    have hy' : G.invFun y.val ∈ D.surface := T.affineContract_inverse_maps_surface hT p (fun i ↦ (hp i).le) v hy
    have hD := contDiffAt_outputHalfPlaneCoordinate (d := fun _ : ℂ ↦ D) (z := id)
      contDiffAt_const contDiffAt_id hy'
    change ContinuousAt (outputHalfPlaneCoordinate D ∘ fun w : S ↦ G.invFun w.val) y
    exact hD.continuousAt.comp (x := y) hG.continuousAt
  exact (hW.sub continuous_const).norm

theorem affineCenteredImageRegion_open (v : Fin (T.edges + 1)) :
    IsOpen {y : S | y.val ∈ T.affineCenteredImageRegion hT R p hp v} := by
  let O (e : Fin T.edges) : Set S := {y | distance e y.val < T.affineEdgeOuterRadius hT R e}
  let U (e : Fin T.edges) : Set S := {y | distance e y.val ≤ T.edgeDilation hT p.1 e * (R e.succ).output}
  have hO (e : Fin T.edges) : IsOpen (O e) := isOpen_lt (T.centeredNodeDistance_continuous hT p hp e) continuous_const
  have hU (e : Fin T.edges) : IsClosed (U e) := isClosed_le (T.centeredNodeDistance_continuous hT p hp e) continuous_const
  have heq : {y : S | y.val ∈ T.affineCenteredImageRegion hT R p hp v} = T.rootedCollarRegion O U v := by
    ext y
    cases v using Fin.cases with
    | zero => simp [affineCenteredImageRegion, rootedCollarRegion, affineCenteredInnerCollar, U]
    | succ e => simp [affineCenteredImageRegion, rootedCollarRegion, affineCenteredOuterCollar,
        affineCenteredInnerCollar, O, U]
  rw [heq]
  exact T.rootedCollarRegion_open O U hO hU v

theorem affineCenteredCutFamily_openRegions
    (hBound : ∀ e, T.edgeDilation hT p.1 e * (R e.succ).output < T.affineEdgeOuterRadius hT R e) :
    (T.affineCenteredCutFamily hT R p hp hBound).OpenRegions := by
  intro v
  let G := (A₀).gauge v
  let D := T.domain v
  let P := T.affineParentDomain hT p hp
  let V := T.affineCenteredImageRegion hT R p hp v
  obtain ⟨W,hW,hEq⟩ := isOpen_induced_iff.mp (T.affineCenteredImageRegion_open hT R p hp v)
  let g (z : D.surface) := G.toFun z.val
  have hg : Continuous g := continuousOn_iff_continuous_domRestrict.mp
    (G.continuous.mono (fun _ hz ↦ hz.1))
  have he : {z : D.surface | z.val ∈ (T.affineCenteredCutFamily hT R p hp hBound).region v} =
      g ⁻¹' ((range P.puncture)ᶜ ∩ W) := by
    ext z
    change (z.val ∈ D.surface ∧ g z ∈ V) ↔ g z ∈ (range P.puncture)ᶜ ∧ g z ∈ W
    constructor
    · rintro ⟨_,hz⟩
      have hS : g z ∈ P.surface := hz.1
      exact ⟨hS.2, (Set.ext_iff.mp hEq ⟨g z,hS⟩).mpr hz⟩
    · rintro ⟨hZ,hV⟩
      have hS : g z ∈ P.surface := ⟨G.mapsTo_closed z.property.1,hZ⟩
      exact ⟨z.property,(Set.ext_iff.mp hEq ⟨g z,hS⟩).mp hV⟩
  rw [he]
  exact (P.isOpen_compl_punctures.inter hW).preimage hg

end JainFirst.NativeInterface.V2.DomainTree
