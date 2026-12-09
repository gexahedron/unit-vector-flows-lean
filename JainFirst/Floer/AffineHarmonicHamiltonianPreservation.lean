module

public import JainFirst.Floer.AffineHamiltonianPlateaus
public import JainFirst.Floer.AffineHarmonicPlateauTransport
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.NativeInterface.V2.AffineTreeFibreEnds
import all JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.V2.SewingHamiltonianGluing

/-! The harmonic Hamiltonian plateaus of the selected components persist after sewing. -/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  (T : DomainTree O) (hT : T.Valid) {b : ℕ} (p : SewingParameters T.edges b) (hp : SewingPositive p)

local notation "hn" => (fun e ↦ le_of_lt (hp e))
local notation "A" => T.affineContract hT p hn
local notation "Fibre" => EdgeSetContraction.tree (AffineContraction.contraction (A))
local notation "DP" => DomainTree.domain (Fibre) 0
local notation "R" => (fun v ↦ harmonicAffineEndRadii (T.domain v) (And.left hT v))
local notation "RP" => harmonicAffineEndRadii DP (And.left (EdgeSetContraction.valid (AffineContraction.contraction (A))) 0)

variable (hB : ∀ e, T.edgeDilation hT p.1 e *
    (harmonicAffineEndRadii (T.domain e.succ) (hT.1 e.succ)).output <
      T.affineEdgeOuterRadius hT (fun v ↦ harmonicAffineEndRadii (T.domain v) (hT.1 v)) e)

local notation "C" => T.affineCenteredCutFamily hT R p hp hB

private theorem centeredGauge_inverse_output (v : Fin (T.edges + 1)) :
    ((A).gauge v).invFun ((DP).puncture 0) = (T.domain v).puncture 0 := by
  have h := (A).outputPoint_eq v
  rw [affinePositiveVertex_eq_zero T hT p hp ((A).contraction.vertex v)] at h
  exact (congrArg ((A).gauge v).invFun h).symm.trans
    (((A).gauge v).inverse.1 (sphere_subset_closedBall ((T.domain v).puncture_mem_discBoundary 0)))

/-- Exact pullback on the selected cuts preserves both Hamiltonian plateau
conditions. The component datum is the one already chosen on each body. -/
theorem affineCentered_preserves_hamiltonianPlateaus (P : O × O → StripData form)
    (D : ∀ v : Fin (T.edges + 1), PolygonData (T.domain v) form) (F : PolygonData DP form)
    (hD : ∀ v, ((R) v).HamiltonianPlateaus (D v) (P ∘ T.punctureLabels v))
    (hPull : ∀ v z, z ∈ (C).region v → ∀ x,
      (F.hamiltonianForm (((A).gauge v).toFun z) x).comp
        (fderivWithin ℝ ((A).gauge v).toFun closedDisc z) = (D v).hamiltonianForm z x) :
    (RP).HamiltonianPlateaus F (P ∘ (Fibre).punctureLabels 0) where
  input j := by
    intro y hy hY x
    let a := (A).contraction.inputs.symm ⟨0,j⟩
    let v := a.val.1
    let i := a.val.2
    let g := (A).gauge v
    let z := g.invFun y
    obtain ⟨_,hZ,hCap,_,hLabels,hMark⟩ := T.affineCentered_inputPlateau_transport hT p hp hB j hy hY
    have hzS : z ∈ (T.domain v).surface := (C).region_subset_surface v hZ
    have hIn : g.invFun ((DP).puncture j.succ) = (T.domain v).puncture i.succ :=
      (congrArg g.invFun hMark).symm.trans (g.inverse.1 (sphere_subset_closedBall
        ((T.domain v).puncture_mem_discBoundary i.succ)))
    have hK := hPull v z hZ x
    rw [g.inverse.2 hy.1] at hK
    have h := (hD v).input i hzS hCap x
    change (D v).hamiltonianForm z x = affineNeckCovector (P (T.punctureLabels v i.succ)).hamiltonian
      (T.domain v) i z x at h
    rw [hLabels] at h
    exact eq_affineNeckCovector_of_pullback _ (T.domain v) DP i j g
      (T.centeredGauge_inverse_output hT p hp v) hIn hy x _ (hK.trans h)
  output := by
    intro y hy hY x
    let g := (A).gauge 0
    let z := g.invFun y
    let i : Fin (T.arity 0) := ⟨0,(by decide : (1 : ℕ) ≤ 2).trans (hT.1 0)⟩
    let j : Fin ((Fibre).arity 0) := ⟨0,(by decide : (1 : ℕ) ≤ 2).trans ((A).contraction.valid.1 0)⟩
    obtain ⟨_,hZ,hExt,_,hLabels⟩ := T.affineCentered_outputPlateau_transport hT p hp hB hy hY
    have hzS : z ∈ (T.domain 0).surface := (C).region_subset_surface 0 hZ
    have hIn : g.invFun ((DP).puncture j.succ) = (T.domain 0).puncture i.succ :=
      (congrArg g.invFun (T.affineContract_root_firstInput_mark hT p hp)).symm.trans
        (g.inverse.1 (sphere_subset_closedBall ((T.domain 0).puncture_mem_discBoundary i.succ)))
    have hK := hPull 0 z hZ x
    rw [g.inverse.2 hy.1] at hK
    have h := (hD 0).output hzS hExt x
    change (D 0).hamiltonianForm z x = affineNeckCovector (P (T.punctureLabels 0 0)).hamiltonian
      (T.domain 0) i z x at h
    rw [hLabels] at h
    exact eq_affineNeckCovector_of_pullback _ (T.domain 0) DP i j g
      (T.centeredGauge_inverse_output hT p hp 0) hIn hy x _ (hK.trans h)

end JainFirst.NativeInterface.V2.DomainTree
