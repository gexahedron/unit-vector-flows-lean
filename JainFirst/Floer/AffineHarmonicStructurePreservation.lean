module

public import JainFirst.Floer.AffineHarmonicPlateauTransport
public import JainFirst.Floer.AffineStructurePlateaus

/-! Literal compatible-structure plateaus survive sewing of previously selected polygons. -/

public noncomputable section

open Complex Function Set TauCeti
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

variable (hB : ∀ e, T.edgeDilation hT p.1 e * (harmonicAffineEndRadii (T.domain e.succ) (hT.1 e.succ)).output <
  T.affineEdgeOuterRadius hT (fun v ↦ harmonicAffineEndRadii (T.domain v) (hT.1 v)) e)

local notation "C" => T.affineCenteredCutFamily hT R p hp hB

/-- An exact glued structure keeps the shared harmonic plateau specification.
The old component fields are arbitrary selected data with their literal plateaus. -/
theorem affineCentered_preserves_structurePlateaus (P : O × O → StripData form)
    (D : ∀ v : Fin (T.edges + 1), PolygonData (T.domain v) form) (F : PolygonData DP form)
    (hD : ∀ v, ((R) v).StructurePlateaus (D v) (P ∘ T.punctureLabels v))
    (hPull : ∀ v z, z ∈ (C).region v →
      F.complexStructure (((A).gauge v).toFun z) = (D v).complexStructure z) :
    (RP).StructurePlateaus F (P ∘ (Fibre).punctureLabels 0) where
  input j := by
    intro y hy hY
    let x := (A).contraction.inputs.symm ⟨0,j⟩
    let v := x.val.1
    let i := x.val.2
    let g := (A).gauge v
    let z := g.invFun y
    obtain ⟨_,hZ,hCap,hTime,hLabels,_⟩ := T.affineCentered_inputPlateau_transport hT p hp hB j hy hY
    have hzS : z ∈ (T.domain v).surface := (C).region_subset_surface v hZ
    calc
      F.complexStructure y = (D v).complexStructure z := by rw [← g.inverse.2 hy.1]; exact hPull v z hZ
      _ = (P (T.punctureLabels v i.succ)).complexStructure.freezeSmooth (affineNeckTime (T.domain v) i z) :=
        (hD v).input i hzS hCap
      _ = _ := by rw [hLabels,← hTime]; rfl
  output := by
    intro y hy hY
    let g := (A).gauge 0
    let z := g.invFun y
    obtain ⟨_,hZ,hExt,hTime,hLabels⟩ := T.affineCentered_outputPlateau_transport hT p hp hB hy hY
    have hzS : z ∈ (T.domain 0).surface := (C).region_subset_surface 0 hZ
    calc
      F.complexStructure y = (D 0).complexStructure z := by rw [← g.inverse.2 hy.1]; exact hPull 0 z hZ
      _ = (P (T.punctureLabels 0 0)).complexStructure.freezeSmooth _ := (hD 0).output hzS hExt
      _ = _ := by rw [hLabels,← hTime]; rfl

end JainFirst.NativeInterface.V2.DomainTree

