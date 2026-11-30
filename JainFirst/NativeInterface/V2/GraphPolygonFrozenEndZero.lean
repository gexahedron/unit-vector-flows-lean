module

public import JainFirst.Floer.V4.PolygonCharts.PolygonMatchedEndSolution
public import JainFirst.NativeInterface.V2.GraphPolygonFrozenEndReadback
public import JainFirst.NativeInterface.V2.PolygonResidualGerm
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel
import all JainFirst.NativeInterface.Sobolev

/-! The zero required by the chart-symbol identity is the actual selected
polygon equation on the shared end, read in the original graph frame. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer Floer.V4 MarkedAffineSplice

set_option maxHeartbeats 900000

variable {V E O : Type} [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {form : SmoothTwoForm (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {L : O → Set (Dart E → UnitSphere)}
  (P : O → O → StripData form)
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2)
  (X : Fin (n+1) → O)
  (Dsel : FloerGeometry (form := form) L) (hSel : Dsel.MatchesEnds)
  {sides : Fin (n+1) → Set (Dart E → UnitSphere)}
  {ends : Fin (n+1) → C(ChordInterval,Dart E → UnitSphere)}
  (u : Polygon (Dsel.polygonData n X d₀.val) sides ends)
  (F : GraphPolygonReferenceField d₀.val u.toFun) (i : Fin (n+1))

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Geom" => blockFloerGeometry (L := L) P J hJ degree
local notation "K" => FloerGeometry.polygonData (blockFloerGeometry (L := L) P J hJ degree) n X d₀.val
local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "A" => harmonicNormalizedSource hn d₀
local notation "a" => harmonicNormalizedSourceCenter hn d₀
local notation "U" => endHalfStrip (decide (i=0))
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart (K) i)
local notation "eSel" => StripLikeEnd.toFun (PolygonData.endChart (Dsel.polygonData n X d₀.val) i)
local notation "Frozen" => graphPolygonResidualFrozen G φ labels (u.toFun 0) hn d₀ δ P X J hJ

include hSel in
/-- Along the unchanged actual Hamiltonian end, the original finite frozen
coefficient vanishes at the centered selected solution. -/
theorem graphPolygonResidualFrozen_center_zero_on_sharedEnd
    (hPair : (Geom).stripDataAtEnd X i = Dsel.stripDataAtEnd X i)
    (hChart : EqOn (e) (eSel) (U)) {q : ℝ × ℝ} (hq : q ∈ interior (U)) :
    (Frozen) (graphPolygonResidualInput hn d₀ δ F (a) ((e) q) 0) = 0 := by
  let w := (e) q
  let k := fderiv ℝ (e) q (1,0)
  let f₀ := fun z : ℂ ↦ F.tube G φ labels (z,(0 : Fibre))
  have hw := ((K).endChart i).mapsTo_interior q hq
  have hTube : f₀ =ᶠ[𝓝 w] u.toFun := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    exact F.tube_zero G φ labels (DiscBoundaryExpansion.openDisc_subset_surface d₀.val hz)
  have hGerm : ((K).residualAlong f₀ w k : Fibre) = (K).residualAlong u.toFun w k :=
    polygonResidualAlong_eq_of_eventuallyEq (K) hTube k
  have hZero : (K).residualAlong u.toFun w k = 0 :=
    FloerGeometry.residualAlong_eq_zero_on_shared_matched_end (Geom) Dsel
      (blockFloerGeometry_matchesEnds P J hJ degree) hSel X d₀.val u i hPair hChart hq
  obtain ⟨r,_,hr,_,_,f,hf,_⟩ := F.exists_tube_radius G φ labels
  have hr₀ : (0 : Fibre) ∈ ball 0 r := mem_ball_self hr
  let f₁ := f w 0 hr₀
  have h := graphPolygonResidualFrozen_center_end G φ labels hn d₀ δ F P J hJ degree X i
    u.smooth hq 0 f₁ (hf w 0 hr₀)
  let fInv : Fibre ≃L[ℝ] Fibre := f₁.symm
  change _ = fInv ((K).residualAlong f₀ w k) at h
  have hVanishing : ((K).residualAlong f₀ w k : Fibre) = (0 : Fibre) := hGerm.trans hZero
  exact h.trans ((congrArg fInv hVanishing).trans fInv.map_zero)

end JainFirst.NativeInterface.V2
