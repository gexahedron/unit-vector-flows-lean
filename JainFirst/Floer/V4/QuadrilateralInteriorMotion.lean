module

public import JainFirst.Floer.V4.QuadrilateralParentRepresentatives
public import JainFirst.Floer.V4.SpatialJetConvergence
public import JainFirst.NativeInterface.V2.QuadrilateralAngles
import all JainFirst.Floer.V4.QuadrilateralParentRepresentatives
import all JainFirst.Floer.V4.HamiltonianGaugeTransport
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.Polygon
import all JainFirst.NativeInterface.V2.NormalizedDomainChart
import all JainFirst.NativeInterface.V2.NormalizedRepresentativePatch
import all JainFirst.NativeInterface.V2.OneNodeRecovery

/-! The actual normalized parameters and relative gauges for a four-marked limit. -/

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.Floer.V4

open NativeInterface NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

private theorem chosenNormalizedParent_eq (d : PolygonDomain 3) :
    chosenNormalizedParent d = stableNormalizedDomain (by decide) d := by
  classical
  by_cases h : d ∈ NormalizedDomain 3
  · rw [chosenNormalizedParent, dite_eq_left h]
    let X : Fin 4 → PUnit := fun _ ↦ PUnit.unit
    have hconst := componentLimit_of_tendsto_domain (n := 2) X (fun _ ↦ d) d tendsto_const_nhds
    have ht := normalizedParents_tendsto_of_componentLimit_same_arity (by decide : 1 ≤ 2)
      X X (fun _ ↦ d) d (fun _ ↦ DiscAutomorphism.refl) id hconst (fun _ ↦ h)
    apply Subtype.ext
    apply domain_ext
    have hc : Continuous (fun e : PolygonDomain 3 ↦ e.angle) := continuous_induced_dom
    exact tendsto_nhds_unique tendsto_const_nhds ((hc.tendsto _).comp ht)
  · rw [chosenNormalizedParent, dite_eq_right h]

private theorem chosenNormalizedParent_puncture_closed (d : PolygonDomain 3) (i : Fin 4) :
    (chosenNormalizedParent d).val.puncture i ∈ closedDisc :=
  sphere_subset_closedBall ((chosenNormalizedParent d).val.puncture_mem_discBoundary i)

private theorem quadrilateralInteriorMotion {O : Type}
    (X Y : Fin 4 → O) (ds : ℕ → PolygonDomain 3) (d : PolygonDomain 3)
    (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin 4) (hφ : ComponentLimit X Y ds d φ π) :
    let f := chosenParentGauge d
    let es (k : ℕ) := (chosenNormalizedParent (ds k)).val
    let θ (k : ℕ) := (es k).angle 2
    let θ₀ := (chosenNormalizedParent d).val.angle 2
    let R (k : ℕ) := f.symm.trans ((φ k).trans (chosenParentGauge (ds k)))
    X = Y ∧ π = id ∧ Tendsto θ atTop (𝓝 θ₀) ∧
    (∃ a : ℕ → ℝ × ℂ, Tendsto a atTop (𝓝 0) ∧ (∀ k, ‖(a k).2‖ < 1) ∧
      ∀ k, EqOn (R k).toFun (fun z ↦ angularGauge (a k, z)) closedDisc) ∧
    ∃ b : ℕ → ℝ × ℂ, Tendsto b atTop (𝓝 0) ∧ (∀ k, ‖(b k).2‖ < 1) ∧
      ∀ k, EqOn (R k).invFun (fun z ↦ angularGauge (b k, z)) closedDisc := by
  let f := chosenParentGauge d
  let es (k : ℕ) := (chosenNormalizedParent (ds k)).val
  let e := (chosenNormalizedParent d).val
  let A (k : ℕ) := chosenParentGauge (ds k)
  let ψ (k : ℕ) := (φ k).trans (A k)
  let R (k : ℕ) := f.symm.trans (ψ k)
  have hmarks (k : ℕ) (i : Fin 4) := chosenParentGauge_marks (ds k) i
  have hsides (k : ℕ) (i : Fin 4) : MapsTo (A k).toFun ((ds k).side i) ((es k).side i) :=
    fun z hz ↦ chosenParentGauge_sides (ds k) i ▸ mem_image_of_mem _ hz
  have hψ : ComponentLimit X Y es d ψ π := hφ.change_marked_parents A hmarks hsides
  have hXY : X = Y := componentLimit_same_arity_labels_eq (by decide : 1 ≤ 2)
    X Y es d ψ π hψ
  have hπ : π = id := componentLimit_same_arity_cluster_eq_id X Y ds d φ π hφ
  have hlim : Tendsto es atTop (𝓝 e) := by
    have ht := normalizedParents_tendsto_of_componentLimit_same_arity (by decide : 1 ≤ 2)
      X Y es d ψ π hψ (fun k ↦ (chosenNormalizedParent (ds k)).property)
    rw [← chosenNormalizedParent_eq d] at ht
    exact ht
  have hA : Continuous (fun p : PolygonDomain 3 ↦ p.angle) := continuous_induced_dom
  have hθ : Tendsto (fun k ↦ (es k).angle 2) atTop (𝓝 (e.angle 2)) :=
    (((continuous_apply 2).comp hA).tendsto e).comp hlim
  let j : Fin 3 → Fin 4 := Fin.castLE (by decide)
  have hj : Injective j := Fin.castLE_injective _
  let x (k : ℕ) (i : Fin 3) := (R k).invFun ((es k).puncture (j i))
  let y (k : ℕ) (i : Fin 3) := (es k).puncture (j i)
  let p (i : Fin 3) := e.puncture (j i)
  have hpy (k : ℕ) (i : Fin 3) : y k i ∈ closedDisc :=
    chosenNormalizedParent_puncture_closed (ds k) (j i)
  have hpx (k : ℕ) (i : Fin 3) : x k i ∈ closedDisc := (R k).mapsTo_closed_inv (hpy k i)
  have hy (i : Fin 3) : Tendsto (fun k ↦ y k i) atTop (𝓝 (p i)) :=
    ((continuous_domain_puncture (j i)).tendsto e).comp hlim
  have hx (i : Fin 3) : Tendsto (fun k ↦ x k i) atTop (𝓝 (p i)) := by
    have h0 : Tendsto (fun k ↦ (ψ k).invFun (y k i)) atTop (𝓝 (d.puncture (j i))) := by
      simpa only [y, hπ, id_eq] using hψ.2.2.1 (j i)
    have h0' : Tendsto (fun k ↦ (ψ k).invFun (y k i)) atTop (𝓝[closedDisc] (d.puncture (j i))) :=
      tendsto_nhdsWithin_iff.mpr ⟨h0, Eventually.of_forall fun k ↦ (ψ k).mapsTo_closed_inv (hpy k i)⟩
    have hpd : d.puncture (j i) ∈ closedDisc := sphere_subset_closedBall (d.puncture_mem_discBoundary (j i))
    have h := (f.continuous _ hpd).tendsto.comp h0'
    rw [show f.toFun (d.puncture (j i)) = p i from chosenParentGauge_marks d (j i)] at h
    exact h
  have hmatch (k : ℕ) (i : Fin 3) : (R k).toFun (x k i) = y k i := (R k).inverse.2 (hpy k i)
  have hp : Injective p := (polygonDomain_puncture_injective e).comp hj
  exact ⟨hXY, hπ, hθ, angularGauge_params_of_matches R x y p hp hx hy hpx hmatch,
    angularGauge_params_of_matches (fun k ↦ (R k).symm) y x p hp hy hx hpy (fun _ _ ↦ rfl)⟩

end JainFirst.Floer.V4
