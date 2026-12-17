module

public import Mathlib.Topology.MetricSpace.Thickening

/-! A uniform comparison in the genuine open finite feature domain
near a compact family of exact stationary features. -/

public noncomputable section

open Function Metric Set

namespace JainFirst.Floer.V4

set_option maxHeartbeats 2400000

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

/-- In one actual open feature neighbourhood, the difference from the
finite model on a compact stationary locus is uniformly small. -/
theorem exists_uniform_near_compact_spliceModel (f : X → Y) {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContinuousOn f U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ x ∈ K, ∀ y : X, dist y x < η → y ∈ U ∧ dist (f y) (f x) < ε := by
  let D : Set (X × X) := (fun x : X ↦ (x,x)) '' K
  let V : Set (X × X) := (U ×ˢ U) ∩ (fun q : X × X ↦ dist (f q.2) (f q.1)) ⁻¹' Iio ε
  have h0 : MapsTo (Prod.fst : X × X → X) (U ×ˢ U) U := fun _ h ↦ h.1
  have h1 : MapsTo (Prod.snd : X × X → X) (U ×ˢ U) U := fun _ h ↦ h.2
  have hC : ContinuousOn (fun q : X × X ↦ dist (f q.2) (f q.1)) (U ×ˢ U) :=
    continuous_dist.comp_continuousOn ((hf.comp continuous_snd.continuousOn h1).prodMk
      (hf.comp continuous_fst.continuousOn h0))
  have hV : IsOpen V := hC.isOpen_inter_preimage (hU.prod hU) isOpen_Iio
  have hD : IsCompact D := hK.image (continuous_id.prodMk continuous_id)
  have hDV : D ⊆ V := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨hKU hx,hKU hx⟩,by simpa only [mem_preimage,mem_Iio,dist_self] using hε⟩
  obtain ⟨η,hη,hThick⟩ := hD.exists_cthickening_subset_open hV hDV
  refine ⟨η,hη,fun x hx y hxy ↦ ?_⟩
  have hdist : dist (x,y) (x,x) ≤ η := by
    rw [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg : 0 ≤ dist y x)]
    exact hxy.le
  have hmem : (x,y) ∈ cthickening η D :=
    mem_cthickening_of_dist_le (x,y) (x,x) η D ⟨x,hx,rfl⟩ hdist
  have h := hThick hmem
  exact ⟨h.1.2,h.2⟩

end JainFirst.Floer.V4
