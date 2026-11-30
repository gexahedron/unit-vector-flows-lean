module

public import JainFirst.Floer.V4.PairExistence.SpatialWeakBoundaryChain
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.ReImTopology

/-! A moving tube read in an adapted target chart. Its source derivative
contributes the ordinary two derivative slots in the boundary equation. -/

public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.NativeInterface

open JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

local notation "ClosedHalf" => Set.preimage Complex.im (Ici (0 : ℝ))
local notation "Half" Ω => Set.inter (Ω : Set ℂ) ClosedHalf
local notation "EdgePart" U => Set.inter U (Set.preimage (Complex.im ∘ Prod.fst) (Ici (0 : ℝ)))

/-- A genuine adapted boundary coordinate change carries the weak equation
to a smooth nonlinear half-plane system and recovers both coordinate maps. -/
theorem contDiffOn_of_polygonBoundaryGraphChange
    {Ω : Opens ℂ} {W : Set (ℂ × E)} {U : Set (ℂ × (F × F))}
    {u : ℂ → E} {g : ℂ × E → F × F} {k : ℂ × (F × F) → E}
    {J : ℂ → E → E →L[ℝ] E} {η : ℂ → E → E}
    {J' : ℂ → F × F → (F × F) →L[ℝ] (F × F)}
    (h : IsWeakCauchyRiemannOn 4 (Half Ω) J η u)
    (hW : IsOpen W) (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g (EdgePart W))
    (hk : ContDiffOn ℝ ∞ k (EdgePart U))
    (hη : ContDiffOn ℝ ∞ (uncurry η) (EdgePart W))
    (hJ' : ContDiffOn ℝ ∞ (uncurry J') (EdgePart U))
    (hBack : MapsTo (fun z : ℂ × (F × F) ↦ (z.1,k z)) (EdgePart U) (EdgePart W))
    (hGraph : ∀ z ∈ Half Ω, (z,u z) ∈ W)
    (hImage : ∀ z ∈ Half Ω, (z,g (z,u z)) ∈ U)
    (hInverse : ∀ z ∈ Half Ω, k (z,g (z,u z)) = u z)
    (hJ2 : ∀ z ∈ Half Ω, J' z (g (z,u z)) * J' z (g (z,u z)) = -1)
    (hIntertwine : ∀ z ∈ interior (Half Ω), ∀ v : E,
      J' z (g (z,u z)) (fderiv ℝ g (z,u z) (0,v)) =
        fderiv ℝ g (z,u z) (0,J z (u z) v))
    (hTrace : ∀ s : ℝ, (s : ℂ) ∈ Ω → (g (s,u s)).2 = 0)
    (hStd : ∀ s : ℝ, (s : ℂ) ∈ Ω →
      J' s (g (s,u s)) = (-ContinuousLinearMap.snd ℝ F F).prod (ContinuousLinearMap.fst ℝ F F)) :
    ContDiffOn ℝ ∞ (fun z ↦ g (z,u z)) (Half Ω) ∧ ContDiffOn ℝ ∞ u (Half Ω) := by
  let WG : Set (ℂ × E) := EdgePart W
  let UG : Set (ℂ × (F × F)) := EdgePart U
  let s (q : ℂ × (F × F)) : ℂ × E := (q.1,k q)
  let L := fderivWithin ℝ g WG
  let v (z : ℂ) := g (z,u z)
  let η' (z : ℂ) (y : F × F) :=
    let p := s (z,y)
    L p (1,0) + J' z y (L p (I,0)) + L p (0,η p.1 p.2)
  have hUniq : UniqueDiffOn ℝ WG := by
    let B := ClosedHalf ×ˢ (univ : Set E)
    have hEq : WG = B ∩ W := by
      ext q
      change (q ∈ W ∧ 0 ≤ q.1.im) ↔ (0 ≤ q.1.im ∧ q.2 ∈ (univ : Set E)) ∧ q ∈ W
      simp [and_comm]
    rw [hEq]
    exact ((uniqueDiffOn_setOfPred_le_im 0).prod uniqueDiffOn_univ).inter hW
  have hs : ContDiffOn ℝ ∞ s UG := contDiffOn_fst.prodMk hk
  have hL : ContDiffOn ℝ ∞ (fun q ↦ L (s q)) UG :=
    (hg.fderivWithin hUniq (by simp)).comp hs hBack
  have hη' : ContDiffOn ℝ ∞ (uncurry η') UG :=
    ((hL.clm_apply contDiffOn_const).add (hJ'.clm_apply (hL.clm_apply contDiffOn_const))).add
      (hL.clm_apply (contDiffOn_const.prodMk (hη.comp hs hBack)))
  have hWeak : IsWeakCauchyRiemannOn 4 (Half Ω) J' η' v := by
    apply isWeakCauchyRiemannOn_comp_graph_halfPlane (p := 4) (by norm_num) h hW
      (hg.of_le (by simp)) hGraph
    intro z hz a b hab
    have hzH : z ∈ Half Ω := interior_subset hz
    have hzPos : 0 < z.im := ((interior_inter_setOf_im_nonneg Ω.isOpen).subset hz).2
    have h₀ : WG ∈ 𝓝 (z,u z) := inter_mem (hW.mem_nhds (hGraph z hzH))
      (mem_of_superset
        ((isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).mem_nhds hzPos)
        (fun q hq ↦ (show 0 < q.1.im from hq).le))
    have hL₀ : L (z,u z) = fderiv ℝ g (z,u z) := fderivWithin_of_mem_nhds h₀
    let D := fderiv ℝ g (z,u z)
    have hsplit (t : ℂ) (c : E) : D (t,c) = D (t,0) + D (0,c) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    change D (1,a) + J' z (v z) (D (I,b)) =
      L (s (z,v z)) (1,0) + J' z (v z) (L (s (z,v z)) (I,0)) +
        L (s (z,v z)) (0,η (s (z,v z)).1 (s (z,v z)).2)
    have hEq : s (z,v z) = (z,u z) := Prod.ext rfl (hInverse z hzH)
    rw [hEq,hL₀,hsplit 1 a,hsplit I b,map_add,hIntertwine z hz]
    have hsum : D (0,a) + D (0,J z (u z) b) = D (0,η z (u z)) := by
      rw [← map_add, Prod.mk_add_mk, zero_add, hab]
    change D (1,0) + D (0,a) + (J' z (v z) (D (I,0)) + D (0,J z (u z) b)) =
      D (1,0) + J' z (v z) (D (I,0)) + D (0,η z (u z))
    rw [← hsum]
    abel
  have hv : ContDiffOn ℝ ∞ v (Half Ω) :=
    contDiffOn_of_isWeakCauchyRiemannOn_halfPlane_prod hU hJ' hη' hImage
      ((ae_restrict_mem (Ω.isOpen.measurableSet.inter
        (isClosed_le continuous_const Complex.continuous_im).measurableSet)).mono hJ2)
      hTrace hStd hWeak
  exact ⟨hv, (hk.comp (contDiffOn_id.prodMk hv) (fun z hz ↦ ⟨hImage z hz,hz.2⟩)).congr
    (fun z hz ↦ (hInverse z hz).symm)⟩

end JainFirst.NativeInterface
