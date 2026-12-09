module

public import JainFirst.Unconditional.Polygon.Caps.Excision.ExcisionGauge
public import JainFirst.Unconditional.Polygon.Caps.Excision.TotallyRealFrames
public import JainFirst.Unconditional.Polygon.Caps.CapNeckInstances
public import JainFirst.Unconditional.Polygon.Caps.CapTransfer

/-!
# The glued boundary planes on the polygon side (node `linear-excision`, LE-1)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c (11.9): the glued boundary condition is
the image of the literal boundary planes under the complex trivialization. McDuff–Salamon,
*J-holomorphic curves*, Theorem C.1.10, needs a totally real loop in `ℂʳ`.

* `excisionGauge_injective`: the glued gauge is injective on the surface.
* `polygonPlanes_body`, `polygonPlanes_collar`, `polygonPlanes_isMaximalTotallyReal`: the literal planes
  `planes M.A i w` are maximal totally real for the glued structure `excisionJ M w` (body: Lagrangian for
  the constant form and `Jc` compatible; collar: transported to the constant end planes by `C`, kept
  totally real for `P' = complexPath P̃ J β` by the margin (E3), `endPrincipal_near`).
* `gluedPolygonPlane_isMaximalTotallyReal`: `(planes M.A i w).map (excisionGauge M w)` is maximal totally
  real in `ℂʳ`.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Centre

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "rk" => Fintype.card Dt
local notation "J₀" => potentialProductStructure Dt
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val
local notation "Rh" => harmonicAffineEndRadii d₀.val hn

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)


/-! ### Linear algebra -/

section LinearAlgebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem injective_of_isUnit {A : V →L[ℝ] V} (hA : IsUnit A) : Function.Injective A := by
  have e : ∀ v, Ring.inverse A (A v) = v := fun v ↦ by
    simpa using congrArg (fun T : V →L[ℝ] V ↦ T v) (Ring.inverse_mul_cancel _ hA)
  intro x y h
  rw [← e x, ← e y, h]

theorem injective_inverse_of_isUnit {A : V →L[ℝ] V} (hA : IsUnit A) :
    Function.Injective (Ring.inverse A : V →L[ℝ] V) := by
  have e : ∀ v, A (Ring.inverse A v) = v := fun v ↦ by
    simpa using congrArg (fun T : V →L[ℝ] V ↦ T v) (Ring.mul_inverse_cancel _ hA)
  intro x y h
  rw [← e x, ← e y, h]

/-- Maximal total reality is invariant under conjugation by a linear automorphism. -/
theorem isMaximalTotallyReal_conj (e : V ≃ₗ[ℝ] V) (P : V →ₗ[ℝ] V) {L : Submodule ℝ V}
    (hP : IsMaximalTotallyReal P L) :
    IsMaximalTotallyReal ((e : V →ₗ[ℝ] V) ∘ₗ P ∘ₗ (e.symm : V →ₗ[ℝ] V))
      (L.map (e : V →ₗ[ℝ] V)) := by
  rw [isMaximalTotallyReal_iff] at hP ⊢
  have h := (Submodule.orderIsoMapComap e).isCompl_iff.1 hP
  simp only [Submodule.orderIsoMapComap_apply] at h
  have hc : ((e : V →ₗ[ℝ] V) ∘ₗ P ∘ₗ (e.symm : V →ₗ[ℝ] V)) ∘ₗ (e : V →ₗ[ℝ] V) =
      (e : V →ₗ[ℝ] V) ∘ₗ P := LinearMap.ext fun v ↦ by simp
  rw [← Submodule.map_comp, hc, Submodule.map_comp]
  exact h

/-- A plane that is maximal totally real for an injective `J` and disjoint from its image under an
injective `P` is maximal totally real for `P` (dimension count). -/
theorem isMaximalTotallyReal_of_disjoint [FiniteDimensional ℝ V] {J P : V →ₗ[ℝ] V}
    (hJinj : Function.Injective J) (hPinj : Function.Injective P) {L : Submodule ℝ V}
    (hJL : IsMaximalTotallyReal J L) (hd : Disjoint L (L.map P)) : IsMaximalTotallyReal P L := by
  rw [isMaximalTotallyReal_iff] at hJL ⊢
  have h1 := Submodule.finrank_add_eq_of_isCompl hJL
  have h2 : Module.finrank ℝ (L.map J) = Module.finrank ℝ L :=
    (Submodule.equivMapOfInjective J hJinj L).finrank_eq.symm
  have h3 : Module.finrank ℝ (L.map P) = Module.finrank ℝ L :=
    (Submodule.equivMapOfInjective P hPinj L).finrank_eq.symm
  exact (Submodule.isCompl_iff_disjoint L (L.map P) (by omega)).2 hd

end LinearAlgebra

/-! ### Injectivity of the glued gauge -/

section Injective

variable (k : Fin (n + 1))

theorem selectedEnd_C_injective {q : Point}
    (hq : q ∈ endDeep (decide (k = 0)) (selectedEndModel M k).start) :
    Function.Injective ((selectedEndModel M k).C q) := by
  intro x y h
  have := congrArg ((selectedEndModel M k).Ci q) h
  rwa [((selectedEndModel M k).C_inv q hq x).1, ((selectedEndModel M k).C_inv q hq y).1] at this

theorem selectedEnd_Ci_injective {q : Point}
    (hq : q ∈ endDeep (decide (k = 0)) (selectedEndModel M k).start) :
    Function.Injective ((selectedEndModel M k).Ci q) := by
  intro x y h
  have := congrArg ((selectedEndModel M k).C q) h
  rwa [((selectedEndModel M k).C_inv q hq x).2, ((selectedEndModel M k).C_inv q hq y).2] at this

theorem endHat_injective : Function.Injective (endHat M k) := by
  have hq := endStar_deep M k
  have hs := endChart_mem_surface_of_deep M k hq
  have hu := endFrame_isUnit M k hq.2 (endStar_collar M k)
  intro x y h
  change selectedBodyGauge M _ ((selectedEndModel M k).Ci _ (endFrame M k _ x)) =
    selectedBodyGauge M _ ((selectedEndModel M k).Ci _ (endFrame M k _ y)) at h
  exact injective_of_isUnit hu
    (selectedEnd_Ci_injective M k hq (selectedBodyGauge_injective M hs h))

theorem endGauge_injective {q : Point} (hq : q ∈ endCollar k (selectedDeepDepth M k - 1)) :
    Function.Injective (endGauge M k q) := by
  have hd := endCollar_subset_endDeep M k hq
  have hu := endFrame_isUnit M k hq.1 hq.2
  intro x y h
  change endHat M k (Ring.inverse (endFrame M k q) ((selectedEndModel M k).C q x)) =
    endHat M k (Ring.inverse (endFrame M k q) ((selectedEndModel M k).C q y)) at h
  exact selectedEnd_C_injective M k hd (injective_inverse_of_isUnit hu (endHat_injective M k h))

theorem endTransition_injective {q : Point} (hq : q ∈ endCollar k (selectedDeepDepth M k - 1)) :
    Function.Injective (endTransition M k q) := by
  have hs := endChart_mem_surface_of_deep M k (endCollar_subset_endDeep M k hq)
  intro x y h
  change endGauge M k q (selectedBodyGaugeInv M _ x) = endGauge M k q (selectedBodyGaugeInv M _ y) at h
  have h' := endGauge_injective M k hq h
  rw [← selectedBodyGauge_inv M hs x, ← selectedBodyGauge_inv M hs y, h']

theorem endPatched_injective {q : Point} (hq : q ∈ endCollar k (selectedDeepDepth M k - 1)) :
    Function.Injective (endPatched M k q) := by
  by_cases hs : selectedDeepDepth M k - 1 / 4 < signedStripTailLength (decide (k = 0)) q
  · rw [endPatched_eq_end M k hs]
    exact endGauge_injective M k hq
  · have ha : signedStripTailLength (decide (k = 0)) q < selectedDeepDepth M k := by
      linarith [not_lt.1 hs]
    have hsurf := endChart_mem_surface_of_deep M k (endCollar_subset_endDeep M k hq)
    obtain ⟨hr, hrl, -⟩ := endRetract_mem M k hq.1 hq.2 ha
    rw [endPatched_eq_formula M k hq.1 hq.2]
    intro x y h
    change endTransition M k _ (selectedBodyGauge M _ x) =
      endTransition M k _ (selectedBodyGauge M _ y) at h
    exact selectedBodyGauge_injective M hsurf (endTransition_injective M k ⟨hr, hrl⟩ h)

end Injective

/-- **The glued gauge is injective** at every surface point. -/
theorem excisionGauge_injective {w : ℂ} (hw : w ∈ d₀.val.surface) :
    Function.Injective (excisionGauge M w) := by
  by_cases h : ∃ k, selectedDeepDepth M k - 1 < (Rh).endDepth k w
  · obtain ⟨k, hk⟩ := h
    rw [excisionGauge_eq_end M hw hk]
    exact endPatched_injective M k (chartCoordinate_mem_endCollar hw hk)
  · rw [excisionGauge_eq_body M fun k hk ↦ h ⟨k, hk⟩]
    exact selectedBodyGauge_injective M hw

/-! ### Total reality of the polygon planes for the glued structure -/

/-- The literal linearized boundary planes of the selected polygon. -/
@[expose] def polygonPlanes : Fin (n + 1) → ℂ → Submodule ℝ Fibre :=
  GraphPolygonReferenceField.planes G φ (FloerGeometry.sideLabels X) M.A u.onSide

/-- On a side, the polygon planes are maximal totally real for the body structure. -/
theorem polygonPlanes_body {i : Fin (n + 1)} {w : ℂ} (hw : w ∈ d₀.val.side i) :
    IsMaximalTotallyReal (selectedBodyJ M w : Fibre →ₗ[ℝ] Fibre) (polygonPlanes M i w) := by
  have hwS := side_subset_surface' d₀.val i hw
  rw [selectedBodyJ_eq M hwS]
  exact (GraphPolygonReferenceField.planes_isLagrangian G φ (FloerGeometry.sideLabels X) M.A
    u.onSide hw).isMaximalTotallyReal_of_compatible ((selectedBody_spec M).2.2.1 w)

section Collar

variable (k : Fin (n + 1))

theorem endJ_injective : Function.Injective (endJ M k) := by
  intro x y h
  have := congrArg (endJ M k) h
  rwa [endJ_endJ, endJ_endJ, neg_inj] at this

/-- The constant end planes are maximal totally real for `J_k`. -/
theorem endJ_planes_isMaximalTotallyReal (b : Bool) (s : ℝ) :
    IsMaximalTotallyReal (endJ M k : Fibre →ₗ[ℝ] Fibre) ((selectedEndModel M k).c.planes b s) := by
  cases b
  · exact (selectedEndModel M k).c.lowerLagrangian.isMaximalTotallyReal_of_compatible
      (selectedEndModel M k).c.compatible
  · exact (selectedEndModel M k).c.upperLagrangian.isMaximalTotallyReal_of_compatible
      (selectedEndModel M k).c.compatible

/-- The (E3) margin bound, extended from the open strip to the closed collar. -/
theorem endP_margin {θ : ℝ}
    (hbound : ∀ q ∈ openStrip, selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q →
      (2 * ‖endJ M k‖ ^ 2 + 1) *
        ‖(selectedEndModel M k).sym q - stripTailConstantSymbol (endJ M k)‖ ≤ θ / 2)
    {q : Point} (hq : q ∈ Floer.closedStrip)
    (hl : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q) :
    (2 * ‖endJ M k‖ ^ 2 + 1) * ‖endP M k q - endJ M k‖ ≤ θ / 2 := by
  have hU : IsOpen {p : Point | selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) p} :=
    isOpen_depth_gt k _
  have hs := ((selectedDeep_spec M).2.2.2.2 k).1
  have h1 : closure (openStrip ∩
      {p : Point | selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) p}) ⊆
      Floer.closedStrip ∩
        {p : Point | selectedDeepDepth M k - 1 ≤ signedStripTailLength (decide (k = 0)) p} :=
    closure_minimal (fun p hp ↦ ⟨Ioo_subset_Icc_self hp.1,
      le_of_lt (show selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) p from hp.2)⟩)
      ((isClosed_Icc.preimage continuous_snd).inter
        (isClosed_le continuous_const (contDiff_signedStripTailLength _).continuous))
  have hcl : closure (openStrip ∩
      {p : Point | selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) p}) ⊆
      endDeep (decide (k = 0)) (selectedEndModel M k).start := by
    intro p hp
    obtain ⟨hpc, hpd⟩ := h1 hp
    have hpd' : selectedDeepDepth M k - 1 ≤ signedStripTailLength (decide (k = 0)) p := hpd
    exact ⟨show (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) p by linarith,
      hpc⟩
  have hf : ContinuousOn (fun p ↦ (2 * ‖endJ M k‖ ^ 2 + 1) * ‖endP M k p - endJ M k‖)
      (closure (openStrip ∩
        {p : Point | selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) p})) :=
    (continuousOn_const.mul ((continuousOn_endP M k).sub continuousOn_const).norm).mono hcl
  refine le_on_closure (fun p (hp : p ∈ openStrip ∩
      {p : Point | selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) p}) ↦ ?_) hf
    continuousOn_const (closure_openStrip_inter hU ⟨hq, hl⟩)
  have hst := start_lt_of_collar M k hp.2
  rw [← selectedEnd_jetPrincipal M k hp.1 hst]
  exact (mul_le_mul_of_nonneg_left (norm_jetPrincipal_sub_le _ _) (by positivity)).trans
    (hbound p hp.1 hp.2)

/-- **The replaced structure stays within the margin** on the closed collar. -/
theorem endPrincipal_near {θ : ℝ}
    (hbound : ∀ q ∈ openStrip, selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q →
      (2 * ‖endJ M k‖ ^ 2 + 1) *
        ‖(selectedEndModel M k).sym q - stripTailConstantSymbol (endJ M k)‖ ≤ θ / 2)
    {q : Point} (hq : q ∈ Floer.closedStrip)
    (hl : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q) :
    ‖endPrincipal M k q - endJ M k‖ ≤ θ / 2 := by
  have h1 := endP_margin M k hbound hq hl
  have h2 : ‖endPrincipal M k q - endP M k q‖ ≤ 2 * ‖endJ M k‖ ^ 2 * ‖endP M k q - endJ M k‖ :=
    norm_complexPath_sub_le (endP_mul_self M k (endDeep_of_collar M k hq hl)) (endJ_mul_self M k)
      (endBeta_mem M k q).1 (endBeta_mem M k q).2 (selectedEnd_small M k hq hl)
  calc ‖endPrincipal M k q - endJ M k‖
      ≤ ‖endPrincipal M k q - endP M k q‖ + ‖endP M k q - endJ M k‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (2 * ‖endJ M k‖ ^ 2 + 1) * ‖endP M k q - endJ M k‖ := by linarith
    _ ≤ θ / 2 := h1

theorem endPrincipal_injective {q : Point} (hq : q ∈ Floer.closedStrip)
    (hl : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q) :
    Function.Injective (endPrincipal M k q) := by
  have hu := endFrame_isUnit M k hq hl
  intro x y h
  rw [endPrincipal_eq] at h
  change endFrame M k q (endJ M k (Ring.inverse (endFrame M k q) x)) =
    endFrame M k q (endJ M k (Ring.inverse (endFrame M k q) y)) at h
  exact injective_inverse_of_isUnit hu (endJ_injective M k (injective_of_isUnit hu h))

end Collar

/-- On a side point of a collar, the polygon planes are maximal totally real for the replaced
structure `C⁻¹ P' C` (the (E3) margin keeps the constant end planes totally real for `P'`). -/
theorem polygonPlanes_collar {i k : Fin (n + 1)} {w : ℂ} (hw : w ∈ d₀.val.side i)
    (hk : selectedDeepDepth M k - 1 < (Rh).endDepth k w) :
    IsMaximalTotallyReal (endStructure M k ((Rh).chartCoordinate k w) : Fibre →ₗ[ℝ] Fibre)
      (polygonPlanes M i w) := by
  have hwS := side_subset_surface' d₀.val i hw
  obtain ⟨θ, hθ, hdisj, hbound⟩ := selectedDeep_collar_margin M k
  have hqc := chartCoordinate_mem_endCollar hwS hk
  have hd := endCollar_subset_endDeep M k hqc
  have hpos : 0 < signedStripTailLength (decide (k = 0)) ((Rh).chartCoordinate k w) := by
    have := selectedDeepDepth_pos M k
    linarith [hqc.2]
  obtain ⟨b', hb', hH, he⟩ := exists_side_point (selectedEndModel M k) hwS
    (side_subset_discBoundary d₀.val i hw) hpos
  have hik := side_eq_of_mem (selectedEndModel M k) hw hH he
  have htr := (selectedEndModel M k).trace b' ((Rh).chartCoordinate k w).1 hH
    (by rw [← hb']; exact hd.1)
  rw [he, ← hb', ← hik] at htr
  have hP := isMaximalTotallyReal_of_disjoint (endJ_injective M k)
    (endPrincipal_injective M k hqc.1 hqc.2)
    (endJ_planes_isMaximalTotallyReal M k b' ((Rh).chartCoordinate k w).1)
    (hdisj _ (le_trans (endPrincipal_near M k hbound hqc.1 hqc.2) (by linarith)) b' _)
  let e : Fibre ≃ₗ[ℝ] Fibre := LinearEquiv.ofLinearMap
    (((selectedEndModel M k).Ci ((Rh).chartCoordinate k w) : Fibre →L[ℝ] Fibre) : Fibre →ₗ[ℝ] Fibre)
    (((selectedEndModel M k).C ((Rh).chartCoordinate k w) : Fibre →L[ℝ] Fibre) : Fibre →ₗ[ℝ] Fibre)
    (LinearMap.ext fun v ↦ ((selectedEndModel M k).C_inv _ hd v).1)
    (LinearMap.ext fun v ↦ ((selectedEndModel M k).C_inv _ hd v).2)
  have hconj := isMaximalTotallyReal_conj e _ hP
  have hmap : ((selectedEndModel M k).c.planes b' ((Rh).chartCoordinate k w).1).map
      (e : Fibre →ₗ[ℝ] Fibre) = polygonPlanes M i w := by
    ext v
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine (htr _).1 ?_
      change (selectedEndModel M k).C _ ((selectedEndModel M k).Ci _ y) ∈ _
      rwa [((selectedEndModel M k).C_inv _ hd y).2]
    · intro hv
      exact ⟨(selectedEndModel M k).C _ v, (htr v).2 hv, ((selectedEndModel M k).C_inv _ hd v).1⟩
  have hlin : (e : Fibre →ₗ[ℝ] Fibre) ∘ₗ
      ((endPrincipal M k ((Rh).chartCoordinate k w) : Fibre →L[ℝ] Fibre) : Fibre →ₗ[ℝ] Fibre) ∘ₗ
      (e.symm : Fibre →ₗ[ℝ] Fibre) =
      ((endStructure M k ((Rh).chartCoordinate k w) : Fibre →L[ℝ] Fibre) : Fibre →ₗ[ℝ] Fibre) :=
    LinearMap.ext fun v ↦ rfl
  rw [hmap, hlin] at hconj
  exact hconj

/-- **The polygon planes are maximal totally real for the glued structure** at every side point. -/
theorem polygonPlanes_isMaximalTotallyReal {i : Fin (n + 1)} {w : ℂ} (hw : w ∈ d₀.val.side i) :
    IsMaximalTotallyReal (excisionJ M w : Fibre →ₗ[ℝ] Fibre) (polygonPlanes M i w) := by
  have hwS := side_subset_surface' d₀.val i hw
  by_cases h : ∃ k, selectedDeepDepth M k - 1 < (Rh).endDepth k w
  · obtain ⟨k, hk⟩ := h
    rw [excisionJ_eq_end M hwS hk]
    exact polygonPlanes_collar M hw hk
  · rw [excisionJ_eq_body M fun k hk ↦ h ⟨k, hk⟩]
    exact polygonPlanes_body M hw

/-- **LE-1, polygon side: the glued planes `G(w) (planes M.A i w)` are maximal totally real in
`ℂʳ`** at every side point of the selected polygon. -/
theorem gluedPolygonPlane_isMaximalTotallyReal {i : Fin (n + 1)} {w : ℂ} (hw : w ∈ d₀.val.side i) :
    IsMaximalTotallyReal (imagUnit rk)
      ((polygonPlanes M i w).map (excisionGauge M w : Fibre →ₗ[ℝ] (Fin rk → ℂ))) := by
  have hwS := side_subset_surface' d₀.val i hw
  exact isMaximalTotallyReal_map_of_complex (excisionJ M w) (polygonPlanes_isMaximalTotallyReal M hw)
    finrank_fibre (excisionGauge_injective M hwS) (excisionGauge_complex M hwS)


/-! ### The cap side -/

/-- The cap gauge is injective. -/
theorem excisionCapGauge_injective (k : Fin (n + 1)) : Function.Injective (excisionCapGauge M k) := by
  intro x y h
  change endHat M k (Ring.inverse ((2 : ℝ) • endJ M k) x) =
    endHat M k (Ring.inverse ((2 : ℝ) • endJ M k) y) at h
  have h' := endHat_injective M k h
  rw [inverse_two_smul_endJ] at h'
  have h'' : endJ M k x = endJ M k y := by
    have := congrArg (fun v ↦ (-2 : ℝ) • v) h'
    simpa [smul_smul] using this
  exact endJ_injective M k h''

/-- **LE-1, input cap side**: the cap planes of an input end, read through the cap gauge, are maximal
totally real in `ℂʳ`. -/
theorem gluedInputCapPlane_isMaximalTotallyReal (i : Fin (n + 1))
    (γ : CapPath (selectedEndModel M i).c.form (selectedEndModel M i).c.complexStructure
      (selectedEndModel M i).c.lowerPlane (selectedEndModel M i).c.upperPlane) (L : ℝ) (w : ℂ) :
    IsMaximalTotallyReal (imagUnit rk)
      ((inputCapPlanes (Rh) γ i L 0 w).map (excisionCapGauge M i : Fibre →ₗ[ℝ] (Fin rk → ℂ))) :=
  isMaximalTotallyReal_map_of_complex (endJ M i)
    (inputCapPlanes_isMaximalTotallyReal (Rh) (selectedEndModel M i).c.compatible γ i L 0 w)
    finrank_fibre (excisionCapGauge_injective M i) (excisionCapGauge_complex M i)

/-- **LE-1, output cap side**: the cap planes of the output end, read through the cap gauge, are
maximal totally real in `ℂʳ`. -/
theorem gluedOutputCapPlane_isMaximalTotallyReal
    (γ : CapPath (selectedEndModel M 0).c.form (selectedEndModel M 0).c.complexStructure
      (selectedEndModel M 0).c.upperPlane (selectedEndModel M 0).c.lowerPlane) (L : ℝ) (w : ℂ) :
    IsMaximalTotallyReal (imagUnit rk)
      ((outputCapPlanes (Rh) γ L 0 w).map (excisionCapGauge M 0 : Fibre →ₗ[ℝ] (Fin rk → ℂ))) :=
  isMaximalTotallyReal_map_of_complex (endJ M 0)
    (outputCapPlanes_isMaximalTotallyReal (Rh) (selectedEndModel M 0).c.compatible γ L 0 w)
    finrank_fibre (excisionCapGauge_injective M 0) (excisionCapGauge_complex M 0)

end JainFirst.Unconditional.Polygon.Caps.Excision
