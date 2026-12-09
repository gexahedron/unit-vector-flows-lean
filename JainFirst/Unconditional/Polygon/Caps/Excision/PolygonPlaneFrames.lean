module

public import JainFirst.Unconditional.Polygon.Caps.Excision.GluedPlanes
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonTraceSpan
import all JainFirst.Unconditional.Polygon.Caps.Excision.TotallyRealFrames

/-!
# Smooth local frames of the glued boundary planes (node `linear-excision`, LE-1)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c (11.9): the glued boundary condition of
the capped polygon is a loop of totally real planes; the closed-disc operator of McDuff–Salamon,
*J-holomorphic curves*, 2nd ed., Theorem C.1.10, needs it smooth (`IsSmoothTotallyRealBoundary`),
which `HasLocalSmoothBases.isSmoothTotallyRealBoundary` reduces to local smooth real bases.

* `radialRetraction`, `hasLocalSmoothBases_of_sphere`: a basis that is smooth ALONG THE CIRCLE near
  every circle point (in the sense of `ContDiffOn` on `sphere 0 1 ∩ V`) is turned into one smooth on
  an open set of `ℂ` by the radial retraction `w ↦ ‖w‖⁻¹ • w`.
* `finrank_of_isMaximalTotallyReal`, `exists_local_independent`: an independent `r`-subfamily of a
  continuous spanning family of `r`-dimensional planes stays a basis near a point.
* `exists_open_side`: a side of a polygon domain is relatively open in the circle.
* `exists_polygonPlanes_localBasis`: smooth local bases of the glued polygon planes
  `G(z) (planes M.A i z)` near a side point, from the smooth spanning fields of `exists_traceSpan`.
* `exists_nhds_puncture_depth`: the end depth tends to infinity at the puncture.
* `capFrame_basis`, `finrank_lowerPlane`, `finrank_upperPlane`: bases of the cap planes through the cap
  frames and the cap gauge.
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

/-! ### Generic: the radial retraction and local independence -/

section Generic

variable {r : ℕ}

/-- The radial retraction of `ℂ \ {0}` onto the unit circle. -/
@[expose] def radialRetraction (w : ℂ) : ℂ := (‖w‖⁻¹ : ℝ) • w

theorem radialRetraction_of_mem {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) : radialRetraction w = w := by
  rw [mem_sphere_zero_iff_norm] at hw
  simp [radialRetraction, hw]

theorem norm_radialRetraction {w : ℂ} (hw : w ≠ 0) : ‖radialRetraction w‖ = 1 := by
  rw [radialRetraction, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]

theorem contDiffAt_radialRetraction {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ radialRetraction w :=
  ((contDiffAt_norm ℝ hw).inv (norm_ne_zero_iff.2 hw)).smul contDiffAt_id

/-- **Bases smooth along the circle give local smooth bases.** -/
theorem hasLocalSmoothBases_of_sphere {Λ : Circle → Submodule ℝ (Fin r → ℂ)}
    (h : ∀ z₀ : Circle, ∃ V : Set ℂ, IsOpen V ∧ (z₀ : ℂ) ∈ V ∧ ∃ b : ℂ → Fin r → Fin r → ℂ,
      ContDiffOn ℝ ∞ b (sphere (0 : ℂ) 1 ∩ V) ∧ ∀ z : Circle, (z : ℂ) ∈ V →
        LinearIndependent ℝ (b z) ∧ Submodule.span ℝ (Set.range (b z)) = Λ z) :
    HasLocalSmoothBases Λ := by
  unfold HasLocalSmoothBases
  intro z₀
  obtain ⟨V, hV, hz₀, b, hb, hbasis⟩ := h z₀
  have hcont : ContinuousOn radialRetraction ({0}ᶜ : Set ℂ) := fun w hw ↦
    (contDiffAt_radialRetraction hw).continuousAt.continuousWithinAt
  let U : Set ℂ := ({0}ᶜ : Set ℂ) ∩ radialRetraction ⁻¹' V
  have hU : IsOpen U := hcont.isOpen_inter_preimage isOpen_compl_singleton hV
  have hz₀U : (z₀ : ℂ) ∈ U := by
    refine ⟨Circle.coe_ne_zero z₀, ?_⟩
    rw [mem_preimage, radialRetraction_of_mem z₀.2]
    exact hz₀
  refine ⟨U, hU, hz₀U, b ∘ radialRetraction, ?_, fun z hz ↦ ?_⟩
  · refine hb.comp (fun w hw ↦ (contDiffAt_radialRetraction hw.1).contDiffWithinAt) ?_
    intro w hw
    exact ⟨mem_sphere_zero_iff_norm.2 (norm_radialRetraction hw.1), hw.2⟩
  · have hz' : (z : ℂ) ∈ V := by
      have := hz.2
      rwa [mem_preimage, radialRetraction_of_mem z.2] at this
    have h1 := hbasis z hz'
    simp only [Function.comp_apply, radialRetraction_of_mem z.2]
    exact h1

/-- A maximal totally real subspace for an injective `J` has half the dimension. -/
theorem finrank_of_isMaximalTotallyReal {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {J : V →ₗ[ℝ] V} (hJ : Injective J) {L : Submodule ℝ V}
    (hL : IsMaximalTotallyReal J L) : 2 * Module.finrank ℝ L = Module.finrank ℝ V := by
  have h1 := Submodule.finrank_add_eq_of_isCompl ((isMaximalTotallyReal_iff J L).1 hL)
  have h2 : Module.finrank ℝ (L.map J) = Module.finrank ℝ L :=
    (Submodule.equivMapOfInjective J hJ L).finrank_eq.symm
  omega

theorem finrank_complexPi : Module.finrank ℝ (Fin r → ℂ) = 2 * r := by
  rw [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  simp [mul_comm]

theorem imagUnit_injective : Injective (imagUnit r) := by
  intro x y h
  have h' : Complex.I • x = Complex.I • y := h
  exact smul_right_injective _ Complex.I_ne_zero h'

/-- A maximal totally real plane of `ℂʳ` has real dimension `r`. -/
theorem finrank_of_isMaximalTotallyReal_complex {L : Submodule ℝ (Fin r → ℂ)}
    (hL : IsMaximalTotallyReal (imagUnit r) L) : Module.finrank ℝ L = r := by
  have h := finrank_of_isMaximalTotallyReal imagUnit_injective hL
  rw [finrank_complexPi] at h
  omega

/-- **Local independence.** An independent `r`-subfamily of a continuous family spanning planes of
dimension `r` stays a basis of the planes near the point. -/
theorem exists_local_independent {m : ℕ} {S A : Set ℂ} (hAS : A ⊆ S)
    {u : Fin m → ℂ → (Fin r → ℂ)} (hu : ∀ j, ContinuousOn (u j) S)
    {P : ℂ → Submodule ℝ (Fin r → ℂ)}
    (hspan : ∀ z ∈ A, Submodule.span ℝ (Set.range fun j ↦ u j z) = P z)
    (hdim : ∀ z ∈ A, Module.finrank ℝ (P z) = r) {z₀ : ℂ} (hz₀ : z₀ ∈ A) :
    ∃ σ : Fin r → Fin m, ∃ V : Set ℂ, IsOpen V ∧ z₀ ∈ V ∧ ∀ z ∈ V ∩ A,
      LinearIndependent ℝ (fun j ↦ u (σ j) z) ∧
        Submodule.span ℝ (Set.range fun j ↦ u (σ j) z) = P z := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ (fun j ↦ u j z₀)
  have : Fintype κ := Fintype.ofInjective a ha
  have hcard : Fintype.card κ = r := by
    have h1 := finrank_span_eq_card hli
    rw [hsp, hspan z₀ hz₀, hdim z₀ hz₀] at h1
    exact h1.symm
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  let σ : Fin r → Fin m := a ∘ e
  have hli₀ : LinearIndependent ℝ (fun j ↦ u (σ j) z₀) := hli.comp e e.injective
  have hF : ContinuousWithinAt (fun z ↦ fun j ↦ u (σ j) z) S z₀ :=
    continuousWithinAt_pi.2 fun j ↦ hu (σ j) z₀ (hAS hz₀)
  have hev : ∀ᶠ z in 𝓝[S] z₀, LinearIndependent ℝ (fun j ↦ u (σ j) z) :=
    hF.eventually hli₀.eventually
  obtain ⟨V, hV, hz₀V, hVS⟩ := mem_nhdsWithin.1 hev
  refine ⟨σ, V, hV, hz₀V, fun z hz ↦ ?_⟩
  have hl : LinearIndependent ℝ (fun j ↦ u (σ j) z) := hVS ⟨hz.1, hAS hz.2⟩
  refine ⟨hl, ?_⟩
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le, ← hspan z hz.2]
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨σ j, rfl⟩
  · rw [finrank_span_eq_card hl, Fintype.card_fin, hdim z hz.2]

end Generic

/-! ### Sides are relatively open in the circle -/

/-- **A side is relatively open in the circle.** -/
theorem exists_open_side {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ d.side i) :
    ∃ V : Set ℂ, IsOpen V ∧ z₀ ∈ V ∧ V ∩ sphere (0 : ℂ) 1 ⊆ d.side i := by
  set a := (if i.val = 0 then d.angle (Fin.last n) - 2 * Real.pi
      else d.angle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩) with ha
  have hside : d.side i = (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) '' Ioo a (d.angle i) :=
    rfl
  let W : Set Circle := Circle.exp '' Ioo a (d.angle i)
  have hW : IsOpen W := isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo
  obtain ⟨V, hV, hVW⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hW
  have hWside : ((↑) : Circle → ℂ) '' W = d.side i := by
    rw [hside, ← Set.image_comp]
    rfl
  refine ⟨V, hV, ?_, ?_⟩
  · rw [← hWside] at hz₀
    obtain ⟨w, hw, rfl⟩ := hz₀
    exact (Set.ext_iff.1 hVW w).2 hw
  · rintro z ⟨hzV, hzS⟩
    rw [← hWside]
    refine ⟨⟨z, by exact hzS⟩, ?_, rfl⟩
    exact (Set.ext_iff.1 hVW _).1 hzV

/-! ### The end depth tends to infinity at the puncture -/

theorem isClosed_endHalfStrip' (out : Bool) : IsClosed (endHalfStrip out) := by
  cases out with
  | false => exact isClosed_Ici.prod isClosed_Icc
  | true => exact isClosed_Iic.prod isClosed_Icc

/-- **The end depth tends to infinity at the puncture**: every depth `D` is exceeded on a
neighbourhood of the puncture in the punctured closed disc. -/
theorem exists_nhds_puncture_depth {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
    (k : Fin (n + 1)) (D : ℝ) :
    ∃ V : Set ℂ, IsOpen V ∧ d.puncture k ∈ V ∧ ∀ z ∈ V ∩ d.surface, D < R.endDepth k z := by
  let e := R.chart k
  let K := (Icc (-|D|) |D| ×ˢ Icc (0 : ℝ) 1) ∩ endHalfStrip (decide (k = 0))
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_endHalfStrip' _)
  have himage : IsCompact (e.toFun '' K) :=
    hK.image_of_continuousOn (e.smooth.continuousOn.mono inter_subset_right)
  have hnot : d.puncture k ∉ e.toFun '' K := by
    rintro ⟨p, hp, heq⟩
    exact (e.mapsTo_surface hp.2).2 ⟨k, heq.symm⟩
  obtain ⟨U, hU, hcover⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 e.neighborhood
  obtain ⟨V, hVU, hVo, hkV⟩ := _root_.mem_nhds_iff.1
    (inter_mem hU (himage.isClosed.isOpen_compl.mem_nhds hnot))
  refine ⟨V, hVo, hkV, fun z hz ↦ ?_⟩
  obtain ⟨p, hp, rfl⟩ := hcover ⟨(hVU hz.1).1, hz.2⟩
  have hdep : R.endDepth k (e.toFun p) = if k = 0 then -p.1 else p.1 :=
    R.endDepth_chart k hp.2
  rw [hdep]
  by_contra hle
  apply (hVU hz.1).2
  refine ⟨p, ⟨⟨?_, hp.2⟩, hp⟩, rfl⟩
  have hle' : (if k = 0 then -p.1 else p.1) ≤ D := not_lt.1 hle
  by_cases hk : k = 0
  · have h1 : p.1 ≤ 0 := by simpa [endHalfStrip, hk] using hp.1
    simp only [hk, ↓reduceIte] at hle'
    exact abs_le.1 (by rw [abs_of_nonpos h1]; exact hle'.trans (le_abs_self D))
  · have h1 : 0 ≤ p.1 := by simpa [endHalfStrip, hk] using hp.1
    simp only [hk, ↓reduceIte] at hle'
    exact abs_le.1 (by rw [abs_of_nonneg h1]; exact hle'.trans (le_abs_self D))

/-! ### The selected polygon -/

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "rk" => Fintype.card Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

/-- **Smooth local bases of the glued polygon planes** near a side point: a smooth family `b` on the
surface which, on a neighbourhood `V` of the point, is a real basis of `G(z) (planes M.A i z)` at every
point of the side. -/
theorem exists_polygonPlanes_localBasis {i : Fin (n + 1)} {z₀ : ℂ} (hz₀ : z₀ ∈ d₀.val.side i) :
    ∃ V : Set ℂ, IsOpen V ∧ z₀ ∈ V ∧ ∃ b : ℂ → Fin rk → Fin rk → ℂ,
      ContDiffOn ℝ ∞ b d₀.val.surface ∧ ∀ z ∈ V ∩ d₀.val.side i,
        LinearIndependent ℝ (b z) ∧ Submodule.span ℝ (Set.range (b z)) =
          (polygonPlanes M i z).map (excisionGauge M z : Fibre →ₗ[ℝ] (Fin rk → ℂ)) := by
  obtain ⟨m, v, hv, hspan⟩ := GraphPolygonReferenceField.exists_traceSpan G φ
    (FloerGeometry.sideLabels X) M.A u.onSide i
  let w : Fin m → ℂ → (Fin rk → ℂ) := fun j z ↦ excisionGauge M z (v j z)
  have hw : ∀ j, ContDiffOn ℝ ∞ (w j) d₀.val.surface := fun j ↦
    (contDiffOn_excisionGauge M).clm_apply (hv j)
  have hwspan : ∀ z ∈ d₀.val.side i, Submodule.span ℝ (Set.range fun j ↦ w j z) =
      (polygonPlanes M i z).map (excisionGauge M z : Fibre →ₗ[ℝ] (Fin rk → ℂ)) := by
    intro z hz
    have h1 : (Set.range fun j ↦ w j z) =
        (excisionGauge M z : Fibre →ₗ[ℝ] (Fin rk → ℂ)) '' Set.range fun j ↦ v j z := by
      rw [← Set.range_comp]
      rfl
    rw [h1, ← Submodule.map_span, hspan z hz]
    rfl
  have hdim : ∀ z ∈ d₀.val.side i, Module.finrank ℝ
      ((polygonPlanes M i z).map (excisionGauge M z : Fibre →ₗ[ℝ] (Fin rk → ℂ))) = rk :=
    fun z hz ↦ finrank_of_isMaximalTotallyReal_complex (gluedPolygonPlane_isMaximalTotallyReal M hz)
  obtain ⟨σ, V, hV, hz₀V, hbasis⟩ := exists_local_independent (side_subset_surface' d₀.val i)
    (fun j ↦ (hw j).continuousOn) hwspan hdim hz₀
  refine ⟨V, hV, hz₀V, fun z j ↦ w (σ j) z, contDiffOn_pi.2 fun j ↦ hw (σ j), hbasis⟩

/-! ### Bases of the cap planes -/

theorem finrank_endPlanes (k : Fin (n + 1)) (b : Bool) (s : ℝ) :
    Module.finrank ℝ ((selectedEndModel M k).c.planes b s) = rk := by
  have h := finrank_of_isMaximalTotallyReal (endJ_injective M k)
    (endJ_planes_isMaximalTotallyReal M k b s)
  rw [finrank_fibre] at h
  omega

theorem finrank_lowerPlane (k : Fin (n + 1)) :
    Module.finrank ℝ (selectedEndModel M k).c.lowerPlane = rk :=
  finrank_endPlanes M k false 0

theorem finrank_upperPlane (k : Fin (n + 1)) :
    Module.finrank ℝ (selectedEndModel M k).c.upperPlane = rk :=
  finrank_endPlanes M k true 0

/-- **Bases of the cap planes through a frame and the cap gauge**: for a basis `e` of the start
plane `Λs` and an invertible frame `fr`, the vectors `Ĝ_k (fr (e j))` are a real basis of
`(Λs.map fr).map Ĝ_k`. -/
theorem capFrame_basis (k : Fin (n + 1)) {Λs : Submodule ℝ Fibre} (e : Module.Basis (Fin rk) ℝ Λs)
    {fr fri : Fibre →L[ℝ] Fibre} (hinv : ∀ v, fri (fr v) = v) :
    LinearIndependent ℝ (fun j ↦ excisionCapGauge M k (fr (e j : Fibre))) ∧
      Submodule.span ℝ (Set.range fun j ↦ excisionCapGauge M k (fr (e j : Fibre))) =
        (Λs.map (fr : Fibre →ₗ[ℝ] Fibre)).map (excisionCapGauge M k : Fibre →ₗ[ℝ] (Fin rk → ℂ)) := by
  have hfr : Injective fr := fun v w h ↦ by rw [← hinv v, ← hinv w, h]
  have hG : Injective (excisionCapGauge M k ∘L fr) :=
    (excisionCapGauge_injective M k).comp hfr
  obtain ⟨h1, h2⟩ := linearIndependent_frame_basis e hG
  simp only [ContinuousLinearMap.comp_apply] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2, ← Submodule.map_comp]
  rfl

end JainFirst.Unconditional.Polygon.Caps.Excision
