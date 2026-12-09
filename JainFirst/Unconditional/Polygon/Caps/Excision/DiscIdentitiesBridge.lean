module

public import JainFirst.Unconditional.Polygon.Caps.Excision.DiscIdentitiesNeck

/-!
# The disc halves of `one₁`, `one₂` in the chart form of the strip halves (node `linear-excision`)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, (11.9) (printed pp. 154–156): the
partitions of unity `b₃₁ a₁₃ + b₄₁ a₁₄ = id` and `b₃₂ a₂₃ + b₄₂ a₂₄ = id` are `cos² + sin² = 1` lifted to
the jets. The disc halves (`DiscIdentities.lean`) are stated in the disc form `jetLift` (derivatives
in the frame of the Sobolev datum), the strip halves (`StripHalves.lean`, agent `excision-strips`) in
the chart form `stripFibreJetField (windowFrame …)` of the end coordinates. This module proves the
bridge pointwise, so that the two halves are directly addable:

* `discOne₁_bridge`: `jetLift Sₕ d₀ (β²) w (f w) + ∑_k (endImage e_k).indicator (SFJ (sin² window)) w = f w`;
* `discOne₁Y_bridge`: `β² f w + ∑_k indicator (sin²(dep_k) f) w = f w`;
* `discOne₂In_bridge`, `discOne₂Out_bridge` (with the jet reflection of the output cap),
  `discOne₂InY_bridge`, `discOne₂OutY_bridge`;

each with the exact right-hand form of `stripB₄₁_stripA₁₄_ae`, `stripB₄₁Y_stripA₁₄Y_ae`,
`capWriteIn_capReadIn_ae`, `capWriteOut_capReadOut_ae`, `capWriteInY_capReadInY_ae`,
`capWriteOutY_capReadOutY_ae`.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Centre JainFirst.DiscSobolev
open AffineEndRadiiCaps
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

local notation "Point" => (ℝ × ℝ)

/-! ### Generic: chart-form identities -/

section Generic

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem stripFibreJetField_add' {A B : Point → V →L[ℝ] V} {q : Point}
    (hA : DifferentiableAt ℝ A q) (hB : DifferentiableAt ℝ B q) :
    stripFibreJetField (fun p ↦ A p + B p) q = stripFibreJetField A q + stripFibreJetField B q := by
  have h : fderiv ℝ (fun p ↦ A p + B p) q = fderiv ℝ A q + fderiv ℝ B q := fderiv_add hA hB
  refine ContinuousLinearMap.ext fun a ↦ ?_
  rw [add_apply, stripFibreJetField_apply, stripFibreJetField_apply, stripFibreJetField_apply, h]
  simp only [add_apply, Prod.mk_add_mk]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> abel

theorem stripFibreJetField_const_id (q : Point) :
    stripFibreJetField (fun _ ↦ ContinuousLinearMap.id ℝ V) q = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun a ↦ ?_
  rw [stripFibreJetField_apply, fderiv_const_apply]
  simp

theorem differentiableAt_windowFrame_id (out : Bool) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (q : Point) :
    DifferentiableAt ℝ (windowFrame out χ (fun _ ↦ ContinuousLinearMap.id ℝ V)) q :=
  ((hχ.comp (contDiff_signedStripTailLength out)).differentiable (by simp) q).smul_const _

/-- **`cos² + sin² = 1` in the chart form.** -/
theorem stripFibreJetField_cos_add_sin (out : Bool) (ρ : ℝ) (q : Point) :
    stripFibreJetField (windowFrame out (fun s ↦ excisionCos ρ s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ V)) q +
      stripFibreJetField (windowFrame out (fun s ↦ excisionSin ρ s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ V)) q = ContinuousLinearMap.id ℝ _ := by
  rw [← stripFibreJetField_add' (differentiableAt_windowFrame_id out
      ((contDiff_excisionCos (ρ := ρ)).pow 2) q)
    (differentiableAt_windowFrame_id out ((contDiff_excisionSin (ρ := ρ)).pow 2) q)]
  have h : (fun p ↦ windowFrame out (fun s ↦ excisionCos ρ s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ V) p +
      windowFrame out (fun s ↦ excisionSin ρ s ^ 2) (fun _ ↦ ContinuousLinearMap.id ℝ V) p) =
      fun _ ↦ ContinuousLinearMap.id ℝ V := by
    funext p
    change excisionCos ρ (signedStripTailLength out p) ^ 2 • ContinuousLinearMap.id ℝ V +
      excisionSin ρ (signedStripTailLength out p) ^ 2 • ContinuousLinearMap.id ℝ V = _
    rw [← add_smul, excisionCos_sq_add_sin_sq, one_smul]
  rw [h, stripFibreJetField_const_id]

variable {n : ℕ} {S : SobolevData} {d : Domain n}

/-- **Bridge to the chart form for a reflected chart**: if the frame of `S` is minus the coordinate
frame of `Γ`, the scalar lift is the chart lift conjugated by the jet reflection. -/
theorem jetLift_eq_stripFibreJetField_neg {χ : ℂ → ℝ} {g : Point → ℝ} {Γ : ℂ → Point} {z : ℂ}
    (hz : d.surface ∈ 𝓝 z) (hΓ : DifferentiableAt ℝ Γ z) (hg : DifferentiableAt ℝ g (Γ z))
    (h1 : fderiv ℝ Γ z (S.first z) = -(1, 0)) (h2 : fderiv ℝ Γ z (S.second z) = -(0, 1))
    (hχ : χ =ᶠ[𝓝 z] fun w ↦ g (Γ w)) (a : V × V × V) :
    jetLift S d χ z a = jetSign (stripFibreJetField (fun q ↦ g q • ContinuousLinearMap.id ℝ V)
      (Γ z) (jetSign a)) := by
  have h0 : χ z = g (Γ z) := hχ.eq_of_nhds
  have hD : fderivWithin ℝ χ d.surface z = (fderiv ℝ g (Γ z)).comp (fderiv ℝ Γ z) := by
    rw [fderivWithin_of_mem_nhds hz, hχ.fderiv_eq]
    exact fderiv_comp z hg hΓ
  have hgD : fderiv ℝ (fun q ↦ g q • ContinuousLinearMap.id ℝ V) (Γ z) =
      (fderiv ℝ g (Γ z)).smulRight (ContinuousLinearMap.id ℝ V) :=
    fderiv_smul_const hg (ContinuousLinearMap.id ℝ V)
  rw [jetLift_apply, stripFibreJetField_apply, jetSign_apply, jetSign_apply, hD, hgD, h0]
  simp only [ContinuousLinearMap.comp_apply, h1, h2, map_neg, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.id_apply, neg_smul, neg_add_rev, neg_neg]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> abel


theorem tsupport_excisionCos_sq_subset (ρ : ℝ) :
    tsupport (fun s ↦ excisionCos ρ s ^ 2) ⊆ Iic (ρ + 1) := by
  refine closure_minimal (fun s hs ↦ ?_) isClosed_Iic
  by_contra h
  exact hs (show excisionCos ρ s ^ 2 = 0 by rw [excisionCos_of_ge (le_of_lt (not_le.1 h))]; ring)

end Generic

/-! ### The selected bridges -/

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "ΛH" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "J₀" => potentialProductStructure Dt
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Jet" => (Fibre × Fibre × Fibre)
local notation "δ⋆" => selectedWeight G φ
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {a : ΛH} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Rh" => harmonicAffineEndRadii d₀.val hn
local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)
local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

section Polygon

variable {L : ℝ} (c : ExcisionCut M L)

include M in
/-- On every open end point the inverse chart reads the polygon frame as the strip frame. -/
theorem fderiv_chartCoordinate_endInterior {k : Fin (n + 1)} {q : Point} (hqI : q ∈ endInterior k) :
    fderiv ℝ ((Rh).chartCoordinate k) (((Kd).endChart k).toFun q)
        ((Sₕ).first (((Kd).endChart k).toFun q)) = (1, 0) ∧
      fderiv ℝ ((Rh).chartCoordinate k) (((Kd).endChart k).toFun q)
        ((Sₕ).second (((Kd).endChart k).toFun q)) = (0, 1) := by
  have hcyl := (selectedHarmonicSobolev (X := X) (d₀ := d₀) (hn := hn) (G := G) (φ := φ)).2 k q hqI
  obtain ⟨h1, h2, -, -⟩ := hcyl
  set e := ((Kd).endChart k).toFun with he
  have hH : endHalfStrip (decide (k = 0)) ∈ 𝓝 q := mem_interior_iff_mem_nhds.1 hqI
  have hed : DifferentiableAt ℝ e q :=
    ((((Kd).endChart k).smooth q (interior_subset hqI)).contDiffAt hH).differentiableAt (by simp)
  have heS : e q ∈ d₀.val.surface := ((Kd).endChart k).mapsTo_surface (interior_subset hqI)
  have hΓd : DifferentiableAt ℝ ((Rh).chartCoordinate k) (e q) :=
    ((Rh).chartCoordinate_contDiffAt k heS).differentiableAt (by simp)
  have hev : (fun p ↦ (Rh).chartCoordinate k (e p)) =ᶠ[𝓝 q] id := by
    filter_upwards [hH] with p hp
    rw [he, (selectedEndModel M k).end_eq hp]
    exact (Rh).chartCoordinate_chart k hp.2
  have hid : (fderiv ℝ ((Rh).chartCoordinate k) (e q)).comp (fderiv ℝ e q) =
      ContinuousLinearMap.id ℝ Point := by
    rw [← fderiv_comp q hΓd hed]
    exact (hev.fderiv_eq).trans fderiv_id
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact congrArg (fun T : Point →L[ℝ] Point ↦ T (1, 0)) hid
  · rw [h2]
    exact congrArg (fun T : Point →L[ℝ] Point ↦ T (0, 1)) hid

include M in
/-- A point of the image of end `k` has positive depth in end `k`. -/
theorem endImage_spec {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ endImage ((Kd).endChart k)) :
    ∃ q ∈ endInterior k, ((Kd).endChart k).toFun q = w ∧ (Rh).chartCoordinate k w = q ∧
      0 < (Rh).endDepth k w := by
  rw [endImage_eq_image] at hw
  obtain ⟨q, hq, rfl⟩ := hw
  have hΓ : (Rh).chartCoordinate k (((Kd).endChart k).toFun q) = q := by
    rw [(selectedEndModel M k).end_eq (interior_subset hq)]
    exact (Rh).chartCoordinate_chart k (interior_subset hq).2
  refine ⟨q, hq, rfl, hΓ, ?_⟩
  rw [endDepth_eq_signed, hΓ]
  have h := (mem_endInterior_iff.1 hq).1
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte] at h
    simp [signedStripTailLength, hk, h]
  · simp only [hk, ↓reduceIte] at h
    simp [signedStripTailLength, hk, h]

include M in
/-- An open-disc point outside every end image has depth `≤ 0` in every end. -/
theorem endDepth_nonpos_of_not_endImage {w : ℂ} (hw : w ∈ Floer.openDisc)
    (hE : ∀ k, w ∉ endImage ((Kd).endChart k)) (k : Fin (n + 1)) : (Rh).endDepth k w ≤ 0 := by
  by_contra h
  push Not at h
  exact hE k (capNeckRegion_subset_endImage M k (b₁ := (Rh).endDepth k w + 1) le_rfl
    ⟨hw, by rw [← endDepth_eq_signed]; exact h, by rw [← endDepth_eq_signed]; linarith⟩)

/-- **Bridge for `one₁`, sources**: the disc half `jetLift (β²)` plus the strip half
`∑_k 1_{end k} SFJ (sin² window)` (the exact form of `stripB₄₁_stripA₁₄_ae`) is the identity. -/
theorem discOne₁_bridge {w : ℂ} (hw : w ∈ Floer.openDisc) (f : ℂ → Jet) :
    jetLift (Sₕ) d₀.val (fun y ↦ excisionPolyCutoff M c y ^ 2) w (f w) +
      ∑ k : Fin (n + 1), (endImage ((Kd).endChart k)).indicator (fun w ↦ stripFibreJetField
        (windowFrame (decide (k = 0)) (fun s ↦ excisionSin (c.ρ k) s ^ 2)
          (fun _ ↦ ContinuousLinearMap.id ℝ Fibre)) ((Rh).chartCoordinate k w) (f w)) w = f w := by
  have hwS := openDisc_subset_surface' (d := d₀.val) hw
  have hns : d₀.val.surface ∈ 𝓝 w := surface_mem_nhds_of_mem_openDisc _ hw
  by_cases hE : ∃ k, w ∈ endImage ((Kd).endChart k)
  · obtain ⟨k, hk⟩ := hE
    obtain ⟨q, hqI, hqw, hΓ, hpos⟩ := endImage_spec M hk
    have hother : ∀ j, j ≠ k → w ∉ endImage ((Kd).endChart j) := fun j hjk hj ↦ by
      obtain ⟨-, -, -, -, hj'⟩ := endImage_spec M hj
      have := endDepth_nonpos_of_pos (Rh) hjk hwS hpos
      linarith
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ indicator_of_notMem (hother j hjk) _)
      (fun h ↦ absurd (Finset.mem_univ k) h), indicator_of_mem hk]
    have hgerm : (fun y ↦ excisionPolyCutoff M c y ^ 2) =ᶠ[𝓝 w] fun y ↦
        (fun p : Point ↦ excisionCos (c.ρ k) (signedStripTailLength (decide (k = 0)) p) ^ 2)
          ((Rh).chartCoordinate k y) := by
      filter_upwards [isOpen_ball.mem_nhds hw, ((Rh).endDepth_contDiffAt k hwS).continuousAt.eventually
        (Ioi_mem_nhds hpos)] with y hy hyd
      rw [show excisionPolyCutoff M c y = excisionCos (c.ρ k) ((Rh).endDepth k y) from
        bodyCutoffOf_eq_cos (excisionCut_nonneg M c) (openDisc_subset_surface' hy) hyd,
        endDepth_eq_signed]
    have hfr := fderiv_chartCoordinate_endInterior M hqI
    rw [hqw] at hfr
    have hg : DifferentiableAt ℝ (fun p : Point ↦ excisionCos (c.ρ k)
        (signedStripTailLength (decide (k = 0)) p) ^ 2) ((Rh).chartCoordinate k w) :=
      ((((contDiff_excisionCos (ρ := c.ρ k)).pow 2).comp
        (contDiff_signedStripTailLength _)).differentiable (by simp) _)
    rw [jetLift_eq_stripFibreJetField hns
      (((Rh).chartCoordinate_contDiffAt k hwS).differentiableAt (by simp)) hg hfr.1 hfr.2 hgerm]
    exact (add_apply _ _ _).symm.trans (congrArg (fun T : Jet →L[ℝ] Jet ↦ T (f w))
      (stripFibreJetField_cos_add_sin (decide (k = 0)) (c.ρ k) ((Rh).chartCoordinate k w)))
  · push Not at hE
    have hone : (fun y ↦ excisionPolyCutoff M c y ^ 2) =ᶠ[𝓝 w] fun _ ↦ 1 := by
      filter_upwards [isOpen_ball.mem_nhds hw, Filter.eventually_all.2 fun k ↦
        ((Rh).endDepth_contDiffAt k hwS).continuousAt.eventually (Iio_mem_nhds
          (lt_of_le_of_lt (endDepth_nonpos_of_not_endImage M hw hE k) (excisionCut_pos M c k)))]
        with y hy hyd
      rw [show excisionPolyCutoff M c y = 1 from
        bodyCutoffOf_eq_one (openDisc_subset_surface' hy) fun k ↦ (hyd k).le, one_pow]
    rw [jetLift_eq_id hone, Finset.sum_eq_zero fun k _ ↦ indicator_of_notMem (hE k) _, add_zero]
    rfl

/-- **Bridge for `one₁`, targets**: `β² f + ∑_k 1_{end k} sin²(dep_k) f = f` (the exact form of
`stripB₄₁Y_stripA₁₄Y_ae`). -/
theorem discOne₁Y_bridge {w : ℂ} (hw : w ∈ Floer.openDisc) (f : ℂ → Fibre) :
    excisionPolyCutoff M c w ^ 2 • f w +
      ∑ k : Fin (n + 1), (endImage ((Kd).endChart k)).indicator (fun w ↦
        excisionSin (c.ρ k) (signedStripTailLength (decide (k = 0)) ((Rh).chartCoordinate k w)) ^ 2 •
          f w) w = f w := by
  have hwS := openDisc_subset_surface' (d := d₀.val) hw
  by_cases hE : ∃ k, w ∈ endImage ((Kd).endChart k)
  · obtain ⟨k, hk⟩ := hE
    obtain ⟨q, hqI, hqw, hΓ, hpos⟩ := endImage_spec M hk
    have hother : ∀ j, j ≠ k → w ∉ endImage ((Kd).endChart j) := fun j hjk hj ↦ by
      obtain ⟨-, -, -, -, hj'⟩ := endImage_spec M hj
      have := endDepth_nonpos_of_pos (Rh) hjk hwS hpos
      linarith
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ indicator_of_notMem (hother j hjk) _)
      (fun h ↦ absurd (Finset.mem_univ k) h), indicator_of_mem hk,
      show excisionPolyCutoff M c w = excisionCos (c.ρ k) ((Rh).endDepth k w) from
        bodyCutoffOf_eq_cos (excisionCut_nonneg M c) hwS hpos, ← endDepth_eq_signed, ← add_smul,
      excisionCos_sq_add_sin_sq, one_smul]
  · push Not at hE
    rw [show excisionPolyCutoff M c w = 1 from
      bodyCutoffOf_eq_one hwS fun k ↦ (endDepth_nonpos_of_not_endImage M hw hE k).trans
        (excisionCut_nonneg M c k), Finset.sum_eq_zero fun k _ ↦ indicator_of_notMem (hE k) _,
      add_zero, one_pow, one_smul]

end Polygon

section Caps

variable {L : ℝ} (c : ExcisionCut M L)

omit M in
/-- The extended end chart inverts the inverse chart on the open disc: the inverse chart reads the
chart derivative as the coordinate derivative. -/
theorem fderiv_chartCoordinate_strip (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ Floer.openDisc)
    (v : Point) :
    fderiv ℝ ((Rh).chartCoordinate k) w (fderiv ℝ ((Rh).strip k) ((Rh).chartCoordinate k w) v) = v := by
  have hwS := openDisc_subset_surface' (d := d₀.val) hw
  set p := (Rh).chartCoordinate k w with hpdef
  have hpC : p ∈ closedStrip := (Rh).chartCoordinate_mem_closedStrip k hwS
  have hsd : DifferentiableAt ℝ ((Rh).strip k) p :=
    ((Rh).strip_contDiffAt k hpC).differentiableAt (by simp)
  have hΓd : DifferentiableAt ℝ ((Rh).chartCoordinate k) w :=
    ((Rh).chartCoordinate_contDiffAt k hwS).differentiableAt (by simp)
  have hid : (fderiv ℝ ((Rh).strip k) p).comp (fderiv ℝ ((Rh).chartCoordinate k) w) =
      ContinuousLinearMap.id ℝ ℂ := by
    rw [← fderiv_comp w hsd hΓd]
    have hev : (fun y ↦ (Rh).strip k ((Rh).chartCoordinate k y)) =ᶠ[𝓝 w] id := by
      filter_upwards [isOpen_ball.mem_nhds hw] with y hy
      exact strip_chartCoordinate_of_openDisc (Rh) k hy
    exact (hev.fderiv_eq).trans fderiv_id
  have hinj : Function.Injective (fderiv ℝ ((Rh).strip k) p) := by
    intro x y hxy
    rw [strip_fderiv_apply (Rh) k hpC, strip_fderiv_apply (Rh) k hpC] at hxy
    have hc : (Rh).cylindricalEndVector k ((Rh).strip k p) ≠ 0 := by
      rw [strip_chartCoordinate_of_openDisc (Rh) k hw]
      exact (Rh).cylindricalEndVector_ne_zero k hwS
    exact Complex.equivRealProdCLM.symm.injective (mul_right_cancel₀ hc hxy)
  apply hinj
  exact congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T (fderiv ℝ ((Rh).strip k) p v)) hid

/-- On the input cap of end `j + 1`, at an open-disc point of depth `≤ L + 1`, the inverse chart reads
the cap frame as the strip frame. -/
theorem inputCap_frame (j : Fin n) {w : ℂ} (hw : w ∈ Floer.openDisc)
    (hp : ((Rh).chartCoordinate j.succ w).1 ≤ L + 1) :
    fderiv ℝ ((Rh).chartCoordinate j.succ) w ((inputCapSobolevData (Rh) j.succ L (δ⋆)).first w) =
        (1, 0) ∧
      fderiv ℝ ((Rh).chartCoordinate j.succ) w ((inputCapSobolevData (Rh) j.succ L (δ⋆)).second w) =
        (0, 1) := by
  have hwS := openDisc_subset_surface' (d := d₀.val) hw
  set p := (Rh).chartCoordinate j.succ w with hpdef
  have hpC : p ∈ closedStrip := (Rh).chartCoordinate_mem_closedStrip j.succ hwS
  have hsw : (Rh).strip j.succ p = w := strip_chartCoordinate_of_openDisc (Rh) j.succ hw
  have hfirst : (inputCapSobolevData (Rh) j.succ L (δ⋆)).first w =
      fderiv ℝ ((Rh).strip j.succ) p (1, 0) := by
    have h := (inputCapSobolevData_on_strip (Rh) j.succ (L := L) (δ := δ⋆) hpC).1 hp
    rw [hsw] at h
    rw [h, strip_fderiv_apply (Rh) j.succ hpC, hsw, Complex.equivRealProdCLM_symm_apply]
    simp
  have hsecond : (inputCapSobolevData (Rh) j.succ L (δ⋆)).second w =
      fderiv ℝ ((Rh).strip j.succ) p (0, 1) := by
    rw [inputCapSobolevData_second, hfirst, strip_fderiv_apply (Rh) j.succ hpC,
      strip_fderiv_apply (Rh) j.succ hpC, Complex.equivRealProdCLM_symm_apply,
      Complex.equivRealProdCLM_symm_apply]
    simp
  exact ⟨by rw [hfirst]; exact fderiv_chartCoordinate_strip j.succ hw _,
    by rw [hsecond]; exact fderiv_chartCoordinate_strip j.succ hw _⟩

/-- On the output cap, at an open-disc point of depth `≤ L + 1`, the inverse chart reads the cap frame
as MINUS the strip frame (the cap end is the polygon end read backwards). -/
theorem outputCap_frame {w : ℂ} (hw : w ∈ Floer.openDisc)
    (hp : -((Rh).chartCoordinate 0 w).1 ≤ L + 1) :
    fderiv ℝ ((Rh).chartCoordinate 0) w ((outputCapSobolevData (Rh) L (δ⋆)).first w) = -(1, 0) ∧
      fderiv ℝ ((Rh).chartCoordinate 0) w ((outputCapSobolevData (Rh) L (δ⋆)).second w) =
        -(0, 1) := by
  have hwS := openDisc_subset_surface' (d := d₀.val) hw
  set p := (Rh).chartCoordinate 0 w with hpdef
  have hpC : p ∈ closedStrip := (Rh).chartCoordinate_mem_closedStrip 0 hwS
  have hsw : (Rh).strip 0 p = w := strip_chartCoordinate_of_openDisc (Rh) 0 hw
  have hp' : ((-p.1, 1 - p.2) : Point) ∈ closedStrip := ⟨by linarith [hpC.2], by linarith [hpC.1]⟩
  have hpp : ((-(-p.1, 1 - p.2).1, 1 - (-p.1, 1 - p.2).2) : Point) = p := by
    ext <;> simp
  have hfirst : (outputCapSobolevData (Rh) L (δ⋆)).first w =
      -fderiv ℝ ((Rh).strip 0) p (1, 0) := by
    have h := (outputCapSobolevData_on_strip (Rh) (L := L) (δ := δ⋆) hp').1 hp
    rw [hpp, hsw] at h
    rw [h, strip_fderiv_apply (Rh) 0 hpC, hsw, Complex.equivRealProdCLM_symm_apply]
    simp
  have hsecond : (outputCapSobolevData (Rh) L (δ⋆)).second w =
      -fderiv ℝ ((Rh).strip 0) p (0, 1) := by
    rw [outputCapSobolevData_second, hfirst, strip_fderiv_apply (Rh) 0 hpC,
      strip_fderiv_apply (Rh) 0 hpC, Complex.equivRealProdCLM_symm_apply,
      Complex.equivRealProdCLM_symm_apply]
    simp
  exact ⟨by rw [hfirst, map_neg, fderiv_chartCoordinate_strip 0 hw],
    by rw [hsecond, map_neg, fderiv_chartCoordinate_strip 0 hw]⟩

/-- **Bridge for `one₂`, input cap `j`, sources**: the disc half `jetLift (σ_{j+1}²)` plus the strip
half `SFJ (cos² window)` (the exact form of `capWriteIn_capReadIn_ae`) is the identity. -/
theorem discOne₂In_bridge (j : Fin n) {w : ℂ} (hw : w ∈ Floer.openDisc) (a : Jet) :
    jetLift (inputCapSobolevData (Rh) j.succ L (δ⋆)) (inputCapDomain d₀.val)
        (fun y ↦ excisionCapCutoff M c j.succ y ^ 2) w a +
      stripFibreJetField (windowFrame false (fun s ↦ excisionCos (c.ρ j.succ) s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ Fibre)) ((Rh).chartCoordinate j.succ w) a = a := by
  have hwS := openDisc_subset_surface' (d := d₀.val) hw
  have hns : (inputCapDomain d₀.val).surface ∈ 𝓝 w := surface_mem_nhds_of_mem_openDisc _ hw
  have hdep : ∀ y, (Rh).endDepth j.succ y = signedStripTailLength false ((Rh).chartCoordinate j.succ y) :=
    fun y ↦ by rw [endDepth_eq_signed]; simp [Fin.succ_ne_zero]
  by_cases hL : ((Rh).chartCoordinate j.succ w).1 < L
  · have hgerm : (fun y ↦ excisionCapCutoff M c j.succ y ^ 2) =ᶠ[𝓝 w] fun y ↦
        (fun p : Point ↦ excisionSin (c.ρ j.succ) (signedStripTailLength false p) ^ 2)
          ((Rh).chartCoordinate j.succ y) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with y hy
      rw [show excisionCapCutoff M c j.succ y = excisionSin (c.ρ j.succ) ((Rh).endDepth j.succ y) from
        capCutoffOf_of_mem j.succ (openDisc_subset_surface' hy), hdep]
    have hfr := inputCap_frame (G := G) (φ := φ) (L := L) j hw (by linarith)
    have hg : DifferentiableAt ℝ (fun p : Point ↦ excisionSin (c.ρ j.succ)
        (signedStripTailLength false p) ^ 2) ((Rh).chartCoordinate j.succ w) :=
      ((((contDiff_excisionSin (ρ := c.ρ j.succ)).pow 2).comp
        (contDiff_signedStripTailLength _)).differentiable (by simp) _)
    rw [jetLift_eq_stripFibreJetField hns
      (((Rh).chartCoordinate_contDiffAt j.succ hwS).differentiableAt (by simp)) hg hfr.1 hfr.2 hgerm,
      add_comm]
    exact (add_apply _ _ _).symm.trans (congrArg (fun T : Jet →L[ℝ] Jet ↦ T a)
      (stripFibreJetField_cos_add_sin false (c.ρ j.succ) ((Rh).chartCoordinate j.succ w)))
  · have hd : c.ρ j.succ + 1 < (Rh).endDepth j.succ w := by
      rw [hdep]
      simp only [signedStripTailLength, Bool.false_eq_true, ↓reduceIte]
      linarith [c.cap j.succ, not_lt.1 hL]
    have hone : (fun y ↦ excisionCapCutoff M c j.succ y ^ 2) =ᶠ[𝓝 w] fun _ ↦ 1 := by
      filter_upwards [isOpen_ball.mem_nhds hw, ((Rh).endDepth_contDiffAt j.succ hwS).continuousAt.eventually
        (Ioi_mem_nhds hd)] with y hy hyd
      rw [show excisionCapCutoff M c _ y = 1 from
        capCutoffOf_eq_one (openDisc_subset_surface' hy) hyd.le, one_pow]
    rw [jetLift_eq_id hone, stripFibreJetField_windowFrame_eq_zero false _ (fun h ↦ by
      have := tsupport_excisionCos_sq_subset (c.ρ j.succ) h
      rw [← hdep] at this
      exact absurd (mem_Iic.1 this) (not_le.2 hd)), add_zero]
    rfl

/-- **Bridge for `one₂`, output cap, sources**: the disc half `jetLift (σ₀²)` plus the strip half
`jetSign ∘ SFJ (cos² window) ∘ jetSign` (the exact form of `capWriteOut_capReadOut_ae`) is the identity. -/
theorem discOne₂Out_bridge {w : ℂ} (hw : w ∈ Floer.openDisc) (a : Jet) :
    jetLift (outputCapSobolevData (Rh) L (δ⋆))
        (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn))
        (fun y ↦ excisionCapCutoff M c 0 y ^ 2) w a +
      jetSign (stripFibreJetField (windowFrame true (fun s ↦ excisionCos (c.ρ 0) s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ Fibre)) ((Rh).chartCoordinate 0 w) (jetSign a)) = a := by
  have hwS := openDisc_subset_surface' (d := d₀.val) hw
  have hns : (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn)).surface ∈ 𝓝 w :=
    surface_mem_nhds_of_mem_openDisc _ hw
  have hdep : ∀ y, (Rh).endDepth 0 y = signedStripTailLength true ((Rh).chartCoordinate 0 y) :=
    fun y ↦ by rw [endDepth_eq_signed]; simp
  have hss : ∀ b : Jet, jetSign (jetSign b) = b := fun b ↦ by
    rw [jetSign_apply, jetSign_apply]
    simp
  by_cases hL : -((Rh).chartCoordinate 0 w).1 < L
  · have hgerm : (fun y ↦ excisionCapCutoff M c 0 y ^ 2) =ᶠ[𝓝 w] fun y ↦
        (fun p : Point ↦ excisionSin (c.ρ 0) (signedStripTailLength true p) ^ 2)
          ((Rh).chartCoordinate 0 y) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with y hy
      rw [show excisionCapCutoff M c 0 y = excisionSin (c.ρ 0) ((Rh).endDepth 0 y) from
        capCutoffOf_of_mem 0 (openDisc_subset_surface' hy), hdep]
    have hfr := outputCap_frame (G := G) (φ := φ) (L := L) hw (by linarith)
    have hg : DifferentiableAt ℝ (fun p : Point ↦ excisionSin (c.ρ 0)
        (signedStripTailLength true p) ^ 2) ((Rh).chartCoordinate 0 w) :=
      ((((contDiff_excisionSin (ρ := c.ρ 0)).pow 2).comp
        (contDiff_signedStripTailLength _)).differentiable (by simp) _)
    rw [jetLift_eq_stripFibreJetField_neg hns
      (((Rh).chartCoordinate_contDiffAt 0 hwS).differentiableAt (by simp)) hg hfr.1 hfr.2 hgerm,
      ← map_add, add_comm]
    have h := congrArg (fun T : Jet →L[ℝ] Jet ↦ jetSign (T (jetSign a)))
      (stripFibreJetField_cos_add_sin true (c.ρ 0) ((Rh).chartCoordinate 0 w))
    simp only [add_apply, ContinuousLinearMap.id_apply, hss] at h
    exact h
  · have hd : c.ρ 0 + 1 < (Rh).endDepth 0 w := by
      rw [hdep]
      simp only [signedStripTailLength, ↓reduceIte]
      linarith [c.cap 0, not_lt.1 hL]
    have hone : (fun y ↦ excisionCapCutoff M c 0 y ^ 2) =ᶠ[𝓝 w] fun _ ↦ 1 := by
      filter_upwards [isOpen_ball.mem_nhds hw, ((Rh).endDepth_contDiffAt 0 hwS).continuousAt.eventually
        (Ioi_mem_nhds hd)] with y hy hyd
      rw [show excisionCapCutoff M c _ y = 1 from
        capCutoffOf_eq_one (openDisc_subset_surface' hy) hyd.le, one_pow]
    rw [jetLift_eq_id hone, stripFibreJetField_windowFrame_eq_zero true _ (fun h ↦ by
      have := tsupport_excisionCos_sq_subset (c.ρ 0) h
      rw [← hdep] at this
      exact absurd (mem_Iic.1 this) (not_le.2 hd)), map_zero, add_zero]
    rfl

/-- **Bridge for `one₂`, input cap `j`, targets** (the form of `capWriteInY_capReadInY_ae`). -/
theorem discOne₂InY_bridge (j : Fin n) {w : ℂ} (hw : w ∈ Floer.openDisc) (y : Fibre) :
    excisionCapCutoff M c j.succ w ^ 2 • y +
      excisionCos (c.ρ j.succ) ((Rh).chartCoordinate j.succ w).1 ^ 2 • y = y := by
  have hwS := openDisc_subset_surface' (d := d₀.val) hw
  have hdep : (Rh).endDepth j.succ w = ((Rh).chartCoordinate j.succ w).1 := by
    rw [endDepth_eq_signed]; simp [signedStripTailLength, Fin.succ_ne_zero]
  rw [show excisionCapCutoff M c j.succ w = excisionSin (c.ρ j.succ) ((Rh).endDepth j.succ w) from
    capCutoffOf_of_mem j.succ hwS, hdep, ← add_smul, add_comm, excisionCos_sq_add_sin_sq, one_smul]

/-- **Bridge for `one₂`, output cap, targets** (the form of `capWriteOutY_capReadOutY_ae`). -/
theorem discOne₂OutY_bridge {w : ℂ} (hw : w ∈ Floer.openDisc) (y : Fibre) :
    excisionCapCutoff M c 0 w ^ 2 • y +
      excisionCos (c.ρ 0) (-((Rh).chartCoordinate 0 w).1) ^ 2 • y = y := by
  have hwS := openDisc_subset_surface' (d := d₀.val) hw
  have hdep : (Rh).endDepth 0 w = -((Rh).chartCoordinate 0 w).1 := by
    rw [endDepth_eq_signed]; simp [signedStripTailLength]
  rw [show excisionCapCutoff M c 0 w = excisionSin (c.ρ 0) ((Rh).endDepth 0 w) from
    capCutoffOf_of_mem 0 hwS, hdep, ← add_smul, add_comm, excisionCos_sq_add_sin_sq, one_smul]

end Caps

end JainFirst.Unconditional.Polygon.Caps.Excision
