module

public import JainFirst.Unconditional.Polygon.Caps.Excision.DiscIdentities
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCross

/-!
# The disc halves of `cross₁`, `cross₂` (node `linear-excision`, item 4)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, (11.9) (printed pp. 154–156), applied
to all ends at once as in (12.3): a cap field moved to the glued disc with `sin θ` and read back on
the polygon with `cos θ` is the cap → polygon neck map of node `cap-end-identification` with the
cutoff `cos θ · sin θ` (the gauges compose to the end frame: `G⁻¹ Ĝ_k = Ci_k`, `Ĝ_k⁻¹ G = C_k`
beyond the deep depth, `excisionGauge_deep`); likewise from the polygon to a cap. On targets the
transports compose through the literal end frame `T_k` with the output sign (`excisionTarget_neck`).

All four statements are exact equalities of continuous linear maps with the neck maps taken with
exactly the arguments of the strip halves (`StripCross.lean`, `StripCrossCap.lean`): window
`(selectedDeepDepth M k + 1, L)`, cutoff `excisionCosSin (c.ρ k)`, `cosSin_tsupport M c k`.

* per cap: `discB₃₁_discA₂₃In`, `discB₃₁_discA₂₃Out`, `discB₃₂In_discA₁₃`, `discB₃₂Out_discA₁₃` and
  the target versions;
* **`discCross₁`**: `b₃₁ ∘ a₂₃ = XInv_out ∘ fst + ∑_j XInv_j ∘ proj_j ∘ snd`;
* **`discCross₂`**: `b₃₂ ∘ a₁₃ = X_out.prod (pi X_j)`;
* **`discCross₁Y`**, **`discCross₂Y`** (targets).

The bridge from the disc form to the chart form of the neck maps is `jetMul_eq_stripFibreJetField`.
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

local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ### Generic: a reflected frame -/

section Generic

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {n m : ℕ} {S S' : SobolevData} {d : Domain n} {d' : Domain m}

/-- If the frame of `S'` is minus the frame of `S` at `z` (both surfaces neighbourhoods of `z`), the
lift for `S'` is the lift for `S` conjugated by the jet reflection `jetSign`. -/
theorem jetMul_neg_frame {Θ : ℂ → V →L[ℝ] W} {z : ℂ} (hz : d.surface ∈ 𝓝 z)
    (hz' : d'.surface ∈ 𝓝 z) (h1 : S'.first z = -S.first z) (h2 : S'.second z = -S.second z)
    (b : V × V × V) : jetMul S' d' Θ z b = jetSign (jetMul S d Θ z (jetSign b)) := by
  rw [jetMul_apply, jetMul_apply, jetSign_apply, jetSign_apply, fderivWithin_of_mem_nhds hz,
    fderivWithin_of_mem_nhds hz', h1, h2]
  simp only [map_neg, neg_apply, neg_add_rev, neg_neg]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> abel

end Generic

/-! ### The selected neck -/

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "J₀" => potentialProductStructure Dt
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Jet" => (Fibre × Fibre × Fibre)
local notation "Point" => (ℝ × ℝ)
local notation "rk" => Fintype.card Dt
local notation "δ⋆" => selectedWeight G φ
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Rh" => harmonicAffineEndRadii d₀.val hn
local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)
local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val
local notation "W₄" => DiscW1p (Fin rk → ℂ) ((4 : ℝ≥0) : ℝ≥0∞)

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

section Neck

variable {L : ℝ} (c : ExcisionCut M L)

/-- The neck of end `k` for the excision: `selectedDeepDepth M k + 1 < dep_k < L`. -/
abbrev excisionNeck (k : Fin (n + 1)) : Set ℂ :=
  capNeckRegion (Rh) k (selectedDeepDepth M k + 1) L

theorem excisionNeck_spec {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ excisionNeck M (L := L) k) :
    w ∈ Floer.openDisc ∧ w ∈ d₀.val.surface ∧ (Rh).chartCoordinate k w ∈ openStrip ∧
      selectedDeepDepth M k + 1 < (Rh).endDepth k w ∧ (Rh).endDepth k w < L ∧
      (Rh).strip k ((Rh).chartCoordinate k w) = w := by
  obtain ⟨hwS, hI, -, hstrip⟩ := capNeckRegion_spec (Rh) k (selectedDeepDepth_add_one_nonneg M k) hw
  refine ⟨hw.1, hwS, endInterior_subset_openStrip _ hI, ?_, ?_, hstrip⟩
  · rw [endDepth_eq_signed]; exact hw.2.1
  · rw [endDepth_eq_signed]; exact hw.2.2

/-- **The gauges compose to the end frame** beyond the deep depth: `G⁻¹ Ĝ_k = Ci_k`. -/
theorem excisionGaugeInv_capGauge {k : Fin (n + 1)} {y : ℂ} (hy : y ∈ d₀.val.surface)
    (h : selectedDeepDepth M k + 1 ≤ (Rh).endDepth k y) (v : Fibre) :
    excisionGaugeInv M y (excisionCapGauge M k v) =
      (selectedEndModel M k).Ci ((Rh).chartCoordinate k y) v := by
  have hq := endDeep_of_collar M k ((Rh).chartCoordinate_mem_closedStrip k hy)
    (by rw [← endDepth_eq_signed]; linarith)
  have hG : excisionGauge M y ((selectedEndModel M k).Ci ((Rh).chartCoordinate k y) v) =
      excisionCapGauge M k v := by
    rw [excisionGauge_deep M hy h, ContinuousLinearMap.comp_apply,
      ((selectedEndModel M k).C_inv _ hq v).2]
  rw [← hG, excisionGaugeInv_apply M hy]

/-- **The gauges compose to the end frame** beyond the deep depth: `Ĝ_k⁻¹ G = C_k`. -/
theorem capGaugeInv_excisionGauge {k : Fin (n + 1)} {y : ℂ} (hy : y ∈ d₀.val.surface)
    (h : selectedDeepDepth M k + 1 ≤ (Rh).endDepth k y) (v : Fibre) :
    (excisionCapGauge M k).inverse (excisionGauge M y v) =
      (selectedEndModel M k).C ((Rh).chartCoordinate k y) v := by
  rw [excisionGauge_deep M hy h, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.IsInvertible.inverse_apply_self (excisionCapGauge_isInvertible M k)]

/-- **The target transports compose to the end frame** on the neck: `excisionTarget⁻¹ ∘ excisionCapTarget
= ε_k • Ti_k` (`ε_0 = −1`). -/
theorem excisionTargetInv_capTarget {k : Fin (n + 1)} {y : ℂ} (hy : y ∈ d₀.val.surface)
    (h1 : selectedDeepDepth M k + 1 ≤ (Rh).endDepth k y) (h2 : (Rh).endDepth k y ≤ L)
    (v : Fibre) :
    excisionTargetInv M y (excisionCapTarget M L k y v) =
      (if k = 0 then (-1 : ℝ) else 1) • (selectedEndModel M k).Ti ((Rh).chartCoordinate k y) v := by
  have hq := endDeep_of_collar M k ((Rh).chartCoordinate_mem_closedStrip k hy)
    (by rw [← endDepth_eq_signed]; linarith)
  have hT : excisionTarget M y ((selectedEndModel M k).Ti ((Rh).chartCoordinate k y) v) =
      (if k = 0 then (-1 : ℝ) else 1) • excisionCapTarget M L k y v := by
    rw [excisionTarget_neck M hy h1 h2, smul_apply, ContinuousLinearMap.comp_apply,
      (selectedEndModel M k).T_Ti hq]
  have hε : (if k = 0 then (-1 : ℝ) else 1) * (if k = 0 then (-1 : ℝ) else 1) = 1 := by
    split <;> norm_num
  have hcap : excisionCapTarget M L k y v = (if k = 0 then (-1 : ℝ) else 1) •
      excisionTarget M y ((selectedEndModel M k).Ti ((Rh).chartCoordinate k y) v) := by
    rw [hT, smul_smul, hε, one_smul]
  rw [hcap, map_smul, (excisionTarget_inv M hy).1]

/-- Off the excision neck the neck cutoff `β σ_k` vanishes near every open-disc point. -/
theorem bodyCap_eventually_zero (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ Floer.openDisc)
    (hN : w ∉ excisionNeck M (L := L) k) :
    (fun y ↦ excisionPolyCutoff M c y * excisionCapCutoff M c k y) =ᶠ[𝓝 w] fun _ ↦ 0 := by
  have hwS : w ∈ d₀.val.surface := openDisc_subset_surface' hw
  have hns : (Rh).endDepth k w ∉ tsupport (excisionCosSin (c.ρ k)) := by
    intro h
    exact hN ⟨hw, by rw [← endDepth_eq_signed]; exact (cosSin_tsupport M c k h).1,
      by rw [← endDepth_eq_signed]; exact (cosSin_tsupport M c k h).2⟩
  filter_upwards [bodyCapCutoffOf_eventuallyEq (R := Rh) (excisionCut_nonneg M c) k hw,
    ((Rh).endDepth_contDiffAt k hwS).continuousAt.preimage_mem_nhds
      ((isClosed_tsupport _).isOpen_compl.mem_nhds hns)] with y hy hy'
  rw [hy]
  exact image_eq_zero_of_notMem_tsupport hy'

/-- The frame of the neck map is differentiable at open points of the strip. -/
theorem differentiableAt_windowFrame (k : Fin (n + 1)) {A : Point → Fibre →L[ℝ] Fibre}
    (hA : ContDiffOn ℝ ∞ A (endDeep (decide (k = 0)) (selectedEndModel M k).start))
    {q : Point} (hq : q ∈ openStrip) :
    DifferentiableAt ℝ (windowFrame (decide (k = 0)) (excisionCosSin (c.ρ k)) A) q := by
  have hN : closedStrip ∈ 𝓝 q :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hq)
      (fun _ h ↦ Ioo_subset_Icc_self h)
  exact (((windowFrame_contDiffOn (decide (k = 0)) (selectedDeep_start_lt M k le_rfl)
    (contDiff_excisionCosSin _) (cosSin_tsupport M c k) hA) q (mem_of_mem_nhds hN)).contDiffAt
      hN).differentiableAt (by simp)

/-- The inverse chart reads the polygon frame as the strip frame on the neck. -/
theorem fderiv_chartCoordinate_neck {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ excisionNeck M (L := L) k) :
    fderiv ℝ ((Rh).chartCoordinate k) w ((Sₕ).first w) = (1, 0) ∧
      fderiv ℝ ((Rh).chartCoordinate k) w ((Sₕ).second w) = (0, 1) := by
  obtain ⟨-, hwS, hq, hd, -, -⟩ := excisionNeck_spec M hw
  have hst : (selectedEndModel M k).start < (Rh).endDepth k w := by
    linarith [selectedDeep_start_lt M k (le_refl (selectedDeepDepth M k + 1))]
  have h := fderiv_chartCoordinate_frame M hq (by rw [← endDepth_eq_signed]; exact hst)
  rwa [endChart_chartCoordinate M hwS hst] at h

/-- **The composite field of `b₃₁ ∘ a₂₃` on the neck** is the window frame of `Ci_k` read through the
inverse chart. -/
theorem cross₁Field_eventuallyEq (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ excisionNeck M (L := L) k) :
    (fun y ↦ (excisionPolyFieldInv M c y).comp (excisionCapField M c k y)) =ᶠ[𝓝 w]
      fun y ↦ windowFrame (decide (k = 0)) (excisionCosSin (c.ρ k)) (selectedEndModel M k).Ci
        ((Rh).chartCoordinate k y) := by
  obtain ⟨hwD, hwS, -, hd, -, -⟩ := excisionNeck_spec M hw
  filter_upwards [bodyCapCutoffOf_eventuallyEq (R := Rh) (excisionCut_nonneg M c) k hwD,
    isOpen_ball.mem_nhds hwD, ((Rh).endDepth_contDiffAt k hwS).continuousAt.eventually
      (Ioi_mem_nhds hd)] with y hy hyD hyd
  have hyS : y ∈ d₀.val.surface := openDisc_subset_surface' hyD
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change excisionPolyCutoff M c y • excisionGaugeInv M y (excisionCapCutoff M c k y •
    excisionCapGauge M k v) = windowFrame (decide (k = 0)) (excisionCosSin (c.ρ k))
      (selectedEndModel M k).Ci ((Rh).chartCoordinate k y) v
  rw [map_smul, smul_smul, hy, excisionGaugeInv_capGauge M hyS hyd.le, windowFrame_apply,
    ← endDepth_eq_signed]

/-- **The composite field of `b₃₂ ∘ a₁₃` on the neck** is the window frame of `C_k` read through the
inverse chart. -/
theorem cross₂Field_eventuallyEq (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ excisionNeck M (L := L) k) :
    (fun y ↦ (excisionCapFieldInv M c k y).comp (excisionPolyField M c y)) =ᶠ[𝓝 w]
      fun y ↦ windowFrame (decide (k = 0)) (excisionCosSin (c.ρ k)) (selectedEndModel M k).C
        ((Rh).chartCoordinate k y) := by
  obtain ⟨hwD, hwS, -, hd, -, -⟩ := excisionNeck_spec M hw
  filter_upwards [bodyCapCutoffOf_eventuallyEq (R := Rh) (excisionCut_nonneg M c) k hwD,
    isOpen_ball.mem_nhds hwD, ((Rh).endDepth_contDiffAt k hwS).continuousAt.eventually
      (Ioi_mem_nhds hd)] with y hy hyD hyd
  have hyS : y ∈ d₀.val.surface := openDisc_subset_surface' hyD
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change excisionCapCutoff M c k y • (excisionCapGauge M k).inverse (excisionPolyCutoff M c y •
    excisionGauge M y v) = windowFrame (decide (k = 0)) (excisionCosSin (c.ρ k))
      (selectedEndModel M k).C ((Rh).chartCoordinate k y) v
  rw [map_smul, smul_smul, mul_comm, hy, capGaugeInv_excisionGauge M hyS hyd.le, windowFrame_apply,
    ← endDepth_eq_signed]

/-- The cross composite fields vanish near open-disc points off the neck. -/
theorem cross₁Field_eventually_zero (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ Floer.openDisc)
    (hN : w ∉ excisionNeck M (L := L) k) :
    (fun y ↦ (excisionPolyFieldInv M c y).comp (excisionCapField M c k y)) =ᶠ[𝓝 w] fun _ ↦ 0 := by
  filter_upwards [bodyCap_eventually_zero M c k hw hN] with y hy
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change excisionPolyCutoff M c y • excisionGaugeInv M y (excisionCapCutoff M c k y •
    excisionCapGauge M k v) = (0 : Fibre)
  rw [map_smul, smul_smul, show excisionPolyCutoff M c y * excisionCapCutoff M c k y = 0 from hy,
    zero_smul]

theorem cross₂Field_eventually_zero (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ Floer.openDisc)
    (hN : w ∉ excisionNeck M (L := L) k) :
    (fun y ↦ (excisionCapFieldInv M c k y).comp (excisionPolyField M c y)) =ᶠ[𝓝 w] fun _ ↦ 0 := by
  filter_upwards [bodyCap_eventually_zero M c k hw hN] with y hy
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change excisionCapCutoff M c k y • (excisionCapGauge M k).inverse (excisionPolyCutoff M c y •
    excisionGauge M y v) = (0 : Fibre)
  rw [map_smul, smul_smul, mul_comm,
    show excisionPolyCutoff M c y * excisionCapCutoff M c k y = 0 from hy, zero_smul]

end Neck

/-! ### Pointwise: the cap data on the necks, the cross jets -/

section Jets

variable {L : ℝ} (c : ExcisionCut M L)

theorem neck_depth_bounds (k : Fin (n + 1)) : 1 ≤ selectedDeepDepth M k + 1 := by
  linarith [selectedDeep_start_add_four_le M k (le_refl (selectedDeepDepth M k + 1)),
    (selectedEndModel M k).start_nonneg]

/-- On the neck of the input end `j + 1` the input cap datum is the polygon datum. -/
theorem inputCapData_neck (j : Fin n) {w : ℂ} (hw : w ∈ excisionNeck M (L := L) j.succ) :
    (inputCapSobolevData (Rh) j.succ L (δ⋆)).first w = (Sₕ).first w ∧
      (inputCapSobolevData (Rh) j.succ L (δ⋆)).second w = (Sₕ).second w ∧
      (inputCapSobolevData (Rh) j.succ L (δ⋆)).weight w = (Sₕ).weight w := by
  obtain ⟨-, -, hq, hd, hdL, hstrip⟩ := excisionNeck_spec M hw
  have hdp : (Rh).endDepth j.succ w = ((Rh).chartCoordinate j.succ w).1 := by
    rw [endDepth_eq_signed]
    simp [signedStripTailLength, Fin.succ_ne_zero]
  have h1 := neck_depth_bounds M j.succ
  have h := inputCapSobolevData_eq_polygon (Rh) j.succ (Fin.succ_ne_zero j) (L := L) (δ := δ⋆)
    (p := (Rh).chartCoordinate j.succ w) (by linarith) (by linarith) (Ioo_subset_Icc_self hq)
  dsimp only at h
  rw [hstrip] at h
  rw [harmonicPolygonSobolevData_eq]
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- On the output neck the output cap frame is minus the polygon frame, the weights agree. -/
theorem outputCapData_neck {w : ℂ} (hw : w ∈ excisionNeck M (L := L) 0) :
    (outputCapSobolevData (Rh) L (δ⋆)).first w = -(Sₕ).first w ∧
      (outputCapSobolevData (Rh) L (δ⋆)).second w = -(Sₕ).second w ∧
      (outputCapSobolevData (Rh) L (δ⋆)).weight w = (Sₕ).weight w := by
  obtain ⟨-, -, hq, hd, hdL, hstrip⟩ := excisionNeck_spec M hw
  have hdp : (Rh).endDepth 0 w = -((Rh).chartCoordinate 0 w).1 := by
    rw [endDepth_eq_signed]
    simp [signedStripTailLength]
  have h1 := neck_depth_bounds M 0
  have h := outputCapSobolevData_eq_polygon_reflect (Rh) (L := L) (δ := δ⋆)
    (q := (Rh).chartCoordinate 0 w) (by linarith) (by linarith) (Ioo_subset_Icc_self hq)
  dsimp only at h
  rw [hstrip] at h
  rw [harmonicPolygonSobolevData_eq]
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- **`b₃₁ ∘ a₂₃` pointwise on the neck of the input end `j + 1`**: the neck map frame. -/
theorem cross₁_jet_in (j : Fin n) {w : ℂ} (hw : w ∈ excisionNeck M (L := L) j.succ) (b : Jet) :
    discBackwardJet (Sₕ) d₀.val (excisionPolyFieldInv M c) w
        (discForwardValue (inputCapSobolevData (Rh) j.succ L (δ⋆)) (excisionCapField M c j.succ) w b,
          discForwardDeriv (inputCapSobolevData (Rh) j.succ L (δ⋆)) (inputCapDomain d₀.val)
            (excisionCapField M c j.succ) w b) =
      stripFibreJetField (windowFrame (decide (j.succ = 0)) (excisionCosSin (c.ρ j.succ))
        (selectedEndModel M j.succ).Ci) ((Rh).chartCoordinate j.succ w) b := by
  obtain ⟨hwD, hwS, hq, -, -, -⟩ := excisionNeck_spec M hw
  obtain ⟨h1, h2, h3⟩ := inputCapData_neck M j hw
  rw [discBackwardJet_forward (inputCapData_valid M c j) hwD
      (differentiableAt_excisionCapField M c j.succ hwD) (differentiableAt_excisionPolyFieldInv M c hwD)
      1 (by rw [one_smul, h1]) (by rw [one_smul, h2]) h3.symm,
    jetMul_eq_stripFibreJetField (surface_mem_nhds_of_mem_openDisc _ hwD)
      (((Rh).chartCoordinate_contDiffAt j.succ hwS).differentiableAt (by simp))
      (differentiableAt_windowFrame M c j.succ (selectedEndModel M j.succ).Ci_smooth hq)
      (fderiv_chartCoordinate_neck M hw).1 (fderiv_chartCoordinate_neck M hw).2
      (cross₁Field_eventuallyEq M c j.succ hw), one_smul, one_smul]

/-- **`b₃₁ ∘ a₂₃` pointwise on the output neck**: the neck map frame on the reflected jet. -/
theorem cross₁_jet_out {w : ℂ} (hw : w ∈ excisionNeck M (L := L) 0) (b : Jet) :
    discBackwardJet (Sₕ) d₀.val (excisionPolyFieldInv M c) w
        (discForwardValue (outputCapSobolevData (Rh) L (δ⋆)) (excisionCapField M c 0) w b,
          discForwardDeriv (outputCapSobolevData (Rh) L (δ⋆))
            (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn))
            (excisionCapField M c 0) w b) =
      stripFibreJetField (windowFrame (decide ((0 : Fin (n + 1)) = 0)) (excisionCosSin (c.ρ 0))
        (selectedEndModel M 0).Ci) ((Rh).chartCoordinate 0 w) (jetSign b) := by
  obtain ⟨hwD, hwS, hq, -, -, -⟩ := excisionNeck_spec M hw
  obtain ⟨h1, h2, h3⟩ := outputCapData_neck M hw
  rw [discBackwardJet_forward (outputCapData_valid M c) hwD
      (differentiableAt_excisionCapField M c 0 hwD) (differentiableAt_excisionPolyFieldInv M c hwD)
      (-1) (by rw [h1, neg_one_smul, neg_neg]) (by rw [h2, neg_one_smul, neg_neg]) h3.symm,
    jetMul_eq_stripFibreJetField (surface_mem_nhds_of_mem_openDisc _ hwD)
      (((Rh).chartCoordinate_contDiffAt 0 hwS).differentiableAt (by simp))
      (differentiableAt_windowFrame M c 0 (selectedEndModel M 0).Ci_smooth hq)
      (fderiv_chartCoordinate_neck M hw).1 (fderiv_chartCoordinate_neck M hw).2
      (cross₁Field_eventuallyEq M c 0 hw), jetSign_apply, neg_one_smul, neg_one_smul]

/-- **`b₃₂ ∘ a₁₃` pointwise on the neck of the input end `j + 1`**: the neck map frame. -/
theorem cross₂_jet_in (j : Fin n) {w : ℂ} (hw : w ∈ excisionNeck M (L := L) j.succ) (b : Jet) :
    discBackwardJet (inputCapSobolevData (Rh) j.succ L (δ⋆)) (inputCapDomain d₀.val)
        (excisionCapFieldInv M c j.succ) w
        (discForwardValue (Sₕ) (excisionPolyField M c) w b,
          discForwardDeriv (Sₕ) d₀.val (excisionPolyField M c) w b) =
      stripFibreJetField (windowFrame (decide (j.succ = 0)) (excisionCosSin (c.ρ j.succ))
        (selectedEndModel M j.succ).C) ((Rh).chartCoordinate j.succ w) b := by
  obtain ⟨hwD, hwS, hq, -, -, -⟩ := excisionNeck_spec M hw
  obtain ⟨h1, h2, h3⟩ := inputCapData_neck M j hw
  rw [discBackwardJet_forward (selectedSobolev_valid (G := G) (φ := φ) (d₀ := d₀) (hn := hn)) hwD
      (differentiableAt_excisionPolyField M c hwD) (differentiableAt_excisionCapFieldInv M c j.succ hwD)
      1 (by rw [one_smul, h1]) (by rw [one_smul, h2]) h3,
    jetMul_eq_stripFibreJetField (surface_mem_nhds_of_mem_openDisc _ hwD)
      (((Rh).chartCoordinate_contDiffAt j.succ hwS).differentiableAt (by simp))
      (differentiableAt_windowFrame M c j.succ (selectedEndModel M j.succ).C_smooth hq)
      (by rw [h1]; exact (fderiv_chartCoordinate_neck M hw).1)
      (by rw [h2]; exact (fderiv_chartCoordinate_neck M hw).2)
      (cross₂Field_eventuallyEq M c j.succ hw), one_smul, one_smul]

/-- **`b₃₂ ∘ a₁₃` pointwise on the output neck**: the reflected neck map frame. -/
theorem cross₂_jet_out {w : ℂ} (hw : w ∈ excisionNeck M (L := L) 0) (b : Jet) :
    discBackwardJet (outputCapSobolevData (Rh) L (δ⋆))
        (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn))
        (excisionCapFieldInv M c 0) w
        (discForwardValue (Sₕ) (excisionPolyField M c) w b,
          discForwardDeriv (Sₕ) d₀.val (excisionPolyField M c) w b) =
      jetSign (stripFibreJetField (windowFrame (decide ((0 : Fin (n + 1)) = 0))
        (excisionCosSin (c.ρ 0)) (selectedEndModel M 0).C) ((Rh).chartCoordinate 0 w) b) := by
  obtain ⟨hwD, hwS, hq, -, -, -⟩ := excisionNeck_spec M hw
  obtain ⟨h1, h2, h3⟩ := outputCapData_neck M hw
  rw [discBackwardJet_forward (selectedSobolev_valid (G := G) (φ := φ) (d₀ := d₀) (hn := hn)) hwD
      (differentiableAt_excisionPolyField M c hwD) (differentiableAt_excisionCapFieldInv M c 0 hwD)
      (-1) (by rw [h1, neg_one_smul]) (by rw [h2, neg_one_smul]) h3,
    jetMul_neg_frame (S := Sₕ) (d := d₀.val) (surface_mem_nhds_of_mem_openDisc _ hwD)
      (surface_mem_nhds_of_mem_openDisc _ hwD) h1 h2,
    jetMul_eq_stripFibreJetField (surface_mem_nhds_of_mem_openDisc _ hwD)
      (((Rh).chartCoordinate_contDiffAt 0 hwS).differentiableAt (by simp))
      (differentiableAt_windowFrame M c 0 (selectedEndModel M 0).C_smooth hq)
      (fderiv_chartCoordinate_neck M hw).1 (fderiv_chartCoordinate_neck M hw).2
      (cross₂Field_eventuallyEq M c 0 hw)]
  congr 2
  rw [jetSign_apply, neg_one_smul, neg_one_smul, neg_neg, neg_neg]

end Jets

/-! ### The cross identities -/

section Maps

variable (γ : SelectedCapPaths M) {L : ℝ} (c : ExcisionCut M L)

/-- **`b₃₁ ∘ a₂₃` on the input cap `j`** is the neck map `selectedInputNeckXInv` with `cos θ · sin θ`. -/
theorem discB₃₁_discA₂₃In (j : Fin n) (η : selectedInputCapW M j.succ L (γ.inp j)) :
    discB₃₁ M γ c (discA₂₃In M γ c j η) =
      selectedInputNeckXInv M (Fin.succ_ne_zero j) L (γ.inp j) (a₁ := selectedDeepDepth M j.succ + 1)
        (b₁ := L) le_rfl le_rfl (excisionCosSin (c.ρ j.succ)) (contDiff_excisionCosSin _)
        (cosSin_tsupport M c j.succ) η := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [backward_forward_ae (discA₂₃In_value M γ c j) (discA₂₃In_deriv M γ c j)
      (discB₃₁_ae M γ c) η,
    selectedInputNeckXInv_ae M (Fin.succ_ne_zero j) L (γ.inp j)
      (a₁ := selectedDeepDepth M j.succ + 1) (b₁ := L) le_rfl le_rfl (contDiff_excisionCosSin _)
      (cosSin_tsupport M c j.succ) η,
    ae_mem_polygonOpenDisc (Sₕ)] with w e1 e2 hw
  refine e1.trans (Eq.trans ?_ e2.symm)
  by_cases hN : w ∈ excisionNeck M (L := L) j.succ
  · rw [indicator_of_mem hN]
    exact cross₁_jet_in M c j hN _
  · rw [indicator_of_notMem hN]
    exact discBackwardJet_forward_eq_zero hw (differentiableAt_excisionCapField M c j.succ hw)
      (differentiableAt_excisionPolyFieldInv M c hw) (cross₁Field_eventually_zero M c j.succ hw hN) _

/-- **`b₃₁ ∘ a₂₃` on the output cap** is the neck map `selectedOutputNeckXInv` with `cos θ · sin θ`. -/
theorem discB₃₁_discA₂₃Out (η : selectedOutputCapW M L γ.out) :
    discB₃₁ M γ c (discA₂₃Out M γ c η) =
      selectedOutputNeckXInv M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
        (excisionCosSin (c.ρ 0)) (contDiff_excisionCosSin _) (cosSin_tsupport M c 0) η := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [backward_forward_ae (discA₂₃Out_value M γ c) (discA₂₃Out_deriv M γ c)
      (discB₃₁_ae M γ c) η,
    selectedOutputNeckXInv_ae M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
      (contDiff_excisionCosSin _) (cosSin_tsupport M c 0) η,
    ae_mem_polygonOpenDisc (Sₕ)] with w e1 e2 hw
  refine e1.trans (Eq.trans ?_ e2.symm)
  by_cases hN : w ∈ excisionNeck M (L := L) 0
  · rw [indicator_of_mem hN]
    exact cross₁_jet_out M c hN _
  · rw [indicator_of_notMem hN]
    exact discBackwardJet_forward_eq_zero hw (differentiableAt_excisionCapField M c 0 hw)
      (differentiableAt_excisionPolyFieldInv M c hw) (cross₁Field_eventually_zero M c 0 hw hN) _

/-- **`b₃₂ ∘ a₁₃` into the input cap `j`** is the neck map `selectedInputNeckX` with `cos θ · sin θ`. -/
theorem discB₃₂In_discA₁₃ (j : Fin n) (v : M.W) :
    discB₃₂In M γ c j (discA₁₃ M γ c v) =
      selectedInputNeckX M (Fin.succ_ne_zero j) L (γ.inp j) (a₁ := selectedDeepDepth M j.succ + 1)
        (b₁ := L) le_rfl le_rfl (excisionCosSin (c.ρ j.succ)) (contDiff_excisionCosSin _)
        (cosSin_tsupport M c j.succ) v := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [backward_forward_ae (discA₁₃_value M γ c) (discA₁₃_deriv M γ c)
      (discB₃₂In_ae M γ c j) v,
    selectedInputNeckX_ae M (Fin.succ_ne_zero j) L (γ.inp j)
      (a₁ := selectedDeepDepth M j.succ + 1) (b₁ := L) le_rfl le_rfl (contDiff_excisionCosSin _)
      (cosSin_tsupport M c j.succ) v,
    ae_mem_polygonOpenDisc (inputCapSobolevData (Rh) j.succ L (δ⋆))] with w e1 e2 hw
  refine e1.trans (Eq.trans ?_ e2.symm)
  by_cases hN : w ∈ excisionNeck M (L := L) j.succ
  · rw [indicator_of_mem hN]
    exact cross₂_jet_in M c j hN _
  · rw [indicator_of_notMem hN]
    exact discBackwardJet_forward_eq_zero hw (differentiableAt_excisionPolyField M c hw)
      (differentiableAt_excisionCapFieldInv M c j.succ hw)
      (cross₂Field_eventually_zero M c j.succ hw hN) _

/-- **`b₃₂ ∘ a₁₃` into the output cap** is the neck map `selectedOutputNeckX` with `cos θ · sin θ`. -/
theorem discB₃₂Out_discA₁₃ (v : M.W) :
    discB₃₂Out M γ c (discA₁₃ M γ c v) =
      selectedOutputNeckX M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
        (excisionCosSin (c.ρ 0)) (contDiff_excisionCosSin _) (cosSin_tsupport M c 0) v := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [backward_forward_ae (discA₁₃_value M γ c) (discA₁₃_deriv M γ c)
      (discB₃₂Out_ae M γ c) v,
    selectedOutputNeckX_ae M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
      (contDiff_excisionCosSin _) (cosSin_tsupport M c 0) v,
    ae_mem_polygonOpenDisc (outputCapSobolevData (Rh) L (δ⋆))] with w e1 e2 hw
  refine e1.trans (Eq.trans ?_ e2.symm)
  by_cases hN : w ∈ excisionNeck M (L := L) 0
  · rw [indicator_of_mem hN]
    exact cross₂_jet_out M c hN _
  · rw [indicator_of_notMem hN]
    exact discBackwardJet_forward_eq_zero hw (differentiableAt_excisionPolyField M c hw)
      (differentiableAt_excisionCapFieldInv M c 0 hw) (cross₂Field_eventually_zero M c 0 hw hN) _

/-- **`Q.b₃₁ ∘ Q.a₂₃` on the input cap target `j`** is `selectedInputNeckYInv` (literal `Ti`). -/
theorem discB₃₁Y_discA₂₃InY (j : Fin n) (y : selectedInputCapY M j.succ L) :
    discB₃₁Y M c (discA₂₃InY M c j y) =
      selectedInputNeckYInv M (Fin.succ_ne_zero j) L (γ.inp j) (a₁ := selectedDeepDepth M j.succ + 1)
        (b₁ := L) le_rfl le_rfl (excisionCosSin (c.ρ j.succ)) (contDiff_excisionCosSin _)
        (cosSin_tsupport M c j.succ) y := by
  apply Lp.ext
  have hac : (Sₕ).measure ≪ discMeasure := polygonMeasure_absolutelyContinuous_disc _
  filter_upwards [discB₃₁Y_ae M c (discA₂₃InY M c j y), hac.ae_eq (discA₂₃InY_ae M c j y),
    selectedInputNeckYInv_ae M (Fin.succ_ne_zero j) L (γ.inp j)
      (a₁ := selectedDeepDepth M j.succ + 1) (b₁ := L) le_rfl le_rfl (contDiff_excisionCosSin _)
      (cosSin_tsupport M c j.succ) y, ae_mem_polygonOpenDisc (Sₕ)] with w e1 e2 e3 hw
  refine e1.trans (Eq.trans ?_ e3.symm)
  rw [e2, map_smul, smul_smul]
  by_cases hN : w ∈ excisionNeck M (L := L) j.succ
  · obtain ⟨-, hwS, -, hd, hdL, -⟩ := excisionNeck_spec M hN
    rw [indicator_of_mem hN, bodyCutoffOf_mul_capCutoffOf (excisionCut_nonneg M c) j.succ hwS,
      excisionTargetInv_capTarget M hwS hd.le hdL.le, show (if j.succ = (0 : Fin (n + 1)) then (-1 : ℝ) else 1) = 1 from by simp [Fin.succ_ne_zero], windowFrame_apply,
      ← endDepth_eq_signed, one_smul, one_smul]
  · have h0 : excisionPolyCutoff M c w * excisionCapCutoff M c j.succ w = 0 :=
      (bodyCap_eventually_zero M c j.succ hw hN).self_of_nhds
    rw [indicator_of_notMem hN, h0, zero_smul]

/-- **`Q.b₃₁ ∘ Q.a₂₃` on the output cap target** is `selectedOutputNeckYInv` (literal `Ti`, sign `−1`). -/
theorem discB₃₁Y_discA₂₃OutY (y : selectedOutputCapY M L) :
    discB₃₁Y M c (discA₂₃OutY M c y) =
      selectedOutputNeckYInv M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
        (excisionCosSin (c.ρ 0)) (contDiff_excisionCosSin _) (cosSin_tsupport M c 0) y := by
  apply Lp.ext
  have hac : (Sₕ).measure ≪ discMeasure := polygonMeasure_absolutelyContinuous_disc _
  filter_upwards [discB₃₁Y_ae M c (discA₂₃OutY M c y), hac.ae_eq (discA₂₃OutY_ae M c y),
    selectedOutputNeckYInv_ae M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
      (contDiff_excisionCosSin _) (cosSin_tsupport M c 0) y, ae_mem_polygonOpenDisc (Sₕ)]
    with w e1 e2 e3 hw
  refine e1.trans (Eq.trans ?_ e3.symm)
  rw [e2, map_smul, smul_smul]
  by_cases hN : w ∈ excisionNeck M (L := L) 0
  · obtain ⟨-, hwS, -, hd, hdL, -⟩ := excisionNeck_spec M hN
    rw [indicator_of_mem hN, bodyCutoffOf_mul_capCutoffOf (excisionCut_nonneg M c) 0 hwS,
      excisionTargetInv_capTarget M hwS hd.le hdL.le, show (if (0 : Fin (n + 1)) = 0 then (-1 : ℝ) else 1) = -1 from by simp, windowFrame_apply,
      ← endDepth_eq_signed, smul_comm]
  · have h0 : excisionPolyCutoff M c w * excisionCapCutoff M c 0 w = 0 :=
      (bodyCap_eventually_zero M c 0 hw hN).self_of_nhds
    rw [indicator_of_notMem hN, h0, zero_smul]

/-- **`Q.b₃₂ ∘ Q.a₁₃` into the input cap target `j`** is `selectedInputNeckY` (literal `T`). -/
theorem discB₃₂InY_discA₁₃Y (j : Fin n) (y : PolygonLp (V := Fibre) (Sₕ) 4) :
    discB₃₂InY M c j (discA₁₃Y M c y) =
      selectedInputNeckY M (Fin.succ_ne_zero j) L (γ.inp j) (a₁ := selectedDeepDepth M j.succ + 1)
        (b₁ := L) le_rfl le_rfl (excisionCosSin (c.ρ j.succ)) (contDiff_excisionCosSin _)
        (cosSin_tsupport M c j.succ) y := by
  apply Lp.ext
  have hac : (inputCapSobolevData (Rh) j.succ L (δ⋆)).measure ≪ discMeasure :=
    polygonMeasure_absolutelyContinuous_disc _
  filter_upwards [discB₃₂InY_ae M c j (discA₁₃Y M c y), hac.ae_eq (discA₁₃Y_ae M c y),
    selectedInputNeckY_ae M (Fin.succ_ne_zero j) L (γ.inp j)
      (a₁ := selectedDeepDepth M j.succ + 1) (b₁ := L) le_rfl le_rfl (contDiff_excisionCosSin _)
      (cosSin_tsupport M c j.succ) y,
    ae_mem_polygonOpenDisc (inputCapSobolevData (Rh) j.succ L (δ⋆))] with w e1 e2 e3 hw
  refine e1.trans (Eq.trans ?_ e3.symm)
  rw [e2, map_smul, smul_smul, mul_comm]
  by_cases hN : w ∈ excisionNeck M (L := L) j.succ
  · obtain ⟨-, hwS, -, hd, hdL, -⟩ := excisionNeck_spec M hN
    rw [indicator_of_mem hN, bodyCutoffOf_mul_capCutoffOf (excisionCut_nonneg M c) j.succ hwS,
      excisionCapTargetInv_excisionTarget M c.L_nonneg hwS hd.le hdL.le, show (if j.succ = (0 : Fin (n + 1)) then (-1 : ℝ) else 1) = 1 from by simp [Fin.succ_ne_zero],
      windowFrame_apply, ← endDepth_eq_signed, one_smul, one_smul]
  · have h0 : excisionPolyCutoff M c w * excisionCapCutoff M c j.succ w = 0 :=
      (bodyCap_eventually_zero M c j.succ hw hN).self_of_nhds
    rw [indicator_of_notMem hN, h0, zero_smul]

/-- **`Q.b₃₂ ∘ Q.a₁₃` into the output cap target** is `selectedOutputNeckY` (literal `T`, sign `−1`). -/
theorem discB₃₂OutY_discA₁₃Y (y : PolygonLp (V := Fibre) (Sₕ) 4) :
    discB₃₂OutY M c (discA₁₃Y M c y) =
      selectedOutputNeckY M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
        (excisionCosSin (c.ρ 0)) (contDiff_excisionCosSin _) (cosSin_tsupport M c 0) y := by
  apply Lp.ext
  have hac : (outputCapSobolevData (Rh) L (δ⋆)).measure ≪ discMeasure :=
    polygonMeasure_absolutelyContinuous_disc _
  filter_upwards [discB₃₂OutY_ae M c (discA₁₃Y M c y), hac.ae_eq (discA₁₃Y_ae M c y),
    selectedOutputNeckY_ae M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
      (contDiff_excisionCosSin _) (cosSin_tsupport M c 0) y,
    ae_mem_polygonOpenDisc (outputCapSobolevData (Rh) L (δ⋆))] with w e1 e2 e3 hw
  refine e1.trans (Eq.trans ?_ e3.symm)
  rw [e2, map_smul, smul_smul, mul_comm]
  by_cases hN : w ∈ excisionNeck M (L := L) 0
  · obtain ⟨-, hwS, -, hd, hdL, -⟩ := excisionNeck_spec M hN
    rw [indicator_of_mem hN, bodyCutoffOf_mul_capCutoffOf (excisionCut_nonneg M c) 0 hwS,
      excisionCapTargetInv_excisionTarget M c.L_nonneg hwS hd.le hdL.le, show (if (0 : Fin (n + 1)) = 0 then (-1 : ℝ) else 1) = -1 from by simp,
      windowFrame_apply, ← endDepth_eq_signed, smul_comm]
  · have h0 : excisionPolyCutoff M c w * excisionCapCutoff M c 0 w = 0 :=
      (bodyCap_eventually_zero M c 0 hw hN).self_of_nhds
    rw [indicator_of_notMem hN, h0, zero_smul]

end Maps

/-! ### The assembled disc halves of `cross₁`, `cross₂` -/

section Assembled

variable (γ : SelectedCapPaths M) {L : ℝ} (c : ExcisionCut M L)

set_option synthInstance.maxHeartbeats 400000 in
/-- **Disc half of `cross₁`, sources**: `b₃₁ ∘ a₂₃ = XInv_out ∘ fst + ∑_j XInv_j ∘ proj_j ∘ snd` (the
same right-hand side as `stripB₄₁_stripA₂₄`). -/
theorem discCross₁ :
    (discB₃₁ M γ c).comp (discA₂₃ M γ c) =
      (selectedOutputNeckXInv M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
          (excisionCosSin (c.ρ 0)) (contDiff_excisionCosSin _) (cosSin_tsupport M c 0)).comp
          (ContinuousLinearMap.fst ℝ _ _) +
        ∑ j : Fin n, (selectedInputNeckXInv M (Fin.succ_ne_zero j) L (γ.inp j)
          (a₁ := selectedDeepDepth M j.succ + 1) (b₁ := L) le_rfl le_rfl (excisionCosSin (c.ρ j.succ))
          (contDiff_excisionCosSin _) (cosSin_tsupport M c j.succ)).comp
          ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun j : Fin n ↦ selectedInputCapW M j.succ L (γ.inp j)) j).comp
            (ContinuousLinearMap.snd ℝ _ _)) := by
  refine ContinuousLinearMap.ext fun η ↦ ?_
  refine (congrArg (discB₃₁ M γ c) (discA₂₃_apply M γ c η)).trans ?_
  refine ((map_add (discB₃₁ M γ c) _ _).trans (congrArg (_ + ·)
    (map_sum (discB₃₁ M γ c) (fun j ↦ discA₂₃In M γ c j (η.2 j)) Finset.univ))).trans ?_
  refine (congrArg₂ (· + ·) (discB₃₁_discA₂₃Out M γ c η.1)
    (Finset.sum_congr rfl fun j _ ↦ discB₃₁_discA₂₃In M γ c j (η.2 j))).trans ?_
  exact ((add_apply _ _ _).trans (congrArg (_ + ·) (sum_apply _ _ _))).symm

/-- **Disc half of `cross₂`, sources**: `b₃₂ ∘ a₁₃ = X_out.prod (pi X_j)` (the same right-hand side
as `stripB₄₂_stripA₁₄`). -/
theorem discCross₂ :
    (discB₃₂ M γ c).comp (discA₁₃ M γ c) =
      (selectedOutputNeckX M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
          (excisionCosSin (c.ρ 0)) (contDiff_excisionCosSin _) (cosSin_tsupport M c 0)).prod
        (ContinuousLinearMap.pi fun j : Fin n ↦ selectedInputNeckX M (Fin.succ_ne_zero j) L (γ.inp j)
          (a₁ := selectedDeepDepth M j.succ + 1) (b₁ := L) le_rfl le_rfl (excisionCosSin (c.ρ j.succ))
          (contDiff_excisionCosSin _) (cosSin_tsupport M c j.succ)) :=
  ContinuousLinearMap.ext fun v ↦ Prod.ext (discB₃₂Out_discA₁₃ M γ c v)
    (funext fun j ↦ discB₃₂In_discA₁₃ M γ c j v)

set_option synthInstance.maxHeartbeats 400000 in
/-- **Disc half of `cross₁`, targets** (the same right-hand side as `stripB₄₁Y_stripA₂₄Y`). -/
theorem discCross₁Y :
    (discB₃₁Y M c).comp (discA₂₃Y M c) =
      (selectedOutputNeckYInv M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
          (excisionCosSin (c.ρ 0)) (contDiff_excisionCosSin _) (cosSin_tsupport M c 0)).comp
          (ContinuousLinearMap.fst ℝ _ _) +
        ∑ j : Fin n, (selectedInputNeckYInv M (Fin.succ_ne_zero j) L (γ.inp j)
          (a₁ := selectedDeepDepth M j.succ + 1) (b₁ := L) le_rfl le_rfl (excisionCosSin (c.ρ j.succ))
          (contDiff_excisionCosSin _) (cosSin_tsupport M c j.succ)).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun j : Fin n ↦ selectedInputCapY M j.succ L) j).comp
            (ContinuousLinearMap.snd ℝ _ _)) := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  refine (congrArg (discB₃₁Y M c) (discA₂₃Y_apply M c y)).trans ?_
  refine ((map_add (discB₃₁Y M c) _ _).trans (congrArg (_ + ·)
    (map_sum (discB₃₁Y M c) (fun j ↦ discA₂₃InY M c j (y.2 j)) Finset.univ))).trans ?_
  refine (congrArg₂ (· + ·) (discB₃₁Y_discA₂₃OutY M γ c y.1)
    (Finset.sum_congr rfl fun j _ ↦ discB₃₁Y_discA₂₃InY M γ c j (y.2 j))).trans ?_
  exact ((add_apply _ _ _).trans (congrArg (_ + ·) (sum_apply _ _ _))).symm

/-- **Disc half of `cross₂`, targets** (the same right-hand side as `stripB₄₂Y_stripA₁₄Y`). -/
theorem discCross₂Y :
    (discB₃₂Y M c).comp (discA₁₃Y M c) =
      (selectedOutputNeckY M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
          (excisionCosSin (c.ρ 0)) (contDiff_excisionCosSin _) (cosSin_tsupport M c 0)).prod
        (ContinuousLinearMap.pi fun j : Fin n ↦ selectedInputNeckY M (Fin.succ_ne_zero j) L (γ.inp j)
          (a₁ := selectedDeepDepth M j.succ + 1) (b₁ := L) le_rfl le_rfl (excisionCosSin (c.ρ j.succ))
          (contDiff_excisionCosSin _) (cosSin_tsupport M c j.succ)) :=
  ContinuousLinearMap.ext fun y ↦ Prod.ext (discB₃₂OutY_discA₁₃Y M γ c y)
    (funext fun j ↦ discB₃₂InY_discA₁₃Y M γ c j y)

end Assembled

end JainFirst.Unconditional.Polygon.Caps.Excision
