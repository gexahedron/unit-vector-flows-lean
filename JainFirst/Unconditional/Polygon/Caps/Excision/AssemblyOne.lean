module

public import JainFirst.Unconditional.Polygon.Caps.Excision.MixedCrossStrip
public import JainFirst.Unconditional.Polygon.Caps.Excision.DiscIdentitiesNeck

/-!
# The partitions of unity on the two broken pieces (node `linear-excision`, assembly)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, linear gluing (11.9) (printed
pp. 154–156), applied to all ends at once as in (12.3), proved by excision: the identities
`one₁ : b₃₁ a₁₃ + b₄₁ a₁₄ = 1` (polygon) and `one₂ : b₃₂ a₂₃ + b₄₂ a₂₄ = 1` (caps) of
`Caps/ExcisionAlgebra.lean`.

The disc halves (`excision-disc`: `discOne₁_ae`, `discOne₂Out_ae`, `discOne₂In_ae` and the target versions) are
the jet lifts of `β²`, resp. `σ_k²`; the strip halves (`excision-strips`: `stripB₄₁_stripA₁₄_ae`,
`capWriteOut_capReadOut_ae`, `capWriteIn_capReadIn_ae`, …) are the strip jet lifts of `sin² θ_k` on the image of
end `k`, resp. `cos² θ_k`. Near every point either one cutoff is locally `1` and the other locally `0`, or the
point lies deep in one end, where the strip lift is the disc lift in the chart `Γ_k`
(`jetLift_eq_stripFibreJetField`; on the caps through the agreement of the cap and polygon data on the neck,
`jetSign` for the output cap), and `cos² + sin² = 1` (`excisionCos_sq_add_sin_sq`, `jetLift_add`).

* `excisionOne₁`, `excisionOne₁Y`, `excisionOne₂`, `excisionOne₂Y`.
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

local notation "Point" => (ℝ × ℝ)

/-! ### Generic facts on the jet lifts -/

section Generic

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The strip lift of the constant identity field is the identity. -/
theorem assembly_stripFibreJetField_id (q : Point) (x : V × V × V) :
    stripFibreJetField (fun _ ↦ ContinuousLinearMap.id ℝ V) q x = x := by
  rw [stripFibreJetField_apply, fderiv_const_apply]
  simp

/-- `sin²` is supported beyond the cut. -/
theorem assembly_tsupport_sin_sq (ρ : ℝ) : tsupport (fun s ↦ excisionSin ρ s ^ 2) ⊆ Ici ρ :=
  closure_minimal (fun s hs ↦ tsupport_excisionSin_subset (subset_tsupport _ fun h ↦ hs (by simp [h])))
    isClosed_Ici

/-- Below the cut the `cos²` window frame is the identity near the point. -/
theorem assembly_cos_sq_frame_eventually (out : Bool) {ρ : ℝ} {q : Point}
    (hq : signedStripTailLength out q < ρ) :
    windowFrame out (fun s ↦ excisionCos ρ s ^ 2) (fun _ ↦ ContinuousLinearMap.id ℝ V) =ᶠ[𝓝 q]
      fun _ ↦ ContinuousLinearMap.id ℝ V := by
  filter_upwards [(contDiff_signedStripTailLength out).continuous.continuousAt.eventually
    (Iio_mem_nhds hq)] with r hr
  change excisionCos ρ (signedStripTailLength out r) ^ 2 • ContinuousLinearMap.id ℝ V = _
  rw [excisionCos_of_le hr.le, one_pow, one_smul]

/-- Two data with the same frame at an interior point have the same scalar jet lift. -/
theorem assembly_jetLift_eq_of_frame {m m' : ℕ} {S S' : SobolevData} {d : Domain m} {d' : Domain m'}
    {χ : ℂ → ℝ} {w : ℂ} (hd : d.surface ∈ 𝓝 w) (hd' : d'.surface ∈ 𝓝 w)
    (h1 : S'.first w = S.first w) (h2 : S'.second w = S.second w) :
    jetLift (V := V) S' d' χ w = jetLift S d χ w := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [jetLift_apply, jetLift_apply, fderivWithin_of_mem_nhds hd, fderivWithin_of_mem_nhds hd', h1, h2]

/-- A datum with the reflected frame: its scalar jet lift is the `jetSign`-conjugate. -/
theorem assembly_jetLift_neg_frame {m m' : ℕ} {S S' : SobolevData} {d : Domain m} {d' : Domain m'}
    {χ : ℂ → ℝ} {w : ℂ} (hd : d.surface ∈ 𝓝 w) (hd' : d'.surface ∈ 𝓝 w)
    (h1 : S'.first w = -S.first w) (h2 : S'.second w = -S.second w) (x : V × V × V) :
    jetSign (jetLift S d χ w (jetSign x)) = jetLift (V := V) S' d' χ w x := by
  rw [jetLift_apply, jetLift_apply, fderivWithin_of_mem_nhds hd, fderivWithin_of_mem_nhds hd', h1, h2,
    jetSign_apply, jetSign_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [map_neg] <;> module

end Generic

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "J₀" => potentialProductStructure Dt
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Jet" => (Fibre × Fibre × Fibre)
local notation "rk" => Fintype.card Dt
local notation "δ⋆" => selectedWeight G φ
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)
local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val
local notation "Rh" => harmonicAffineEndRadii d₀.val hn

variable (M : SelectedLocalModel G φ a hn X d₀ x z u) {L : ℝ} (γ : SelectedCapPaths M)
  (c : ExcisionCut M L)

/-! ### Deep points of an end -/

/-- A point at least `ρ_k` deep in end `k` lies in the image of the polygon end `k`. -/
theorem assembly_mem_endImage (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ Floer.openDisc)
    (hk : c.ρ k ≤ (Rh).endDepth k w) : w ∈ endImage ((Kd).endChart k) := by
  have h1 : selectedDeepDepth M k + 1 < (Rh).endDepth k w := by linarith [c.deep k]
  exact capNeckRegion_subset_endImage M k (selectedDeepDepth_add_one_nonneg M k)
    (b₁ := (Rh).endDepth k w + 1) ⟨hw, by rw [← endDepth_eq_signed]; exact h1,
      by rw [← endDepth_eq_signed]; linarith⟩

/-- **The strip lift on a deep point is the disc lift in the polygon frame**: for a scalar profile `g` of
the depth of end `k`, `stripFibreJetField (windowFrame g id) (Γ_k w) = jetLift Sₕ (g ∘ dep_k) w`. -/
theorem assembly_bridge (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ Floer.openDisc)
    (hk : selectedDeepDepth M k + 1 < (Rh).endDepth k w) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    stripFibreJetField (windowFrame (decide (k = 0)) g (fun _ ↦ ContinuousLinearMap.id ℝ Fibre))
        ((Rh).chartCoordinate k w) =
      jetLift (Sₕ) d₀.val (fun y ↦ g ((Rh).endDepth k y)) w := by
  have hws := openDisc_subset_surface' (d := d₀.val) hw
  set q := (Rh).chartCoordinate k w with hqdef
  have hst : (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) q := by
    rw [← endDepth_eq_signed]
    linarith [selectedDeep_start_lt M k (le_refl (selectedDeepDepth M k + 1))]
  have hI : q ∈ endInterior k :=
    (capNeckRegion_spec (Rh) k (selectedDeepDepth_add_one_nonneg M k)
      (show w ∈ capNeckRegion (Rh) k (selectedDeepDepth M k + 1) ((Rh).endDepth k w + 1) from
        ⟨hw, by rw [← endDepth_eq_signed]; exact hk, by rw [← endDepth_eq_signed]; linarith⟩)).2.1
  have hqO : q ∈ openStrip := endInterior_subset_openStrip _ hI
  have he : ((Kd).endChart k).toFun q = w := endChart_chartCoordinate_of_mem M hw hI
  obtain ⟨hf1, hf2⟩ := fderiv_chartCoordinate_frame M hqO hst
  rw [he] at hf1 hf2
  have hΓ : DifferentiableAt ℝ ((Rh).chartCoordinate k) w :=
    ((Rh).chartCoordinate_contDiffAt k hws).differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ (fun r ↦ g (signedStripTailLength (decide (k = 0)) r)) q :=
    ((hg.comp (contDiff_signedStripTailLength _)).differentiable (by simp)) q
  exact (jetLift_eq_stripFibreJetField (mixed_surface_mem_nhds d₀.val hw) hΓ hgd hf1 hf2
    (Eventually.of_forall fun y ↦ by rw [endDepth_eq_signed])).symm

/-! ### `one₁`, pointwise -/

/-- **`one₁` at a point of the open disc** (sources): the disc lift of `β²` plus the strip lifts of
`sin² θ_k` on the end images is the identity. -/
theorem assembly_one₁_point {w : ℂ} (hw : w ∈ Floer.openDisc) (y : Jet) (F : Fin (n + 1) → ℂ → Jet)
    (hF : ∀ k, F k w = stripFibreJetField (windowFrame (decide (k = 0))
      (fun s ↦ excisionSin (c.ρ k) s ^ 2) (fun _ ↦ ContinuousLinearMap.id ℝ Fibre))
        ((Rh).chartCoordinate k w) y) :
    jetLift (Sₕ) d₀.val (fun t ↦ excisionPolyCutoff M c t ^ 2) w y +
      ∑ k : Fin (n + 1), (endImage ((Kd).endChart k)).indicator (F k) w = y := by
  have hws := openDisc_subset_surface' (d := d₀.val) hw
  have hns := mixed_surface_mem_nhds d₀.val hw
  have hzero : ∀ k, (Rh).endDepth k w < c.ρ k →
      (endImage ((Kd).endChart k)).indicator (F k) w = 0 := by
    intro k hk
    by_cases hE : w ∈ endImage ((Kd).endChart k)
    · rw [indicator_of_mem hE, hF k]
      refine stripFibreJetField_windowFrame_eq_zero _ _ (fun h ↦ (not_le.2 hk) ?_) y
      have := assembly_tsupport_sin_sq (c.ρ k) h
      rwa [← endDepth_eq_signed] at this
    · exact indicator_of_notMem hE _
  by_cases hdeep : ∃ k, c.ρ k ≤ (Rh).endDepth k w
  · obtain ⟨k, hk⟩ := hdeep
    have hpos : 0 < (Rh).endDepth k w := by linarith [c.four_lt k]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ hzero j (by
        linarith [endDepth_nonpos_of_ne hjk hws hpos, c.four_lt j]))
      (fun h ↦ absurd (Finset.mem_univ k) h), indicator_of_mem (assembly_mem_endImage M c k hw hk),
      hF k, assembly_bridge M k hw (by linarith [c.deep k])
        ((contDiff_excisionSin (c.ρ k)).pow 2)]
    have hβ : (fun t ↦ excisionPolyCutoff M c t ^ 2) =ᶠ[𝓝 w]
        fun t ↦ excisionCos (c.ρ k) ((Rh).endDepth k t) ^ 2 := by
      filter_upwards [isOpen_ball.mem_nhds hw,
        ((Rh).endDepth_contDiffAt k hws).continuousAt.eventually (Ioi_mem_nhds hpos)] with t ht htk
      exact congrArg (· ^ 2) (bodyCutoffOf_eq_cos (R := Rh) (excisionCut_nonneg M c)
        (openDisc_subset_surface' ht) htk)
    have hdc : DifferentiableWithinAt ℝ (fun t ↦ excisionCos (c.ρ k) ((Rh).endDepth k t) ^ 2)
        d₀.val.surface w :=
      ((((contDiff_excisionCos (c.ρ k)).pow 2).contDiffAt.comp w
        ((Rh).endDepth_contDiffAt k hws)).differentiableAt (by simp)).differentiableWithinAt
    have hds : DifferentiableWithinAt ℝ (fun t ↦ excisionSin (c.ρ k) ((Rh).endDepth k t) ^ 2)
        d₀.val.surface w :=
      ((((contDiff_excisionSin (c.ρ k)).pow 2).contDiffAt.comp w
        ((Rh).endDepth_contDiffAt k hws)).differentiableAt (by simp)).differentiableWithinAt
    have hsum : jetLift (V := Fibre) (Sₕ) d₀.val
          (fun t ↦ excisionCos (c.ρ k) ((Rh).endDepth k t) ^ 2) w +
        jetLift (Sₕ) d₀.val (fun t ↦ excisionSin (c.ρ k) ((Rh).endDepth k t) ^ 2) w =
          ContinuousLinearMap.id ℝ Jet := by
      rw [← jetLift_add (uniqueDiffWithinAt_of_mem_nhds hns) hdc hds]
      exact jetLift_eq_id (Eventually.of_forall fun t ↦ excisionCos_sq_add_sin_sq _)
    rw [jetLift_congr hβ]
    exact congrArg (fun T : Jet →L[ℝ] Jet ↦ T y) hsum
  · push Not at hdeep
    rw [Finset.sum_eq_zero fun k _ ↦ hzero k (hdeep k), add_zero]
    have hβ : (fun t ↦ excisionPolyCutoff M c t ^ 2) =ᶠ[𝓝 w] fun _ ↦ 1 := by
      filter_upwards [isOpen_ball.mem_nhds hw, eventually_all.2 fun k ↦
        ((Rh).endDepth_contDiffAt k hws).continuousAt.eventually (Iio_mem_nhds (hdeep k))]
        with t ht htk
      rw [show excisionPolyCutoff M c t = 1 from
        bodyCutoffOf_eq_one (openDisc_subset_surface' ht) fun k ↦ (htk k).le, one_pow]
    rw [jetLift_eq_id hβ]
    rfl

/-- **`one₁` at a point of the open disc** (targets). -/
theorem assembly_one₁Y_point {w : ℂ} (hw : w ∈ Floer.openDisc) (y : Fibre) (F : Fin (n + 1) → ℂ → Fibre)
    (hF : ∀ k, F k w = excisionSin (c.ρ k) (signedStripTailLength (decide (k = 0))
      ((Rh).chartCoordinate k w)) ^ 2 • y) :
    excisionPolyCutoff M c w ^ 2 • y +
      ∑ k : Fin (n + 1), (endImage ((Kd).endChart k)).indicator (F k) w = y := by
  have hind : ∀ k, (endImage ((Kd).endChart k)).indicator (F k) w = excisionCapCutoff M c k w ^ 2 • y := by
    intro k
    rw [mixed_capCutoff M c k hw]
    by_cases hE : w ∈ endImage ((Kd).endChart k)
    · rw [indicator_of_mem hE, hF k, ← endDepth_eq_signed]
    · rw [indicator_of_notMem hE]
      have hlt : (Rh).endDepth k w < c.ρ k :=
        not_le.1 fun h ↦ hE (assembly_mem_endImage M c k hw h)
      rw [excisionSin_of_le hlt.le]
      simp
  rw [Finset.sum_congr rfl fun k _ ↦ hind k, ← Finset.sum_smul, ← add_smul,
    show excisionPolyCutoff M c w ^ 2 + ∑ k, excisionCapCutoff M c k w ^ 2 = 1 from
      bodyCutoffOf_sq_add (excisionCut_nonneg M c) (openDisc_subset_surface' hw), one_smul]

/-! ### `one₂`, pointwise -/

/-- **`one₂` at a point of the open disc, input cap `j`** (sources). -/
theorem assembly_one₂In_point (j : Fin n) {w : ℂ} (hw : w ∈ Floer.openDisc) (y : Jet) :
    jetLift (inputCapSobolevData (Rh) j.succ L (δ⋆)) (inputCapDomain d₀.val)
        (fun t ↦ excisionCapCutoff M c j.succ t ^ 2) w y +
      stripFibreJetField (windowFrame false (fun s ↦ excisionCos (c.ρ j.succ) s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ Fibre)) ((Rh).chartCoordinate j.succ w) y = y := by
  have hws := openDisc_subset_surface' (d := d₀.val) hw
  have hdep : ∀ t, (Rh).endDepth j.succ t =
      signedStripTailLength false ((Rh).chartCoordinate j.succ t) := fun t ↦ by
    rw [endDepth_eq_signed]
    simp [Fin.succ_ne_zero]
  have hσ : (fun t ↦ excisionCapCutoff M c j.succ t ^ 2) =ᶠ[𝓝 w]
      fun t ↦ excisionSin (c.ρ j.succ) ((Rh).endDepth j.succ t) ^ 2 := by
    filter_upwards [isOpen_ball.mem_nhds hw] with t ht
    rw [mixed_capCutoff M c j.succ ht]
  have hc := ((Rh).endDepth_contDiffAt j.succ hws).continuousAt
  rcases lt_or_ge ((Rh).endDepth j.succ w) (c.ρ j.succ) with hs | hs
  · have h0 : (fun t ↦ excisionCapCutoff M c j.succ t ^ 2) =ᶠ[𝓝 w] fun _ ↦ 0 := by
      filter_upwards [hσ, hc.eventually (Iio_mem_nhds hs)] with t ht htk
      rw [ht, excisionSin_of_le htk.le]
      simp
    rw [jetLift_eq_zero h0, stripFibreJetField_congr (assembly_cos_sq_frame_eventually false
      (by rw [← hdep]; exact hs)), assembly_stripFibreJetField_id, zero_apply,
      zero_add]
  · rcases lt_or_ge (c.ρ j.succ + 1) ((Rh).endDepth j.succ w) with hs' | hs'
    · have h1 : (fun t ↦ excisionCapCutoff M c j.succ t ^ 2) =ᶠ[𝓝 w] fun _ ↦ 1 := by
        filter_upwards [hσ, hc.eventually (Ioi_mem_nhds hs')] with t ht htk
        rw [ht, excisionSin_of_ge htk.le, one_pow]
      rw [jetLift_eq_id h1, stripFibreJetField_cos_sq_eq_zero false (by rw [← hdep]; exact hs'),
        add_zero]
      rfl
    · have hk1 : selectedDeepDepth M j.succ + 1 < (Rh).endDepth j.succ w := by
        linarith [c.deep j.succ]
      have hkL : (Rh).endDepth j.succ w < L := by linarith [c.cap j.succ]
      set q := (Rh).chartCoordinate j.succ w with hqdef
      have hqC : q ∈ closedStrip := (Rh).chartCoordinate_mem_closedStrip j.succ hws
      have hq1 : (Rh).endDepth j.succ w = q.1 := by rw [hdep, mixed_signed_false]
      have hsep : 1 ≤ q.1 := by
        rw [← hq1]
        linarith [selectedDeep_start_add_four_le M j.succ (le_refl (selectedDeepDepth M j.succ + 1)),
          (selectedEndModel M j.succ).start_nonneg]
      obtain ⟨hc1, hc2, -, -⟩ := inputCapSobolevData_eq_polygon (Rh) j.succ (Fin.succ_ne_zero j)
        (L := L) (δ := δ⋆) hsep (by rw [← hq1]; exact hkL.le) hqC
      rw [strip_chartCoordinate_of_openDisc (Rh) j.succ hw, ← harmonicPolygonSobolevData_eq] at hc1 hc2
      have hb := assembly_bridge M j.succ hw hk1 ((contDiff_excisionCos (c.ρ j.succ)).pow 2)
      rw [show decide (j.succ = (0 : Fin (n + 1))) = false by simp [Fin.succ_ne_zero]] at hb
      have hcap : (inputCapDomain d₀.val).surface ∈ 𝓝 w :=
        mixed_surface_mem_nhds (inputCapDomain d₀.val) hw
      rw [hb, ← assembly_jetLift_eq_of_frame (mixed_surface_mem_nhds d₀.val hw) hcap hc1 hc2,
        jetLift_congr hσ]
      have hds : DifferentiableWithinAt ℝ (fun t ↦ excisionSin (c.ρ j.succ) ((Rh).endDepth j.succ t) ^ 2)
          (inputCapDomain d₀.val).surface w :=
        ((((contDiff_excisionSin (c.ρ j.succ)).pow 2).contDiffAt.comp w
          ((Rh).endDepth_contDiffAt j.succ hws)).differentiableAt (by simp)).differentiableWithinAt
      have hdc : DifferentiableWithinAt ℝ (fun t ↦ excisionCos (c.ρ j.succ) ((Rh).endDepth j.succ t) ^ 2)
          (inputCapDomain d₀.val).surface w :=
        ((((contDiff_excisionCos (c.ρ j.succ)).pow 2).contDiffAt.comp w
          ((Rh).endDepth_contDiffAt j.succ hws)).differentiableAt (by simp)).differentiableWithinAt
      have hsum : jetLift (V := Fibre) (inputCapSobolevData (Rh) j.succ L (δ⋆)) (inputCapDomain d₀.val)
            (fun t ↦ excisionSin (c.ρ j.succ) ((Rh).endDepth j.succ t) ^ 2) w +
          jetLift (inputCapSobolevData (Rh) j.succ L (δ⋆)) (inputCapDomain d₀.val)
            (fun t ↦ excisionCos (c.ρ j.succ) ((Rh).endDepth j.succ t) ^ 2) w =
            ContinuousLinearMap.id ℝ Jet := by
        rw [← jetLift_add (uniqueDiffWithinAt_of_mem_nhds hcap) hds hdc]
        exact jetLift_eq_id (Eventually.of_forall fun t ↦ by
          beta_reduce
          rw [add_comm (excisionSin _ _ ^ 2)]
          exact excisionCos_sq_add_sin_sq _)
      exact congrArg (fun T : Jet →L[ℝ] Jet ↦ T y) hsum

/-- **`one₂` at a point of the open disc, output cap** (sources; the cap jet is reflected by `jetSign`). -/
theorem assembly_one₂Out_point {w : ℂ} (hw : w ∈ Floer.openDisc) (y : Jet) :
    jetLift (outputCapSobolevData (Rh) L (δ⋆)) (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn))
        (fun t ↦ excisionCapCutoff M c 0 t ^ 2) w y +
      jetSign (stripFibreJetField (windowFrame true (fun s ↦ excisionCos (c.ρ 0) s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ Fibre)) ((Rh).chartCoordinate 0 w) (jetSign y)) = y := by
  have hws := openDisc_subset_surface' (d := d₀.val) hw
  have hdep : ∀ t, (Rh).endDepth 0 t =
      signedStripTailLength true ((Rh).chartCoordinate 0 t) := fun t ↦ by
    rw [endDepth_eq_signed]
    simp
  have hσ : (fun t ↦ excisionCapCutoff M c 0 t ^ 2) =ᶠ[𝓝 w]
      fun t ↦ excisionSin (c.ρ 0) ((Rh).endDepth 0 t) ^ 2 := by
    filter_upwards [isOpen_ball.mem_nhds hw] with t ht
    rw [mixed_capCutoff M c 0 ht]
  have hc := ((Rh).endDepth_contDiffAt 0 hws).continuousAt
  have hss : ∀ v : Jet, jetSign (jetSign v) = v := fun v ↦ by
    rw [jetSign_apply, jetSign_apply]
    simp
  rcases lt_or_ge ((Rh).endDepth 0 w) (c.ρ 0) with hs | hs
  · have h0 : (fun t ↦ excisionCapCutoff M c 0 t ^ 2) =ᶠ[𝓝 w] fun _ ↦ 0 := by
      filter_upwards [hσ, hc.eventually (Iio_mem_nhds hs)] with t ht htk
      rw [ht, excisionSin_of_le htk.le]
      simp
    rw [jetLift_eq_zero h0, stripFibreJetField_congr (assembly_cos_sq_frame_eventually true
      (by rw [← hdep]; exact hs)), assembly_stripFibreJetField_id, hss, zero_apply,
      zero_add]
  · rcases lt_or_ge (c.ρ 0 + 1) ((Rh).endDepth 0 w) with hs' | hs'
    · have h1 : (fun t ↦ excisionCapCutoff M c 0 t ^ 2) =ᶠ[𝓝 w] fun _ ↦ 1 := by
        filter_upwards [hσ, hc.eventually (Ioi_mem_nhds hs')] with t ht htk
        rw [ht, excisionSin_of_ge htk.le, one_pow]
      rw [jetLift_eq_id h1, stripFibreJetField_cos_sq_eq_zero true (by rw [← hdep]; exact hs'),
        map_zero, add_zero]
      rfl
    · have hk1 : selectedDeepDepth M 0 + 1 < (Rh).endDepth 0 w := by linarith [c.deep 0]
      have hkL : (Rh).endDepth 0 w < L := by linarith [c.cap 0]
      set q := (Rh).chartCoordinate 0 w with hqdef
      have hqC : q ∈ closedStrip := (Rh).chartCoordinate_mem_closedStrip 0 hws
      have hq1 : (Rh).endDepth 0 w = -q.1 := by rw [hdep, mixed_signed_true]
      have hsep : 1 ≤ -q.1 := by
        rw [← hq1]
        linarith [selectedDeep_start_add_four_le M 0 (le_refl (selectedDeepDepth M 0 + 1)),
          (selectedEndModel M 0).start_nonneg]
      obtain ⟨hc1, hc2, -, -⟩ := outputCapSobolevData_eq_polygon_reflect (Rh) (L := L) (δ := δ⋆)
        hsep (by rw [← hq1]; exact hkL.le) hqC
      rw [strip_chartCoordinate_of_openDisc (Rh) 0 hw, ← harmonicPolygonSobolevData_eq] at hc1 hc2
      have hb := assembly_bridge M 0 hw hk1 ((contDiff_excisionCos (c.ρ 0)).pow 2)
      rw [show decide ((0 : Fin (n + 1)) = 0) = true by simp] at hb
      have hcap : (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn)).surface ∈ 𝓝 w :=
        mixed_surface_mem_nhds _ hw
      rw [hb, assembly_jetLift_neg_frame (mixed_surface_mem_nhds d₀.val hw) hcap hc1 hc2,
        jetLift_congr hσ]
      have hds : DifferentiableWithinAt ℝ (fun t ↦ excisionSin (c.ρ 0) ((Rh).endDepth 0 t) ^ 2)
          (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn)).surface w :=
        ((((contDiff_excisionSin (c.ρ 0)).pow 2).contDiffAt.comp w
          ((Rh).endDepth_contDiffAt 0 hws)).differentiableAt (by simp)).differentiableWithinAt
      have hdc : DifferentiableWithinAt ℝ (fun t ↦ excisionCos (c.ρ 0) ((Rh).endDepth 0 t) ^ 2)
          (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn)).surface w :=
        ((((contDiff_excisionCos (c.ρ 0)).pow 2).contDiffAt.comp w
          ((Rh).endDepth_contDiffAt 0 hws)).differentiableAt (by simp)).differentiableWithinAt
      have hsum : jetLift (V := Fibre) (outputCapSobolevData (Rh) L (δ⋆))
            (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn))
            (fun t ↦ excisionSin (c.ρ 0) ((Rh).endDepth 0 t) ^ 2) w +
          jetLift (outputCapSobolevData (Rh) L (δ⋆))
            (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn))
            (fun t ↦ excisionCos (c.ρ 0) ((Rh).endDepth 0 t) ^ 2) w =
            ContinuousLinearMap.id ℝ Jet := by
        rw [← jetLift_add (uniqueDiffWithinAt_of_mem_nhds hcap) hds hdc]
        exact jetLift_eq_id (Eventually.of_forall fun t ↦ by
          beta_reduce
          rw [add_comm (excisionSin _ _ ^ 2)]
          exact excisionCos_sq_add_sin_sq _)
      exact congrArg (fun T : Jet →L[ℝ] Jet ↦ T y) hsum

/-! ### The four identities -/

/-- **`one₁` on sources**: `R.b₃₁ ∘ R.a₁₃ + R.b₄₁ ∘ R.a₁₄ = 1` on the polygon. -/
theorem excisionOne₁ :
    (discB₃₁ M γ c).comp (discA₁₃ M γ c) + (stripB₄₁ M c).comp (stripA₁₄ M c) =
      ContinuousLinearMap.id ℝ M.W := by
  refine ContinuousLinearMap.ext fun v ↦ Subtype.ext (Lp.ext ?_)
  filter_upwards [Lp.coeFn_add (((discB₃₁ M γ c).comp (discA₁₃ M γ c) v).val)
      (stripB₄₁ M c (stripA₁₄ M c v)).val, discOne₁_ae M γ c v, stripB₄₁_stripA₁₄_ae M c v,
    ae_mem_polygonOpenDisc (Sₕ)] with w h1 h2 h3 hw
  exact h1.trans ((congrArg₂ (· + ·) h2 h3).trans (assembly_one₁_point M c hw (v.val w) _ fun k ↦ rfl))

/-- **`one₁` on targets**: `Q.b₃₁ ∘ Q.a₁₃ + Q.b₄₁ ∘ Q.a₁₄ = 1`. -/
theorem excisionOne₁Y :
    (discB₃₁Y M c).comp (discA₁₃Y M c) + (stripB₄₁Y M c).comp (stripA₁₄Y M c) =
      ContinuousLinearMap.id ℝ (PolygonLp (V := Fibre) (Sₕ) 4) := by
  refine ContinuousLinearMap.ext fun y ↦ Lp.ext ?_
  filter_upwards [Lp.coeFn_add ((discB₃₁Y M c).comp (discA₁₃Y M c) y) (stripB₄₁Y M c (stripA₁₄Y M c y)),
    discOne₁Y_ae M c y, stripB₄₁Y_stripA₁₄Y_ae M c y, ae_mem_polygonOpenDisc (Sₕ)] with w h1 h2 h3 hw
  exact h1.trans ((congrArg₂ (· + ·) h2 h3).trans (assembly_one₁Y_point M c hw (y w) _ fun k ↦ rfl))

/-- **`one₂` on sources**: `R.b₃₂ ∘ R.a₂₃ + R.b₄₂ ∘ R.a₂₄ = 1` on the caps. -/
theorem excisionOne₂ :
    (discB₃₂ M γ c).comp (discA₂₃ M γ c) + (stripB₄₂ M γ c).comp (stripA₂₄ M γ c) =
      ContinuousLinearMap.id ℝ (capSourceSpace M L γ) := by
  refine ContinuousLinearMap.ext fun η ↦ Prod.ext (Subtype.ext (Lp.ext ?_))
    (funext fun j ↦ Subtype.ext (Lp.ext ?_))
  · filter_upwards [Lp.coeFn_add ((((discB₃₂ M γ c).comp (discA₂₃ M γ c)) η).1).val
        (capWriteOut M γ c (capReadOut M γ c η.1)).val, discOne₂Out_ae M γ c η,
      capWriteOut_capReadOut_ae M γ c η.1,
      ae_mem_polygonOpenDisc (outputCapSobolevData (Rh) L (δ⋆))] with w h1 h2 h3 hw
    exact h1.trans ((congrArg₂ (· + ·) h2 h3).trans (assembly_one₂Out_point M c hw _))
  · filter_upwards [Lp.coeFn_add ((((discB₃₂ M γ c).comp (discA₂₃ M γ c)) η).2 j).val
        (capWriteIn M γ c j (capReadIn M γ c j (η.2 j))).val, discOne₂In_ae M γ c η j,
      capWriteIn_capReadIn_ae M γ c j (η.2 j),
      ae_mem_polygonOpenDisc (inputCapSobolevData (Rh) j.succ L (δ⋆))] with w h1 h2 h3 hw
    exact h1.trans ((congrArg₂ (· + ·) h2 h3).trans (assembly_one₂In_point M c j hw _))

/-- **`one₂` on targets**: `Q.b₃₂ ∘ Q.a₂₃ + Q.b₄₂ ∘ Q.a₂₄ = 1`. -/
theorem excisionOne₂Y :
    (discB₃₂Y M c).comp (discA₂₃Y M c) + (stripB₄₂Y M c).comp (stripA₂₄Y M c) =
      ContinuousLinearMap.id ℝ (capTargetSpace M L) := by
  refine ContinuousLinearMap.ext fun y ↦ Prod.ext (Lp.ext ?_) (funext fun j ↦ Lp.ext ?_)
  · filter_upwards [Lp.coeFn_add ((((discB₃₂Y M c).comp (discA₂₃Y M c)) y).1)
        (capWriteOutY M c (capReadOutY M c y.1)), discOne₂OutY_ae M c y,
      capWriteOutY_capReadOutY_ae M c y.1,
      ae_mem_polygonOpenDisc (outputCapSobolevData (Rh) L (δ⋆))] with w h1 h2 h3 hw
    refine h1.trans ((congrArg₂ (· + ·) h2 h3).trans ?_)
    have hdep : (Rh).endDepth 0 w = -((Rh).chartCoordinate 0 w).1 := by
      rw [endDepth_eq_signed]
      simp [signedStripTailLength]
    rw [mixed_capCutoff M c 0 hw, ← hdep, ← add_smul, add_comm (excisionSin _ _ ^ 2),
      excisionCos_sq_add_sin_sq, one_smul]
    rfl
  · filter_upwards [Lp.coeFn_add ((((discB₃₂Y M c).comp (discA₂₃Y M c)) y).2 j)
        (capWriteInY M c j (capReadInY M c j (y.2 j))), discOne₂InY_ae M c y j,
      capWriteInY_capReadInY_ae M c j (y.2 j),
      ae_mem_polygonOpenDisc (inputCapSobolevData (Rh) j.succ L (δ⋆))] with w h1 h2 h3 hw
    refine h1.trans ((congrArg₂ (· + ·) h2 h3).trans ?_)
    have hdep : (Rh).endDepth j.succ w = ((Rh).chartCoordinate j.succ w).1 := by
      rw [endDepth_eq_signed]
      simp [signedStripTailLength, Fin.succ_ne_zero]
    rw [mixed_capCutoff M c j.succ hw, ← hdep, ← add_smul, add_comm (excisionSin _ _ ^ 2),
      excisionCos_sq_add_sin_sq, one_smul]
    rfl

end JainFirst.Unconditional.Polygon.Caps.Excision
