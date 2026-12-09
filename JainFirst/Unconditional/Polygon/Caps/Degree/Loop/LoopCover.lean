module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.EndSide
public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.SideCharts

/-!
# The glued loop of the capped polygon has even Maslov index (CD-5)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, Prop. 11.13: a loop of Lagrangian planes carrying a continuous
orientation has even Maslov index. Here the orientation of the glued loop `excisionLoop M γ c` is the brane orientation
along the polygon sides, carried through the necks by the literal end frames (Lemma P, `endC_side_pos`) and through the
cap arcs by the orientation-matched cap paths (`OutputBraneCompatible`, `InputBraneCompatible`).

The oriented cover (`maslovIndex_even_of_orientedCover`) is indexed by `Fin (n + 1) ⊕ Circle`:

* cap member `k`: `loopCapSet M c k` (`ζ_k` and the surface points with `ρ_k < dep_k`), frame
  `Ĝ_k ∘ capFrame_k ∘ (start brane basis)` (`loopCapFrame`);
* side member `w₀`: the oriented side chart of `exists_loopSideChart`, frame `G(w) ∘ sf(w)`;
* overlaps: cap–cap (`loopCapSet_unique`), side–side (Lemma S, `LoopBraneFrame.exists_pos`), cap–side on the neck
  (`loopNeck_pos`: `excisionGauge_deep`, Lemma P and the neck cap frames `loopCapNeck_pos`).

For `Dart Eg` empty the planes live in `Fin 0 → ℂ` and one global frame works.

* **`excisionLoop_maslov_even`**.
-/

public noncomputable section

open Filter Function Module Set TauCeti JainFirst.DiscSobolev
open scoped ContDiff Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Excision JainFirst.NativeInterface.V2.MarkedAffineSplice
  JainFirst.Native.StripAnalysis

/-! ### Linear algebra -/

/-- **Two frames positively related to a common frame are positively related.** -/
theorem loopPos_of_common {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    {A B Lf : (ι → ℝ) →ₗ[ℝ] V} {P₁ P₂ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (h₁ : A = Lf ∘ₗ P₁) (h₂ : B = Lf ∘ₗ P₂) (hP₁ : 0 < LinearMap.det P₁) (hP₂ : 0 < LinearMap.det P₂) :
    ∃ P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), A = B ∘ₗ P ∧ 0 < LinearMap.det P := by
  obtain ⟨u, hu⟩ : IsUnit P₂ := (LinearMap.isUnit_iff_isUnit_det P₂).2 (isUnit_iff_ne_zero.2 hP₂.ne')
  have hinv : ∀ x, (u : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) ((↑u⁻¹ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) x) = x := fun x ↦
    congrArg (fun T : Module.End ℝ (ι → ℝ) ↦ T x) (Units.mul_inv u)
  refine ⟨(↑u⁻¹ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) ∘ₗ P₁, ?_, ?_⟩
  · refine LinearMap.ext fun v ↦ ?_
    rw [h₁, h₂, ← hu]
    simp only [LinearMap.comp_apply]
    rw [hinv]
  · have hdet : LinearMap.det (u : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) * LinearMap.det (↑u⁻¹ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hu' : 0 < LinearMap.det (u : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) := hu ▸ hP₂
    rw [LinearMap.det_comp]
    exact mul_pos (pos_of_mul_pos_right (hdet ▸ one_pos) hu'.le) hP₁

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

local notation "Rh" => harmonicAffineEndRadii d₀.val hn

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

/-! ### Cap members -/

/-- **The start frame of the cap path of end `k`**: the transported positive upper brane basis of the output end, the
lower one of an input end. -/
@[expose] def loopStartFrame [Nonempty Dt] (k : Fin (n + 1)) : (Fin rk → ℝ) →ₗ[ℝ] Fibre :=
  Fin.cases (motive := fun _ ↦ (Fin rk → ℝ) →ₗ[ℝ] Fibre) (basisFrame (loopUpperBasis M 0))
    (fun j ↦ basisFrame (loopLowerBasis M j.succ)) k

theorem range_loopStartFrame [Nonempty Dt] (k : Fin (n + 1)) :
    LinearMap.range (loopStartFrame M k) = excisionCapStart M k := by
  cases k using Fin.cases with
  | zero => exact range_basisFrame _
  | succ j => exact range_basisFrame _

theorem loopStartFrame_injective [Nonempty Dt] (k : Fin (n + 1)) : Injective (loopStartFrame M k) := by
  cases k using Fin.cases with
  | zero => exact basisFrame_injective _
  | succ j => exact basisFrame_injective _

/-- **The cap member frame of end `k`**: `Ĝ_k ∘ capFrame_k(w) ∘ (start brane basis)`. -/
@[expose] def loopCapFrame [Nonempty Dt] (γ : SelectedCapPaths M) (L : ℝ) (k : Fin (n + 1)) (w : Circle) :
    (Fin rk → ℝ) →L[ℝ] (Fin rk → ℂ) :=
  (excisionCapGauge M k).comp ((excisionCapFrame M γ L k w).comp (LinearMap.toContinuousLinearMap (loopStartFrame M k)))

/-- **The cap member set of end `k`**: the puncture `ζ_k` and the surface points deeper than `ρ_k`. -/
@[expose] def loopCapSet {L : ℝ} (c : ExcisionCut M L) (k : Fin (n + 1)) : Set Circle :=
  {w | (w : ℂ) = d₀.val.puncture k ∨ ((w : ℂ) ∈ d₀.val.surface ∧ c.ρ k < (Rh).endDepth k (w : ℂ))}

theorem isOpen_loopCapSet {L : ℝ} (c : ExcisionCut M L) (k : Fin (n + 1)) : IsOpen (loopCapSet M c k) := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  rcases hw with hp | ⟨hs, hd⟩
  · obtain ⟨V₁, hV₁, hkV₁, hdep⟩ := exists_nhds_puncture_depth (Rh) k (c.ρ k)
    let V₂ : Set ℂ := (d₀.val.puncture '' {j | j ≠ k})ᶜ
    have hV₂ : IsOpen V₂ := ((Set.toFinite _).image _).isClosed.isOpen_compl
    have hkV₂ : d₀.val.puncture k ∈ V₂ := by
      rintro ⟨j, hj, hjk⟩
      exact hj (V4.polygonDomain_puncture_injective _ hjk)
    have hmem : ((↑) : Circle → ℂ) ⁻¹' (V₁ ∩ V₂) ∈ 𝓝 w :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds ((hV₁.inter hV₂).mem_nhds (hp ▸ ⟨hkV₁, hkV₂⟩))
    filter_upwards [hmem] with y hy
    by_cases hyk : (y : ℂ) = d₀.val.puncture k
    · exact Or.inl hyk
    · have hyS : (y : ℂ) ∈ d₀.val.surface := by
        refine ⟨circle_mem_closedDisc y, ?_⟩
        rintro ⟨j, hj⟩
        by_cases hjk : j = k
        · exact hyk (hjk ▸ hj.symm)
        · exact hy.2 ⟨j, hjk, hj⟩
      exact Or.inr ⟨hyS, hdep y ⟨hy.1, hyS⟩⟩
  · have hc : ContinuousAt (fun y : Circle ↦ (Rh).endDepth k (y : ℂ)) w :=
      ((Rh).endDepth_contDiffAt k hs).continuousAt.comp continuous_subtype_val.continuousAt
    let V₀ : Set ℂ := (Set.range d₀.val.puncture)ᶜ
    have hV₀ : IsOpen V₀ := (Set.finite_range _).isClosed.isOpen_compl
    have hmem : ((↑) : Circle → ℂ) ⁻¹' V₀ ∈ 𝓝 w :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (hV₀.mem_nhds hs.2)
    filter_upwards [hmem, hc.eventually (Ioi_mem_nhds hd)] with y hy hyd
    exact Or.inr ⟨⟨circle_mem_closedDisc y, hy⟩, hyd⟩

/-- At most one cap member contains a point. -/
theorem loopCapSet_unique {L : ℝ} (c : ExcisionCut M L) {k k' : Fin (n + 1)} {w : Circle}
    (h : w ∈ loopCapSet M c k) (h' : w ∈ loopCapSet M c k') : k = k' := by
  by_contra hne
  rcases h with h | ⟨hs, hd⟩ <;> rcases h' with h' | ⟨hs', hd'⟩
  · exact hne (V4.polygonDomain_puncture_injective _ (h.symm.trans h'))
  · exact hs'.2 ⟨k, h.symm⟩
  · exact hs.2 ⟨k', h'.symm⟩
  · have hpos : 0 < (Rh).endDepth k w := by linarith [c.four_lt k]
    have := endDepth_nonpos_of_ne (fun e ↦ hne e.symm) hs hpos
    linarith [c.four_lt k']

theorem continuousOn_loopCapFrame [Nonempty Dt] (γ : SelectedCapPaths M) {L : ℝ} (c : ExcisionCut M L)
    (k : Fin (n + 1)) : ContinuousOn (loopCapFrame M γ L k) (loopCapSet M c k) := by
  intro w hw
  have hne : ∀ j, j ≠ k → (w : ℂ) ≠ d₀.val.puncture j := by
    intro j hj hwj
    rcases hw with hw | ⟨hs, -⟩
    · exact hj (V4.polygonDomain_puncture_injective _ (hwj.symm.trans hw))
    · exact hs.2 ⟨j, hwj.symm⟩
  have hA : ContinuousAt (fun y : Circle ↦ excisionCapFrame M γ L k (y : ℂ)) w :=
    (excisionCapFrame_contDiffAt M γ L k (circle_mem_closedDisc w) hne).continuousAt.comp
      continuous_subtype_val.continuousAt
  exact (continuousAt_const.clm_comp (hA.clm_comp continuousAt_const)).continuousWithinAt

theorem injective_loopCapFrame [Nonempty Dt] (γ : SelectedCapPaths M) (L : ℝ) (k : Fin (n + 1)) (w : Circle) :
    Injective (loopCapFrame M γ L k w) := by
  have hF : Injective (excisionCapFrame M γ L k w) := by
    intro v v' h
    have h' := congrArg (excisionCapFrameInv M γ L k w) h
    rwa [excisionCapFrame_inv, excisionCapFrame_inv] at h'
  exact (excisionCapGauge_injective M k).comp (hF.comp (loopStartFrame_injective M k))

theorem range_loopCapFrame [Nonempty Dt] (γ : SelectedCapPaths M) {L : ℝ} (c : ExcisionCut M L)
    {k : Fin (n + 1)} {w : Circle} (hw : w ∈ loopCapSet M c k) :
    LinearMap.range (loopCapFrame M γ L k w : (Fin rk → ℝ) →ₗ[ℝ] (Fin rk → ℂ)) =
      circlePlanes (excisionLoop M γ c) w := by
  have hcoe : (loopCapFrame M γ L k w : (Fin rk → ℝ) →ₗ[ℝ] (Fin rk → ℂ)) =
      (excisionCapGauge M k : Fibre →ₗ[ℝ] (Fin rk → ℂ)) ∘ₗ
        ((excisionCapFrame M γ L k w : Fibre →ₗ[ℝ] Fibre) ∘ₗ loopStartFrame M k) := rfl
  rw [hcoe, LinearMap.range_comp, LinearMap.range_comp, range_loopStartFrame,
    excisionLoop_cap M γ c (hw.imp id fun h ↦ ⟨h.1, h.2.le⟩), excisionCapPlanes_eq_map]

/-! ### The necks -/

/-- **The neck cap frames** on the start brane basis are positively related to the brane frame of the side. -/
theorem loopCapNeck_pos [Nonempty Dt] (γ : SelectedCapPaths M) (hout : OutputBraneCompatible M γ.out)
    (hin : ∀ j, InputBraneCompatible M j.succ (γ.inp j)) {L : ℝ} (k : Fin (n + 1)) {w : ℂ}
    (hw : w ∈ d₀.val.surface) (b : Bool)
    (hq : (Rh).chartCoordinate k w = (((Rh).chartCoordinate k w).1, if b then 1 else 0))
    (hL : (Rh).endDepth k w ≤ L) :
    ∃ P : (Fin rk → ℝ) →ₗ[ℝ] (Fin rk → ℝ),
      (excisionCapFrame M γ L k w : Fibre →ₗ[ℝ] Fibre) ∘ₗ loopStartFrame M k = loopSideFrame M k b ∘ₗ P ∧
        0 < LinearMap.det P := by
  cases k using Fin.cases with
  | zero =>
    have hL' : -((Rh).chartCoordinate 0 w).1 ≤ L := by
      simpa [AffineEndRadii.endDepth] using hL
    exact outputCapFrame_neck_pos M γ.out hout hw b hq hL'
  | succ j =>
    have hL' : ((Rh).chartCoordinate j.succ w).1 ≤ L := by
      simpa [AffineEndRadii.endDepth, Fin.succ_ne_zero] using hL
    exact inputCapFrame_neck_pos M j (γ.inp j) (hin j) hw b hq hL'

/-- **The neck overlap**: on a side point with `ρ_k < dep_k < ρ_k + 1`, the side frame `G ∘ f` and the cap frame are
both positively related to `Ĝ_k ∘ loopSideFrame M k b`. -/
theorem loopNeck_pos [Nonempty Dt] (γ : SelectedCapPaths M) {L : ℝ} (c : ExcisionCut M L)
    (hout : OutputBraneCompatible M γ.out) (hin : ∀ j, InputBraneCompatible M j.succ (γ.inp j))
    {k i : Fin (n + 1)} {w : Circle} (hw : (w : ℂ) ∈ d₀.val.side i) (hk1 : c.ρ k < (Rh).endDepth k w)
    (hk2 : (Rh).endDepth k w < c.ρ k + 1) {f : (Fin rk → ℝ) →L[ℝ] Fibre} (hf : LoopBraneFrame M i w f) :
    ∃ (P₁ P₂ : (Fin rk → ℝ) →ₗ[ℝ] (Fin rk → ℝ)) (Lf : (Fin rk → ℝ) →ₗ[ℝ] (Fin rk → ℂ)),
      (((excisionGauge M w).comp f : (Fin rk → ℝ) →L[ℝ] (Fin rk → ℂ)) : (Fin rk → ℝ) →ₗ[ℝ] (Fin rk → ℂ)) =
          Lf ∘ₗ P₁ ∧
        (loopCapFrame M γ L k w : (Fin rk → ℝ) →ₗ[ℝ] (Fin rk → ℂ)) = Lf ∘ₗ P₂ ∧
        0 < LinearMap.det P₁ ∧ 0 < LinearMap.det P₂ := by
  have hwS := side_subset_surface' d₀.val i hw
  have hpos : 0 < signedStripTailLength (decide (k = 0)) ((Rh).chartCoordinate k w) := by
    rw [← endDepth_eq_signed]
    linarith [c.four_lt k]
  obtain ⟨b', hb', hH, he⟩ := exists_side_point (selectedEndModel M k) hwS (circle_mem_discBoundary w) hpos
  have hik := side_eq_of_mem (selectedEndModel M k) hw hH he
  obtain ⟨P₁, hP₁, hP₁det⟩ := endC_side_pos M k b' hw hb' (by linarith [c.start_add_four_lt k]) hik hf
  obtain ⟨P₂, hP₂, hP₂det⟩ := loopCapNeck_pos M γ hout hin (L := L) k hwS b' hb' (by linarith [c.cap k])
  refine ⟨P₁, P₂, (excisionCapGauge M k : Fibre →ₗ[ℝ] (Fin rk → ℂ)) ∘ₗ loopSideFrame M k b', ?_, ?_, hP₁det, hP₂det⟩
  · rw [excisionGauge_deep M hwS (by linarith [c.deep k]), LinearMap.comp_assoc, ← hP₁]
    rfl
  · rw [LinearMap.comp_assoc, ← hP₂]
    rfl

/-! ### The oriented cover and the parity theorem -/

/-- **CD-5 for a nonempty dart set.** -/
theorem excisionLoop_maslov_even_of_nonempty [Nonempty Dt] {L : ℝ} (γ : SelectedCapPaths M) (c : ExcisionCut M L)
    (hout : OutputBraneCompatible M γ.out) (hin : ∀ j, InputBraneCompatible M j.succ (γ.inp j)) :
    Even (excisionLoop M γ c).maslovIndex := by
  choose U' sf' hU'o hsf'c hside hU'mem using exists_loopSideChart M c
  choose iS hiS using hside
  have hsideS : ∀ w₀, ∀ w ∈ U' w₀, (w : ℂ) ∈ d₀.val.surface := fun w₀ w hw ↦
    side_subset_surface' d₀.val _ (hiS w₀ w hw).1
  let U : Fin (n + 1) ⊕ Circle → Set Circle := Sum.elim (loopCapSet M c) U'
  let f : Fin (n + 1) ⊕ Circle → Circle → (Fin rk → ℝ) →L[ℝ] (Fin rk → ℂ) :=
    Sum.elim (loopCapFrame M γ L) (fun w₀ w ↦ (excisionGauge M w).comp (sf' w₀ w))
  refine maslovIndex_even_of_orientedCover (U := U) (f := f) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (k | w₀)
    · exact isOpen_loopCapSet M c k
    · exact hU'o w₀
  · intro w
    by_cases hp : ∃ k, (w : ℂ) = d₀.val.puncture k
    · obtain ⟨k, hk⟩ := hp
      exact ⟨Sum.inl k, Or.inl hk⟩
    · have hwS : (w : ℂ) ∈ d₀.val.surface := ⟨circle_mem_closedDisc w, fun ⟨k, hk⟩ ↦ hp ⟨k, hk.symm⟩⟩
      by_cases hd : ∃ k, c.ρ k < (Rh).endDepth k w
      · obtain ⟨k, hk⟩ := hd
        exact ⟨Sum.inl k, Or.inr ⟨hwS, hk⟩⟩
      · simp only [not_exists, not_lt] at hd
        exact ⟨Sum.inr w, hU'mem w hwS hd⟩
  · rintro (k | w₀)
    · exact continuousOn_loopCapFrame M γ c k
    · exact ((contDiffOn_excisionGauge M).continuousOn.comp continuous_subtype_val.continuousOn
        (fun w hw ↦ hsideS w₀ w hw)).clm_comp (hsf'c w₀)
  · rintro (k | w₀) w hw
    · exact injective_loopCapFrame M γ L k w
    · exact (excisionGauge_injective M (hsideS w₀ w hw)).comp (LoopBraneFrame.injective M (hiS w₀ w hw).2.2)
  · rintro (k | w₀) w hw
    · exact range_loopCapFrame M γ c hw
    · obtain ⟨hwi, hdep, hfr⟩ := hiS w₀ w hw
      rw [excisionLoop_polygon M γ c hwi (fun k ↦ (hdep k).le)]
      change LinearMap.range ((excisionGauge M w : Fibre →ₗ[ℝ] (Fin rk → ℂ)) ∘ₗ
        (sf' w₀ w : (Fin rk → ℝ) →ₗ[ℝ] Fibre)) = _
      rw [LinearMap.range_comp, LoopBraneFrame.range_eq M hwi hfr]
  · rintro (k | w₀) (k' | w₁) w hw hw'
    · obtain rfl := loopCapSet_unique M c hw hw'
      exact ⟨LinearMap.id, (LinearMap.comp_id _).symm, by simp⟩
    · obtain ⟨hwi, hdep, hfr⟩ := hiS w₁ w hw'
      have hk1 : c.ρ k < (Rh).endDepth k w := by
        rcases hw with hw | ⟨-, hw⟩
        · exact absurd ⟨k, hw.symm⟩ (hsideS w₁ w hw').2
        · exact hw
      obtain ⟨P₁, P₂, Lf, h₁, h₂, hd₁, hd₂⟩ := loopNeck_pos M γ c hout hin hwi hk1 (hdep k) hfr
      exact loopPos_of_common h₁ h₂ hd₁ hd₂
    · obtain ⟨hwi, hdep, hfr⟩ := hiS w₀ w hw
      have hk1 : c.ρ k' < (Rh).endDepth k' w := by
        rcases hw' with hw' | ⟨-, hw'⟩
        · exact absurd ⟨k', hw'.symm⟩ (hsideS w₀ w hw).2
        · exact hw'
      obtain ⟨P₁, P₂, Lf, h₁, h₂, hd₁, hd₂⟩ := loopNeck_pos M γ c hout hin hwi hk1 (hdep k') hfr
      exact loopPos_of_common h₂ h₁ hd₂ hd₁
    · obtain ⟨hwi, -, hfr⟩ := hiS w₀ w hw
      obtain ⟨hwi', -, hfr'⟩ := hiS w₁ w hw'
      have hii : iS w₀ = iS w₁ := by
        by_contra hne
        exact Set.disjoint_left.1 (DiscBoundaryExpansion.originalSides_separated d₀.val hne) hwi hwi'
      rw [hii] at hfr
      obtain ⟨P, hP, hdet⟩ := LoopBraneFrame.exists_pos M hfr hfr'
      refine ⟨P, ?_, hdet⟩
      change (excisionGauge M w : Fibre →ₗ[ℝ] (Fin rk → ℂ)) ∘ₗ (sf' w₁ w : (Fin rk → ℝ) →ₗ[ℝ] Fibre) =
        ((excisionGauge M w : Fibre →ₗ[ℝ] (Fin rk → ℂ)) ∘ₗ (sf' w₀ w : (Fin rk → ℝ) →ₗ[ℝ] Fibre)) ∘ₗ P
      rw [hP, LinearMap.comp_assoc]

/-- **CD-5: the glued loop of the capped polygon has even Maslov index** (Seidel, Prop. 11.13): the brane orientation
of the polygon sides, carried through the necks by the literal end frames and through the cap arcs by the
orientation-matched cap paths, is a continuous orientation of the loop. -/
theorem excisionLoop_maslov_even {L : ℝ} (γ : SelectedCapPaths M) (c : ExcisionCut M L)
    (hout : OutputBraneCompatible M γ.out) (hin : ∀ j, InputBraneCompatible M j.succ (γ.inp j)) :
    Even (excisionLoop M γ c).maslovIndex := by
  rcases isEmpty_or_nonempty Dt with hD | hD
  · have h0 : Fintype.card Dt = 0 := Fintype.card_eq_zero
    have : IsEmpty (Fin rk) := by
      rw [h0]
      infer_instance
    refine maslovIndex_even_of_orientedCover (α := Unit) (U := fun _ ↦ univ) (f := fun _ _ ↦ 0)
      ⟨fun _ ↦ isOpen_univ, fun _ ↦ ⟨(), trivial⟩, fun _ ↦ continuousOn_const,
        fun _ _ _ v v' _ ↦ Subsingleton.elim v v', fun _ w _ ↦ ?_,
        fun _ _ _ _ _ ↦ ⟨LinearMap.id, by simp, by simp⟩⟩
    ext v
    rw [Subsingleton.elim v 0]
    exact ⟨fun _ ↦ Submodule.zero_mem _, fun _ ↦ Submodule.zero_mem _⟩
  · exact excisionLoop_maslov_even_of_nonempty M γ c hout hin

end JainFirst.Unconditional.Polygon.Caps.Degree
