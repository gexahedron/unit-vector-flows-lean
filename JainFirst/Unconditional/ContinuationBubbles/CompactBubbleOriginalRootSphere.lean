module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestRootLevelOuterRaySelected
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestRootLevelOuterRayShape
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorMaximalGap
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOriginalRootSphereRays

/-! The real compact plane chart, at an interior original concentration
site, reads its filled-level ray on an exact shrinking outer cut.
If the radial interval is an actual empty band, maximality identifies
the original sphere mark with the original filled level. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ : ℝ} {N₀ N nLevels : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

theorem compact_original_interior_sphere_root_match_of_empty_gap
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (inner : Fin N) (hDom : P.domain inner = univ)
    (hRoot : ¬ ∃ j, NativeAffineParent P.center P.scale P.attachment inner j)
    (hpI : p (Q.root inner) ∈ openStrip)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {δ : ℝ} {Z : Finset R2} {v w : R2 → X}
    (hWin : NativeSelectedBubbleWindows u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) δ univ Z v)
    (hpZ : p (Q.root inner) ∈ Z)
    (hFilled : NativePunctureRemovalOutcome (D' (Q.root inner)) (fun _ ↦ L₀) (fun _ ↦ L₁) univ Z v w)
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B) :
    ∃ (τ : ℕ → ℕ) (ρ : ℕ → ℝ), StrictMono τ ∧ (∀ n,0 < ρ n) ∧
      Tendsto ρ atTop (𝓝 0) ∧
      let ε := actualPackedBoundaryWidth (P.scale inner) ∘ τ
      let s := a (level (Q.root inner)) ∘ R.select ∘ τ
      let c (n : ℕ) := P.center inner (τ n) - (s n : ℂ)
      RadialBelow ε ρ ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ τ) s n
        (L (c n+((ρ n*t:ℝ):ℂ)))) atTop (𝓝 (w (p (Q.root inner))))) ∧
      (∃ (child : ℝ → X) (R₀ : ℝ),
        Tendsto child atTop (𝓝 (Q.terminal inner).payload.attachmentValue) ∧
        ∀ t ≥ R₀, Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ τ) s n
          (L (c n+((ε n*t:ℝ):ℂ)))) atTop (𝓝 (child t))) ∧
      ((∀ d : ℕ → ℝ, (∀ᶠ n in atTop,d n ≠ 0) → RadialBelow ε d → RadialBelow d ρ →
        ∀ j, RadialBelow (nativeRadialDistance (fun i ↦ P.center i ∘ τ) inner j (fun _ ↦ 0)) d ∨
          RadialBelow d (nativeRadialDistance (fun i ↦ P.center i ∘ τ) inner j (fun _ ↦ 0))) →
        (Q.terminal inner).payload.attachmentValue = w (p (Q.root inner))) := by
  let root := Q.root inner
  let P0 := p root
  let s := a (level root) ∘ R.select
  let c (n : ℕ) := P.center inner n-(s n:ℂ)
  let ε := actualPackedBoundaryWidth (P.scale inner)
  have hc : Tendsto c atTop (𝓝 (LInv P0)) := (oldActual.shapes.anchors.anchor inner).1
  have hε₀ : Tendsto ε atTop (𝓝 0) := actual_packed_width_tendsto_zero
    (oldActual.shapes.anchors.anchor inner).2 (P.scale_nonzero inner)
  have hε (n : ℕ) : 0 < ε n := actual_packed_width_pos _ _
  have hO : IsOpen OpenC := isOpen_Ioo.preimage Complex.continuous_im
  have hpO : LInv P0 ∈ OpenC := by
    change (LInv P0).im ∈ Ioo (0:ℝ) 1
    have him := congrArg Prod.snd (Complex.equivRealProdCLM.apply_symm_apply P0)
    rw [show (LInv P0).im = P0.2 from him]
    exact hpI
  have hcS : ∀ᶠ n in atTop, c n ∈ complexStrip :=
    (oldActual.shapes.shape inner).eventually_local_center_in_strip s (P.scale_nonzero inner)
  obtain ⟨ν,k,hν,_,hk,hSign⟩ := exists_common_native_plane_scale_orientation P.strict P.scale P.scale_nonzero
  obtain ⟨ξ,ρ,hξ,_,hρ,hρ₀,_,_,_,hRat,_,_,hOut⟩ :=
    (hWin.refine hν).exists_filled_root_level_outer_neck_ray hFilled hpZ none
      (fun _ h ↦ by cases h) (hc.comp hν.tendsto_atTop)
      (hν.tendsto_atTop.eventually hcS) (fun _ : Unit ↦ ε ∘ ν) (fun _ ↦ hε₀.comp hν.tendsto_atTop)
  let τ := ν ∘ ξ
  have hτ : StrictMono τ := hν.comp hξ
  have hT := hτ.tendsto_atTop
  have hWidth' : RadialBelow (ε ∘ τ) ρ := by
    have hh := hRat ()
    exact hh.congr fun n ↦ by
      change |ε (τ n)| / ρ n = ε (τ n) / ρ n
      rw [abs_of_pos (hε (τ n))]
  let Pτ := P.refineOriginal τ hτ
  let Qτ := Q.refineOriginal τ hτ
  let Rτ := R.refineOriginal τ hτ
  have hRoot' : ¬ ∃ j, NativeAffineParent Pτ.center Pτ.scale Pτ.attachment inner j := by
    rintro ⟨j,hj⟩
    exact hRoot ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hτ hj⟩
  have hClear : ∀ᶠ n in atTop, ball (c (τ n)) (ρ n) ⊆ OpenC := by
    obtain ⟨r,hr,hBr⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hpO)
    filter_upwards [(hc.comp hT).eventually (ball_mem_nhds _ (half_pos hr)),
      hρ₀.eventually (Iio_mem_nhds (half_pos hr))] with n hn hrn
    intro z hz
    apply hBr
    have hz' := mem_ball.1 hz
    have hn' : dist (c (τ n)) (LInv P0) < r / 2 := mem_ball.1 hn
    have hρlt : ρ n < r / 2 := hrn
    exact mem_ball.2 ((dist_triangle z (c (τ n)) _).trans_lt (by linarith only [hz',hn',hρlt]))
  have hSign' : ∀ᶠ n in atTop, |P.scale inner (τ n)| = k inner * P.scale inner (τ n) :=
    hξ.tendsto_atTop.eventually (hSign inner)
  have hMap := (oldActual.maps inner).refine hτ
  obtain ⟨hChild,R₀,hIn⟩ := packed_interior_child_abs_ray_of_actual_domain
    (Q.terminal inner) hDom hMap (hT.eventually (P.scale_nonzero inner)) (s ∘ τ) (hk inner) hSign'
  have hOut' (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ τ) (s ∘ τ) n
        (L (c (τ n)+((ρ n*t:ℝ):ℂ)))) atTop (𝓝 (w P0)) := by
    simpa only [Function.comp_def,τ,s,P0,root,compactRootLocalAnchor,Option.getD_none,
      Bool.false_eq_true,ite_false,selectedBubbleWindowMap_eq] using hOut t ht
  refine ⟨τ,ρ,hτ,hρ,hρ₀,hWidth',hOut',⟨_,R₀,hChild,hIn⟩,?_⟩
  intro hGap
  have hLower : ∀ᶠ n in atTop, max |P.scale inner (τ n)| (0:ℝ) ≤ 1 * ε (τ n) := by
    filter_upwards [hT.eventually (P.scale_nonzero inner)] with n hn
    simp [ε,actualPackedBoundaryWidth,hn,abs_nonneg]
  have hEq := compact_actual_maximal_interior_empty_gap_marks_equal g Qτ Rτ hMax
    (oldActual.refineOriginal hτ) hCut hNeg hPos inner
    (fun n ↦ hε (τ n)) hρ (hε₀.comp hT) hρ₀ hWidth'
    (floor := fun _ ↦ 0) (fun _ ↦ le_rfl) hLower (Or.inl hRoot') hGap
    hClear (hT.eventually hData) (hT.eventually hB)
    (parent := fun _ ↦ w P0) tendsto_const_nhds hChild
    (rParent := 1) (rChild := R₀) one_pos
    (fun t ht ↦ hOut' t ⟨ht.1,ht.2.le⟩) hIn
  exact hEq.symm

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_original_interior_sphere_root_match_of_empty_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_original_interior_sphere_root_match_of_empty_gap
