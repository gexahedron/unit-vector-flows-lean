module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOriginalRootSphere
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorPhysicalChain

/-! The original interior sphere root is attached to the original
filled compact level through the entire finite occupied radial layout.
Old paid cores are handled by the actual maximal packing's native
chain, not by asserting small mass on a contaminated annulus. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable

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

theorem compact_original_shrinking_interior_ball_eventually_clear
    {q : R2} (hq : q ∈ openStrip)
    {c : ℕ → ℂ} {ρ : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 (LInv q)))
    (hρ : Tendsto ρ atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ball (c n) (ρ n) ⊆ OpenC := by
  have hO : IsOpen OpenC := isOpen_Ioo.preimage Complex.continuous_im
  have hqO : LInv q ∈ OpenC := by
    change (LInv q).im ∈ Ioo (0 : ℝ) 1
    rw [show (LInv q).im = q.2 from congrArg Prod.snd (Complex.equivRealProdCLM.apply_symm_apply q)]
    exact hq
  obtain ⟨r,hr,hBr⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hqO)
  filter_upwards [hc.eventually (ball_mem_nhds _ (half_pos hr)),hρ.eventually (Iio_mem_nhds (half_pos hr))]
    with n hn hR
  intro z hz
  have hC : dist (c n) (LInv q) < r/2 := mem_ball.1 hn
  have hZ : dist z (c n) < ρ n := mem_ball.1 hz
  have hR' : ρ n < r / 2 := hR
  exact hBr (mem_ball.2 ((dist_triangle z (c n) _).trans_lt (by linarith only [hC,hZ,hR'])))

theorem compact_original_interior_sphere_root_physical_neck_chain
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
    ∃ sel : ℕ → ℕ, StrictMono sel ∧ StrictMono (P.subsequence ∘ sel) ∧
      Nonempty (PhysicalNeckBandChain u (P.subsequence ∘ sel)
        (Q.terminal inner).payload.attachmentValue (w (p (Q.root inner)))) := by
  obtain ⟨τ,ρ,hτ,hρ,hρ₀,hWidth,hOut,⟨child,R₀,hChild,hIn⟩,_⟩ :=
    compact_original_interior_sphere_root_match_of_empty_gap g Q R hMax oldActual hCut hNeg hPos
      inner hDom hRoot hpI hData hWin hpZ hFilled hB
  let Pτ := P.refineOriginal τ hτ
  let Qτ := Q.refineOriginal τ hτ
  let Rτ := R.refineOriginal τ hτ
  let s := a (level (Q.root inner)) ∘ R.select ∘ τ
  let c (n : ℕ) := P.center inner (τ n)-(s n:ℂ)
  have hc : Tendsto c atTop (𝓝 (LInv (p (Q.root inner)))) :=
    (oldActual.shapes.anchors.anchor inner).1.comp hτ.tendsto_atTop
  have hClear := compact_original_shrinking_interior_ball_eventually_clear hpI hc hρ₀
  have hNZ := hτ.tendsto_atTop.eventually (P.scale_nonzero inner)
  have hWidth' : RadialBelow (fun n ↦ |Pτ.scale inner n|) ρ := by
    refine hWidth.congr' ?_
    filter_upwards [hNZ] with n hn
    simp only [Function.comp_apply,actualPackedBoundaryWidth,ite_eq_right hn,Pτ,PhysicalAffinePacking.refineOriginal]
  have hRoot' : ¬ ∃ j, NativeAffineParent Pτ.center Pτ.scale Pτ.attachment inner j := by
    rintro ⟨j,hj⟩
    exact hRoot ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hτ hj⟩
  have hIn' (t : ℝ) (ht : R₀ ≤ t) :
      Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ τ) s n
        (L (c n+((|P.scale inner (τ n)| * t:ℝ):ℂ)))) atTop (𝓝 (child t)) := by
    refine (hIn t ht).congr' ?_
    filter_upwards [hNZ] with n hn
    simp only [Function.comp_apply,actualPackedBoundaryWidth,ite_eq_right hn,c,s]
  obtain ⟨κ,hκ,_,hChain⟩ := compact_actual_maximal_interior_physical_neck_chain g Qτ Rτ hMax
    (oldActual.refineOriginal hτ) hCut hNeg hPos inner (Eventually.of_forall hρ) hρ₀ hWidth'
    (Or.inl hRoot') hClear (hτ.tendsto_atTop.eventually hData) (hτ.tendsto_atTop.eventually hB)
    (parent := fun _ ↦ w (p (Q.root inner))) tendsto_const_nhds hChild
    (rParent := 1) (rChild := R₀) one_pos (fun t ht ↦ hOut t ⟨ht.1,ht.2.le⟩) hIn'
  exact ⟨τ ∘ κ,hτ.comp hκ,P.strict.comp (hτ.comp hκ),hChain⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_original_shrinking_interior_ball_eventually_clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_original_shrinking_interior_ball_eventually_clear

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_original_interior_sphere_root_physical_neck_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_original_interior_sphere_root_physical_neck_chain
