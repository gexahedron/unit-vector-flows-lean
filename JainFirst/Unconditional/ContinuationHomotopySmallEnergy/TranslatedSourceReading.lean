module

public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedMeasure
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedSmoothFamily

/-!
# Exact source readings and recentering within cylindrical collars

These are identities for the supplied data and boundary labels.  They
allow a local native strip window to be moved into a fixed source interval
without changing its equation, mass, or boundary. The collar argument uses
literal equality with the same autonomous datum on both source windows.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationHomotopySmallEnergy

open JainFirst.Floer JainFirst.Pairwise.NativeRelativeContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "R2" => ℝ × ℝ

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- Exact data and lower-label identities on one translated local ball. -/
structure SourceReading (D₀ D₁ : ContinuationData form) (L₀ L₁ : ℝ → Set M)
    (z₀ z₁ : R2) (a r : ℝ) : Prop where
  centre : z₁+(a,0) = z₀
  datum : ∀ q ∈ ball z₁ r, AgreesAt D₀ D₁ (q+(a,0)) q
  lower : ∀ q ∈ ball z₁ r, L₀ (q.1+a) = L₁ q.1

theorem sourceShift_mem_ball {z z' q : R2} {a r : ℝ}
    (hc : z'+(a,0) = z) (hq : q ∈ ball z' r) : q+(a,0) ∈ ball z r := by
  rw [← hc]
  simpa only [mem_ball,dist_add_right] using hq

theorem SourceReading.closedStrip {D₀ D₁ : ContinuationData form}
    {L₀ L₁ : ℝ → Set M} {z₀ z₁ : R2} {a r : ℝ}
    (h : SourceReading D₀ D₁ L₀ L₁ z₀ z₁ a r) (hz : z₀ ∈ closedStrip) :
    z₁ ∈ closedStrip := by
  rw [← h.centre] at hz
  simpa only [closedStrip,mem_ofPred_eq,Prod.snd_add,add_zero] using hz

theorem SourceReading.refl (D : ContinuationData form) (L : ℝ → Set M)
    (z : R2) (r : ℝ) : SourceReading D D L L z z 0 r := by
  refine ⟨by simp,fun q _ ↦ ?_,fun q _ ↦ by simp⟩
  simpa only [Prod.mk_zero_zero,add_zero] using AgreesAt.refl D q

/-- Composition retains both actual source shifts and both original labels. -/
theorem SourceReading.trans {D₀ D₁ D₂ : ContinuationData form}
    {L₀ L₁ L₂ : ℝ → Set M} {z₀ z₁ z₂ : R2} {a b r : ℝ}
    (h₀ : SourceReading D₀ D₁ L₀ L₁ z₀ z₁ a r)
    (h₁ : SourceReading D₁ D₂ L₁ L₂ z₁ z₂ b r) :
    SourceReading D₀ D₂ L₀ L₂ z₀ z₂ (b+a) r := by
  have hadd (q : R2) : q+(b+a,0) = (q+(b,0))+(a,0) := by
    ext <;> simp [add_assoc]
  refine ⟨?_,?_,?_⟩
  · rw [hadd,h₁.centre,h₀.centre]
  · intro q hq
    rw [hadd]
    exact (h₀.datum _ (sourceShift_mem_ball h₁.centre hq)).trans (h₁.datum q hq)
  · intro q hq
    have h := (h₀.lower _ (sourceShift_mem_ball h₁.centre hq)).trans (h₁.lower q hq)
    simpa only [Prod.fst_add,add_assoc] using h

/-- A fixed source patch is an exact reading of the same frozen family. -/
theorem sourceShiftSmoothFamily_reading (F : SmoothFamily form) (L : ℝ → Set M)
    (a k : ℝ) (z : R2) (r : ℝ) :
    SourceReading (F.data a) ((sourceShiftSmoothFamily F k).data a)
      L (fun s ↦ L (s+k)) z (z-(k,0)) k r := by
  refine ⟨sub_add_cancel _ _,?_,fun _ _ ↦ rfl⟩
  intro q _
  have h := (sourceShiftSmoothFamily_agrees F k a q).symm
  rw [show q+(k,0) = (q.1+k,q.2) by ext <;> simp]
  exact h

private theorem source_longitudinal_distance_lt {z q : R2} {r : ℝ}
    (hq : q ∈ ball z r) : |q.1-z.1| < r := by
  have h := mem_ball.1 hq
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff] at h
  exact h.1

/-- A local source window in either cylindrical collar can be recentered
at the collar's fixed endpoint. All other windows are retained literally. -/
theorem exists_collar_source_reading
    (D : ContinuationData form) (L : ℝ → Set M)
    (Pminus Pplus : StripData form) (Lminus Lplus : Set M)
    (lo hi : ℝ) (hlohi : lo ≤ hi)
    (hNeg : D.ExactOnStripData Pminus (Iic lo))
    (hPos : D.ExactOnStripData Pplus (Ici hi))
    (hLNeg : ∀ s ≤ lo, L s = Lminus)
    (hLPos : ∀ s, hi ≤ s → L s = Lplus)
    (z : R2) {r : ℝ} (hr : r ≤ 1/4) :
    ∃ (z' : R2) (a : ℝ), z'.1 ∈ Icc (lo-1/4) (hi+1/4) ∧
      SourceReading D D L L z z' a r := by
  by_cases hn : z.1 < lo-1/4
  · let z' : R2 := (lo-1/4,z.2)
    let a : ℝ := z.1-(lo-1/4)
    have ha : a ≤ 0 := by dsimp [a]; linarith
    have hqlo (q : R2) (hq : q ∈ ball z' r) : q.1 ≤ lo := by
      have h := (abs_lt.1 (source_longitudinal_distance_lt hq)).2
      dsimp [z'] at h
      linarith
    refine ⟨z',a,⟨le_rfl,by dsimp [z']; linarith⟩,?_,?_,?_⟩
    · ext <;> dsimp [z',a] <;> ring
    · intro q hq
      have h0 := hqlo q hq
      have h1 : q.1+a ≤ lo := by linarith
      rw [show q+(a,0) = (q.1+a,q.2) by ext <;> simp]
      constructor
      · intro x
        exact (hNeg.hamiltonian _ h1 q.2 x).trans (hNeg.hamiltonian _ h0 q.2 x).symm
      · intro x
        exact (hNeg.complexStructure _ h1 q.2 x).trans (hNeg.complexStructure _ h0 q.2 x).symm
    · intro q hq
      exact (hLNeg _ (by have h := hqlo q hq; linarith)).trans (hLNeg _ (hqlo q hq)).symm
  by_cases hp : hi+1/4 < z.1
  · let z' : R2 := (hi+1/4,z.2)
    let a : ℝ := z.1-(hi+1/4)
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have hqhi (q : R2) (hq : q ∈ ball z' r) : hi ≤ q.1 := by
      have h := (abs_lt.1 (source_longitudinal_distance_lt hq)).1
      dsimp [z'] at h
      linarith
    refine ⟨z',a,⟨by dsimp [z']; linarith,le_rfl⟩,?_,?_,?_⟩
    · ext <;> dsimp [z',a] <;> ring
    · intro q hq
      have h0 := hqhi q hq
      have h1 : hi ≤ q.1+a := by linarith
      rw [show q+(a,0) = (q.1+a,q.2) by ext <;> simp]
      constructor
      · intro x
        exact (hPos.hamiltonian _ h1 q.2 x).trans (hPos.hamiltonian _ h0 q.2 x).symm
      · intro x
        exact (hPos.complexStructure _ h1 q.2 x).trans (hPos.complexStructure _ h0 q.2 x).symm
    · intro q hq
      exact (hLPos _ (by have h := hqhi q hq; linarith)).trans (hLPos _ (hqhi q hq)).symm
  · refine ⟨z,0,⟨by linarith,by linarith⟩,SourceReading.refl D L z r⟩

end JainFirst.Unconditional.ContinuationHomotopySmallEnergy
