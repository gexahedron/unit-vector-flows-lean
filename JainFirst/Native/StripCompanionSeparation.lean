module

public import JainFirst.Native.StripPerturbationWindow
public import JainFirst.Floer.StripParameterTopology
public import Mathlib.Topology.Baire.Lemmas

/-!
# Simultaneous separation from finitely many strip companions

Bounded same-time avoidance and avoidance of the two ends imply dense
avoidance of every compactified companion slice. The conclusion is open
because each complete time-target trace is compact. This separates the
elementary Baire argument from the analytic two-solution avoidance lemma.
-/

public noncomputable section

open Function Set TauCeti
open scoped Topology

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [T2Space M]

/-- Avoidance of one bounded longitudinal window is open. -/
theorem isOpen_no_boundedSlice_partner
    (u v : C(ChordInterval × ChordInterval, M))
    (z : X → ChordInterval × ChordInterval) (hz : Continuous z) (n : ℕ) :
    IsOpen {x : X | ∀ s ∈ Icc (-(n : ℝ)) (n : ℝ),
      u (z x) ≠ v (stripParameter s, (z x).2)} := by
  let f : ℝ × ChordInterval → ℝ × M :=
    fun p ↦ ((p.2 : ℝ), v (stripParameter p.1, p.2))
  have hf : Continuous f :=
    (continuous_subtype_val.comp continuous_snd).prodMk
      (v.continuous.comp
        ((continuous_stripParameter.comp continuous_fst).prodMk continuous_snd))
  let K := f '' (Icc (-(n : ℝ)) (n : ℝ) ×ˢ (univ : Set ChordInterval))
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_univ).image hf
  have hpre := hK.isClosed.isOpen_compl.preimage
    ((continuous_subtype_val.comp (continuous_snd.comp hz)).prodMk
      (u.continuous.comp hz))
  convert hpre using 1
  ext x
  change (∀ s ∈ Icc (-(n : ℝ)) (n : ℝ),
    u (z x) ≠ v (stripParameter s, (z x).2)) ↔
      ¬ (((z x).2 : ℝ), u (z x)) ∈ K
  constructor
  · intro h
    rintro ⟨⟨s, t⟩, ⟨hs, -⟩, heq⟩
    have ht : t = (z x).2 := Subtype.ext (congrArg Prod.fst heq)
    subst t
    exact h s hs (congrArg Prod.snd heq).symm
  · intro h s hs heq
    apply h
    exact ⟨(s, (z x).2), ⟨hs, mem_univ _⟩, Prod.ext rfl heq.symm⟩

/-- For finitely many companions, bounded same-time avoidance and endpoint
avoidance give an open dense set avoiding all complete compactified slices.
The density hypotheses are the analytic input; no end-decay rate is required. -/
theorem isOpen_dense_no_compactSlice_companions
    [BaireSpace X] {ι : Type*} [Fintype ι]
    (u : C(ChordInterval × ChordInterval, M))
    (v : ι → C(ChordInterval × ChordInterval, M))
    (z : X → ChordInterval × ChordInterval) (hz : Continuous z)
    (hWindow : ∀ i n, Dense {x : X | ∀ s ∈ Icc (-(n : ℝ)) (n : ℝ),
      u (z x) ≠ v i (stripParameter s, (z x).2)})
    (hEnds : ∀ i (b : Bool), Dense {x : X |
      u (z x) ≠ v i ((if b then chordFinish else chordStart), (z x).2)}) :
    IsOpen {x : X | ∀ i (s : ChordInterval), u (z x) ≠ v i (s, (z x).2)} ∧
      Dense {x : X | ∀ i (s : ChordInterval), u (z x) ≠ v i (s, (z x).2)} := by
  let B (i : ι) (n : ℕ) : Set X := {x | ∀ s ∈ Icc (-(n : ℝ)) (n : ℝ),
    u (z x) ≠ v i (stripParameter s, (z x).2)}
  let E (i : ι) (b : Bool) : Set X := {x |
    u (z x) ≠ v i ((if b then chordFinish else chordStart), (z x).2)}
  let A : (ι × ℕ) ⊕ (ι × Bool) → Set X :=
    Sum.elim (fun p ↦ B p.1 p.2) (fun p ↦ E p.1 p.2)
  have hAopen : ∀ k, IsOpen (A k) := by
    rintro (⟨i, n⟩ | ⟨i, b⟩)
    · exact isOpen_no_boundedSlice_partner u (v i) z hz n
    · exact isOpen_ne_fun (u.continuous.comp hz)
        ((v i).continuous.comp (continuous_const.prodMk (continuous_snd.comp hz)))
  have hAdense : ∀ k, Dense (A k) := by
    rintro (⟨i, n⟩ | ⟨i, b⟩)
    · exact hWindow i n
    · exact hEnds i b
  have hDense := dense_iInter_of_isOpen hAopen hAdense
  constructor
  · have h := isOpen_iInter_of_finite (fun i ↦
      (isOpen_no_compactSlice_partner u (v i)).preimage hz)
    convert h using 1
    ext x
    simp only [mem_iInter, mem_preimage, mem_ofPred_eq]
  · apply hDense.mono
    intro x hx i
    apply compactSlice_avoided_of_finite_and_ends (v i) (z x).2 (u (z x))
    · intro s
      obtain ⟨n, hn⟩ := exists_nat_gt |s|
      exact (mem_iInter.mp hx (Sum.inl (i, n))) s (abs_le.mp hn.le)
    · exact mem_iInter.mp hx (Sum.inr (i, false))
    · exact mem_iInter.mp hx (Sum.inr (i, true))

end JainFirst.Floer
