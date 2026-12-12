module

public import JainFirst.Unconditional.FixedContinuationFiniteness.Isolation
import all JainFirst.Floer.ContinuationCore

/-! Sequential compactness into isolated zeros of the same original equation implies finiteness of the fixed-parameter count. No topology on the auxiliary index witnesses is needed. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationFiniteness

open JainFirst.Floer
open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width

open JainFirst.Analysis JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationLocalFullness
  JainFirst.Pairwise.NativeSelectedContinuationRegularity

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
  {lower upper : ChordInterval → Set M}
  {input output : C(ChordInterval, M)}

  {a : HilbertParameters}

local notation "Sol" i:max o:max => ContinuationStrip (family.data a) lower upper i o

def Isolated {i o : C(ChordInterval, M)} (v : Sol i o) : Prop :=
  IsOpen ({⟨v.map,v,rfl⟩} : Set (NativeFibre family a lower upper i o))

theorem equal_eventually {i o : C(ChordInterval, M)} (v : Sol i o) (hi : i = input)
    (ho : o = output) (his : Isolated (family := family) (a := a) v)
    (u : ℕ → Sol input output) (ht : Tendsto (fun n ↦ (u n).map) atTop (𝓝 v.map)) :
    ∀ᶠ n in atTop, (u n).map = v.map := by
  subst i o
  let z : NativeFibre family a lower upper input output := ⟨v.map,v,rfl⟩
  let f : ℕ → NativeFibre family a lower upper input output := fun n ↦ ⟨(u n).map,u n,rfl⟩
  have h : Tendsto f atTop (𝓝 z) := tendsto_subtype_rng.mpr ht
  change IsOpen ({z} : Set (NativeFibre family a lower upper input output)) at his
  filter_upwards [h.eventually (his.mem_nhds (mem_singleton z))] with n hn
  exact congrArg Subtype.val (show f n = z from hn)

theorem finite_from_extraction (P : Sol input output → Prop)
    (h : ∀ u : ℕ → Sol input output, (∀ n, P (u n)) →
      ∃ (σ : ℕ → ℕ) (m : C(Square, M)), StrictMono σ ∧
        ∀ᶠ n in atTop, (u (σ n)).map = m) : Finite {v // P v} := by
  by_contra hf
  let _ : Infinite {v // P v} := ⟨hf⟩
  let f : ℕ ↪ {v // P v} := Infinite.natEmbedding _
  obtain ⟨σ,m,hσ,he⟩ := h (fun n ↦ (f n).val) (fun n ↦ (f n).property)
  obtain ⟨i,hi⟩ := he.exists
  obtain ⟨j,hj,hij⟩ := (he.and (eventually_gt_atTop i)).exists
  have hinj : Injective (fun w : Sol input output ↦ w.map) := by
    intro w w' heq
    cases w
    cases w'
    congr
  exact hij.ne (hσ.injective (f.injective (Subtype.ext (hinj (hi.trans hj.symm)))))

end JainFirst.Unconditional.FixedContinuationFiniteness
