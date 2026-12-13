module

public import JainFirst.Unconditional.CompactRelativeLevels.Read

/-! Order all retained profiles together. Only extra centres use the fixed
positive cost. All centres share the same subsequence and puncture data. -/

@[expose] public noncomputable section

open Bundle MeasureTheory Filter Function TopologicalSpace Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactRelativeLevels

open CompactHomotopyEquationPassage MovingHomotopyLevels ContinuationCentralEquationPassage
  ContinuationEndWindowPassage Extraction.SmallEnergy EquationPassage

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  ContinuationHomotopySmallEnergy CompactHomotopySmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 240000

open Floer.V4 StripCompactness NativeInterface.V2

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)
local notation "Λ" => HilbertParameters

variable {E : Type} [Fintype E]
local notation "M" => (Dart E → UnitSphere)
local notation "I" => sphereProductModel (Dart E)
local notation "form" => (sphereProductForm (Dart E))

variable {A B : StripData (sphereProductForm (Dart E))}
variable (Qf : CompactContinuationFamily (E := E) A B)
  (Qr : CompactContinuationFamily (E := E) B A) (bf br c : Λ)


variable {T : ℕ → ℝ} {L U : Set (Dart E → UnitSphere)}
  {x y : ℕ → C(ChordInterval,Dart E → UnitSphere)}
local notation "Datum" => (fun t ↦ selectedCompactRelativeData Qf Qr bf br t c)
local notation "Data" => (Datum ∘ T)

/-- The record at a centre includes the coefficient limit even when the
limit equation is autonomous and the original equations vary. -/
def AtCentre (u : ∀ n, ContinuationStrip (Data n) (fun _ ↦ L) (fun _ ↦ U) (x n) (y n)) (d K : ℝ) (σ : ℕ → ℕ) (s : ℕ → ℝ)
    (D' : ContinuationData form) : Prop :=
  CoefficientLimit (Data ∘ σ) s D' ∧
  ∃ Z v, Profile (D := Data) (low := fun _ _ ↦ L) (x := x) (y := y) (U := U)
    u univ d K σ s D' (fun _ ↦ L) Z v

theorem keep_centre {u : ∀ n, ContinuationStrip (Data n) (fun _ ↦ L) (fun _ ↦ U) (x n) (y n)} {d K : ℝ} {σ τ : ℕ → ℕ} {s : ℕ → ℝ}
    {D' : ContinuationData form} (h : AtCentre Qf Qr bf br c (T := T) (x := x) (y := y) (L := L) (U := U) u d K σ s D') (hτ : StrictMono τ) :
    AtCentre Qf Qr bf br c (T := T) (x := x) (y := y) (L := L) (U := U) u d K (σ ∘ τ) (s ∘ τ) D' := by
  obtain ⟨hc,Z,v,hv⟩ := h
  exact ⟨hc.subseq hτ,Z,v,hv.keep hτ⟩

def Additional (u : ∀ n, ContinuationStrip (Data n) (fun _ ↦ L) (fun _ ↦ U) (x n) (y n)) (d K χ : ℝ) (σ : ℕ → ℕ) (s : ℕ → ℝ) : Prop :=
  Pays (D := Data) (low := fun _ _ ↦ L) (high := fun _ _ ↦ U) (x := x) (y := y)
    u χ σ s ∧ ∃ i : Bool, Region (T ∘ σ) s i ∧
    AtCentre Qf Qr bf br c (T := T) (x := x) (y := y) (L := L) (U := U) u d K σ s (ContinuationData.ofStripData (if i then B else A))

variable {J : Type} [Fintype J]

def CompactLevels (u : ∀ n, ContinuationStrip (Data n) (fun _ ↦ L) (fun _ ↦ U) (x n) (y n)) (d K χ : ℝ)
    (a : J → ℕ → ℝ) (H : J → ContinuationData form) : Prop :=
  Ordered a (Additional Qf Qr bf br c (T := T) (x := x) (y := y) (L := L) (U := U) u d K χ)
    (fun i σ ↦ AtCentre Qf Qr bf br c (T := T) (x := x) (y := y) (L := L) (U := U) u d K σ (a i ∘ σ) (H i))
    (mass (D := Data) (low := fun _ _ ↦ L) (x := x) (y := y) (U := U) u) χ K

theorem compact_levels {d K C χ : ℝ} (hd : 0 < d) (hC : 0 ≤ C)
    (hEstimate : AllNecks Qf Qr bf br c L U d C)
    (hP : AllPassages Qf Qr bf br c L U (d/2))
    (hχ : 0 < χ) (hdχ : χ ≤ d/2) (hGap : ∀ i : Bool, LimitGap (if i then B else A) L U univ χ)
    (hT : ∀ n, 0 ≤ T n) (u : ∀ n, ContinuationStrip (Data n) (fun _ ↦ L) (fun _ ↦ U) (x n) (y n)) (hK : ∀ n, (u n).energy ≤ K)
    {a : J → ℕ → ℝ} {H : J → ContinuationData form}
    (ha : ∀ i j, i ≠ j → Tendsto (fun n ↦ |a i n - a j n|) atTop atTop)
    (hCan : ∀ i, Canonical Qf Qr bf br c T (a i) (H i))
    (hSel : Selects T a) :
    CompactLevels Qf Qr bf br c (T := T) (L := L) (U := U) (x := x) (y := y)
      u (d/2) K χ a H := by
  have hp := subprofile Qf Qr bf br c (x := x) (y := y) hP hT u hK
  refine ordered (D := Data) (low := fun _ _ ↦ L) (high := fun _ _ ↦ U)
    (x := x) (y := y) u _ _ hχ hK ha ?_ ?_ (fun _ _ h ↦ h.1) ?_ ?_
  · intro i σ hσ
    obtain ⟨τ,Z,v,hτ,hc,hv⟩ := hp σ (a i ∘ σ) (keep_canonical Qf Qr bf br c (hCan i) hσ)
    exact ⟨τ,hτ,hc,Z,v,hv⟩
  · intro i σ τ _ hτ h
    exact keep_centre Qf Qr bf br c h hτ
  · rintro σ τ _ hτ s ⟨hpay,i,hr,h⟩
    exact ⟨hpay.keep hτ,i,keep_region hr hτ,keep_centre Qf Qr bf br c h hτ⟩
  intro σ hσ s hs b hb hm
  obtain ⟨τ,i,hτ,hr⟩ := hSel σ hσ s hs
  obtain ⟨ρ,Z,v,hρ,hc,hv⟩ := hp (σ ∘ τ) (s ∘ τ) (autonomous_region Qf Qr bf br c hr)
  let μ := σ ∘ τ ∘ ρ
  let t := s ∘ τ ∘ ρ
  refine ⟨τ ∘ ρ,hτ.comp hρ,?_,i,keep_region hr hρ,hc,Z,v,hv⟩
  exact varying_pay (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
    (D := Data ∘ μ) (low := fun _ _ ↦ L) (U := U) (x := x ∘ μ) (y := y ∘ μ)
    (P := if i then B else A) (v := v) (Z := Z)
    (sphereProductInclusion_isometry (Dart E))
    ((sphereProductInclusion_contMDiff (Dart E)).of_le (by simp))
    (fun n ↦ u (μ n)) t hc hd hC (fun n ↦ hK (μ n))
    (fun n {z r} hz h₀ h₁ h ↦ hEstimate (T (μ n)) (hT (μ n)) z r h₀ h₁ (u (μ n)) hz h)
    hv hdχ (hGap i) hb ((hτ.comp hρ).tendsto_atTop.eventually hm)

end JainFirst.Unconditional.CompactRelativeLevels
