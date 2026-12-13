module

public import JainFirst.Unconditional.MovingCompositionCoverage.Mass
public import JainFirst.Unconditional.MovingHomotopyLevels.Maximal

/-! The two prescribed windows already exhaust the energy. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal BigOperators Manifold ContDiff Topology

namespace JainFirst.Unconditional.MovingCompositionCoverage

open JainFirst.Unconditional.MovingEndInverse JainFirst.Unconditional.MovingHomotopyLevels

open JainFirst.Floer JainFirst.Unconditional.Extraction.SmallEnergy
open JainFirst.Unconditional.ContinuationCentralEquationPassage

set_option autoImplicit false

local notation "R2" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {D : ℕ → ContinuationData form} {lower upper : ℕ → ChordInterval → Set M}
  {input output : ℕ → C(ChordInterval, M)}


variable {U : Set M} {x y : C(ChordInterval,M)}

def two_centres (a : Bool → ℕ → ℝ) : Extra a (fun _ _ ↦ False) 0 :=
  ⟨id,strictMono_id,Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩

def two_index : Bool ≃ Bool ⊕ Fin 0 where
  toFun := Sum.inl
  invFun := Sum.elim id Fin.elim0
  left_inv := fun _ ↦ rfl
  right_inv := by
    rintro (i|i)
    · rfl
    · exact Fin.elim0 i

theorem two_exhaust
    (u : ∀ n, ContinuationStrip (D n) (lower n) (fun _ ↦ U) x y)
    (a : Bool → ℕ → ℝ)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |a i n - a j n|) atTop atTop)
    {e : Bool → R2 → ℝ}
    (hi : ∀ i, IntegrableOn (e i) closedStrip)
    (hlim : ∀ i, ∀ q ∈ openStrip,
      Tendsto (fun n ↦ continuationDensity (D n) (u n).map (q + (a i n,0))) atTop (𝓝 (e i q)))
    (hEnergy : Tendsto (fun n ↦ (u n).energy) atTop
      (𝓝 ((∫ q in closedStrip, e false q) + (∫ q in closedStrip, e true q)))) :
    Exhausts (mass (D := D) (low := lower) (x := fun _ ↦ x) (y := fun _ ↦ y) u)
      (two_centres a) := by
  intro ε hε
  by_contra hb
  push Not at hb
  obtain ⟨φ,hφ,hp⟩ := extraction_forall_of_frequently
    fun n : ℕ ↦ hb ((n : ℝ) + 1) (by positivity)
  choose b hf hd using hp
  have far (i : Bool) : Tendsto (fun n ↦ |b n - a i (φ n)|) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    exact (le_add_of_nonneg_right zero_le_one).trans (hf n (.inl i))
  have hz := no_residual_mass (D := D ∘ φ) (lower := lower ∘ φ)
    (upper := fun _ _ ↦ U) (input := fun _ ↦ x) (output := fun _ ↦ y)
    (fun n ↦ u (φ n)) (fun i ↦ a i ∘ φ)
    (fun i j h ↦ (hsep i j h).comp hφ.tendsto_atTop) hi
    (fun i q h ↦ (hlim i q h).comp hφ.tendsto_atTop)
    (hEnergy.comp hφ.tendsto_atTop) b far hε
  obtain ⟨n,hn⟩ := hz.exists
  exact hn.not_ge (hd n)

end JainFirst.Unconditional.MovingCompositionCoverage
