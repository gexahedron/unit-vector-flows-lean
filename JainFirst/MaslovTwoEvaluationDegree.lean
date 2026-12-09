module

public import JainFirst.EvaluationCobordism
public import JainFirst.Floer.DiscPotential
public import TauCeti.Geometry.Manifold.RegularValue.Fibre
public import TauCeti.Geometry.Manifold.Sard.EqualDimension
public import TauCeti.Geometry.Manifold.RegularValue.Open

/-!
# Regular evaluation fibres and independence along a path

These statements concern the actual one-marked quotient `DiscModuli` and its evaluation
fibres, not an independently chosen count table. A compact smooth atlas of the expected
dimension gives an open dense set of regular evaluation points and finite fibres there.

The constrained path consists of pairs `(t, u)` with `u` in the evaluation fibre at time `t`.
If this actual space has a smooth one-dimensional atlas with smooth time projection, regular
endpoint times, and compact solution band, its two evaluation counts agree in `ZMod 2`.
The regular-band theorem constructs the boundary and proves its parity; parity and finiteness
are not assumed. The point may move along the path, so this also covers independence of the
regular evaluation point.

Constructing these atlases from nonlinear disc charts and proving compactness in their
topology remain geometric obligations. No topology or atlas on disc moduli is installed here.
-/

public noncomputable section

open Function Module Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {L : Set M}

section RegularFibre

variable {V H₀ W H₁ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ V H₀}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ W H₁}
  {J : SmoothAlmostComplexStructure I M} {B : DiscClass L}
  [TopologicalSpace (DiscModuli J 1 B)] [ChartedSpace H₀ (DiscModuli J 1 B)]
  [CompactSpace (DiscModuli J 1 B)] [ChartedSpace H₁ L] [T2Space L]

/-- The regular fibre of the actual one-marked evaluation map is finite if its moduli
space is compact and the source and target models have equal finite dimension. -/
theorem finite_discEvaluationFiber_of_regular {p : L}
    (hdim : finrank ℝ V = finrank ℝ W)
    (heval : Continuous (DiscModuli.eval (J := J) (B := B) (0 : Fin 1)))
    (hp : IsRegularValue I₀ I₁ (DiscModuli.eval (J := J) (B := B) (0 : Fin 1)) p) :
    Finite (DiscEvaluationFiber J B p) :=
  (hp.finite_preimage hdim heval).to_subtype

variable [IsManifold I₀ 1 (DiscModuli J 1 B)] [IsManifold I₁ 1 L]

/-- A compact `C¹` one-marked moduli space of the expected dimension has an open dense set
of regular evaluation points with finite actual evaluation fibres. -/
theorem open_dense_regular_discEvaluation
    (hdim : finrank ℝ V = finrank ℝ W)
    (heval : ContMDiff I₀ I₁ 1 (DiscModuli.eval (J := J) (B := B) (0 : Fin 1))) :
    IsOpen {p : L | IsRegularValue I₀ I₁ (DiscModuli.eval (J := J) (B := B) (0 : Fin 1)) p} ∧
      Dense {p : L | IsRegularValue I₀ I₁ (DiscModuli.eval (J := J) (B := B) (0 : Fin 1)) p ∧
        Finite (DiscEvaluationFiber J B p)} := by
  refine ⟨isOpen_setOf_isRegularValue_of_isClosedMap heval le_rfl
    heval.continuous.isClosedMap, ?_⟩
  apply (dense_isRegularValue hdim (heval.mdifferentiable one_ne_zero)).mono
  intro p hp
  exact ⟨hp, finite_discEvaluationFiber_of_regular hdim heval.continuous hp⟩

end RegularFibre

section CommonRegularValues

variable {ι V H₀ W H₁ : Type} [Countable ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ V H₀}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ W H₁}
  {J : SmoothAlmostComplexStructure I M} (B : ι → DiscClass L)
  [∀ i, TopologicalSpace (DiscModuli J 1 (B i))]
  [∀ i, ChartedSpace H₀ (DiscModuli J 1 (B i))]
  [∀ i, CompactSpace (DiscModuli J 1 (B i))]
  [∀ i, IsManifold I₀ 1 (DiscModuli J 1 (B i))]
  [ChartedSpace H₁ L] [T2Space L] [IsManifold I₁ 1 L] [BaireSpace L]

/-- Countably many compact one-marked moduli spaces of the expected dimension have a
dense set of common regular evaluation points. Every classwise evaluation fibre there is
finite. In particular this permits one point for the three triangle classes. -/
theorem dense_common_regular_discEvaluation (hdim : finrank ℝ V = finrank ℝ W)
    (heval : ∀ i, ContMDiff I₀ I₁ 1 (DiscModuli.eval (J := J) (B := B i) (0 : Fin 1))) :
    Dense {p : L | ∀ i,
      IsRegularValue I₀ I₁ (DiscModuli.eval (J := J) (B := B i) (0 : Fin 1)) p ∧
        Finite (DiscEvaluationFiber J (B i) p)} := by
  have h (i : ι) := open_dense_regular_discEvaluation hdim (heval i)
  have hd : Dense (⋂ i, {p : L |
      IsRegularValue I₀ I₁ (DiscModuli.eval (J := J) (B := B i) (0 : Fin 1)) p}) :=
    dense_iInter_of_isOpen (fun i ↦ (h i).1)
      (fun i ↦ dense_isRegularValue hdim ((heval i).mdifferentiable one_ne_zero))
  refine hd.mono fun p hp i ↦ ?_
  have hi := mem_iInter.1 hp i
  exact ⟨hi, finite_discEvaluationFiber_of_regular hdim (heval i).continuous hi⟩

end CommonRegularValues

/-- The actual evaluation-constrained family for a path of structures and boundary points,
in a fixed relative class. No topology, regularity or compactness is part of this definition. -/
abbrev DiscEvaluationPath (J : ℝ → SmoothAlmostComplexStructure I M) (B : DiscClass L)
    (p : ℝ → L) := Σ t : ℝ, DiscEvaluationFiber (J t) B (p t)

/-- The time-`t` fibre of the constrained family is exactly the evaluation fibre at `t`. -/
def discEvaluationPathEndpointEquiv (J : ℝ → SmoothAlmostComplexStructure I M)
    (B : DiscClass L) (p : ℝ → L) (t : ℝ) :
    {u : DiscEvaluationPath J B p // u.1 = t} ≃ DiscEvaluationFiber (J t) B (p t) where
  toFun u := u.2 ▸ u.1.2
  invFun u := ⟨⟨t, u⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨s, u⟩, h⟩
    change s = t at h
    subst s
    rfl
  right_inv _ := rfl

/-- Independence of the mod-two evaluation count along a compact regular constrained
path, in a fixed class. Finiteness of both endpoint fibres is proved as part of the conclusion.
The hypotheses on the topology and atlas refer to the actual sigma type of evaluation fibres.
Constructing them from the disc equation is an open analytic task. -/
theorem discEvaluationCount_eq_of_compact_regular_path
    (J : ℝ → SmoothAlmostComplexStructure I M) (B : DiscClass L) (p : ℝ → L)
    [TopologicalSpace (DiscEvaluationPath J B p)] [T2Space (DiscEvaluationPath J B p)]
    [ChartedSpace (Fin 1 → ℝ) (DiscEvaluationPath J B p)]
    [IsManifold 𝓘(ℝ, Fin 1 → ℝ) 1 (DiscEvaluationPath J B p)]
    (htime : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ) 1
      (fun u : DiscEvaluationPath J B p ↦ u.1))
    (h₀ : IsRegularValue 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ)
      (fun u : DiscEvaluationPath J B p ↦ u.1) 0)
    (h₁ : IsRegularValue 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ)
      (fun u : DiscEvaluationPath J B p ↦ u.1) 1)
    (hcompact : IsCompact {u : DiscEvaluationPath J B p | u.1 ∈ Icc (0 : ℝ) 1}) :
    ∃ (hfin₀ : Finite (DiscEvaluationFiber (J 0) B (p 0)))
      (hfin₁ : Finite (DiscEvaluationFiber (J 1) B (p 1))),
      letI := hfin₀
      letI := hfin₁
      discEvaluationCount (J 0) B (p 0) = discEvaluationCount (J 1) B (p 1) := by
  obtain ⟨hf₀, hf₁, heq⟩ := finite_modTwo_card_eq_of_compact_regular_band htime
    (by simp) h₀ h₁ zero_lt_one hcompact
  let e₀ := discEvaluationPathEndpointEquiv J B p 0
  let e₁ := discEvaluationPathEndpointEquiv J B p 1
  have hfin₀ := Finite.of_equiv _ e₀
  have hfin₁ := Finite.of_equiv _ e₁
  refine ⟨hfin₀, hfin₁, ?_⟩
  simpa only [discEvaluationCount, Nat.card_congr e₀, Nat.card_congr e₁] using heq

end JainFirst.Floer
