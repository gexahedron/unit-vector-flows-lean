module

public import JainFirst.Floer.SignedSquareCloseHomotopy
public import JainFirst.Floer.SignedSquareHomotopy
public import JainFirst.Floer.StripClassConcatenation
public import JainFirst.Floer.StripQuotientClass
import all JainFirst.Floer.SignedSquareSubdivision
import all JainFirst.Floer.StripClassConcatenation

/-!
# Labelled class conservation at an actual two-level strip break

A no-bubble geometric comparison may change only the longitudinal parameter
and must converge uniformly to the actual sewn map, including the portion of
the domain that passes through the breaking chord. Such a comparison forces
eventual equality of the native integral classes. This implication does not
assume class conservation, asymptotic constancy of chords, or energy convergence.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Square" => ChordInterval × ChordInterval

section
variable {M : Type} [TopologicalSpace M] {L₀ L₁ : Set M}

/-- The two equivalent conventions for the genuine class of an open square. -/
theorem openSquareClass_eq_signedSquareClass (f : C(Square, M))
    (hf₀ : ∀ s, f (s, 0) ∈ L₀) (hf₁ : ∀ s, f (s, 1) ∈ L₁) :
    openSquareClass L₀ L₁ f hf₀ hf₁ =
      signedSquareClass (stripLabels L₀ L₁) false true f hf₀ hf₁ := by
  have h := signedSquareClass_map (squareBoundaryLabels L₀ L₁) (stripLabels L₀ L₁)
    0 1 f hf₀ hf₁ (TopCat.ofHom (ContinuousMap.id M)) finTwoEquiv (fun _ _ h ↦ h)
  rw [← squareMapClass_eq_signedSquareClass] at h
  exact h

end

variable {M F : Type} [MetricSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {L₀ L₁ : Set M}

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form}
  {input middle output : HamiltonianChord D L₀ L₁}

/-- A fixed-full-chord, label-preserving homotopy from a longitudinally
reparametrized actual strip to the sewn square gives the exact class sum. -/
theorem Strip.polygonClass_eq_concatenation_of_reparam_homotopy
    (w : Strip D input output) (u : Strip D middle output) (v : Strip D input middle)
    (r : C(ChordInterval, ChordInterval)) (hr₀ : r 0 = 0) (hr₁ : r 1 = 1)
    (H₀ : (w.map.comp (squareLengthReparam r)).Homotopy (u.concatenationMap v))
    (hLower : ∀ τ s, H₀ (τ, (s, 0)) ∈ L₀) (hUpper : ∀ τ s, H₀ (τ, (s, 1)) ∈ L₁)
    (hOutput : ∀ τ t, H₀ (τ, (0, t)) = output.val t)
    (hInput : ∀ τ t, H₀ (τ, (1, t)) = input.val t) :
    w.polygonClass = u.polygonClass + v.polygonClass := by
  rw [← u.concatenationClass_eq_add v]
  unfold Strip.concatenationClass
  rw [openSquareClass_eq_signedSquareClass, w.polygonClass_eq_signedSquareClass]
  have he := signedSquareClass_eq_of_fixed_end_homotopy (stripLabels L₀ L₁) false true
    (w.map.comp (squareLengthReparam r)) (u.concatenationMap v)
    (fun s ↦ w.atLower (r s)) (fun s ↦ w.atUpper (r s))
    (u.concatenationMap_lower v) (u.concatenationMap_upper v)
    H₀ output.val input.val hLower hUpper hOutput hInput
  exact (signedSquareClass_length_reparam (stripLabels L₀ L₁) false true w.map
    w.atLower w.atUpper r hr₀ hr₁).symm.trans he

variable [CompactSpace M]

/-- Sufficient uniform approximation of the literal sewn compactification
gives the full integral class sum. The two exterior chord paths, not just
their endpoints, are fixed by the constructed homotopy. -/
theorem Strip.exists_pos_polygonClass_eq_concatenation_of_close
    (R : SquareNeighborhoodRetracts M F L₀ L₁) (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁) :
    ∃ ε > 0, ∀ (w : Strip D input output) (u : Strip D middle output) (v : Strip D input middle)
      (r : C(ChordInterval, ChordInterval)), r 0 = 0 → r 1 = 1 →
        dist (w.map.comp (squareLengthReparam r)) (u.concatenationMap v) < ε →
          w.polygonClass = u.polygonClass + v.polygonClass := by
  obtain ⟨ε, hε, hhom⟩ := R.exists_pos_fixed_end_homotopy hc₀ hc₁
  refine ⟨ε, hε, fun w u v r hr₀ hr₁ hClose ↦ ?_⟩
  let W := w.map.comp (squareLengthReparam r)
  obtain ⟨H₀, hL, hU, hFixed⟩ := hhom W (u.concatenationMap v)
    (fun s ↦ w.atLower (r s)) (fun s ↦ w.atUpper (r s))
    (u.concatenationMap_lower v) (u.concatenationMap_upper v)
    ((ContinuousMap.dist_lt_iff hε).mp hClose)
  have hW₀ (t : ChordInterval) : W (0, t) = output.val t := by
    change w.map (r 0, t) = output.val t
    rw [hr₀]
    exact w.atOutput t
  have hW₁ (t : ChordInterval) : W (1, t) = input.val t := by
    change w.map (r 1, t) = input.val t
    rw [hr₁]
    exact w.atInput t
  exact w.polygonClass_eq_concatenation_of_reparam_homotopy u v r hr₀ hr₁ H₀ hL hU
    (fun τ t ↦ (hFixed 0 (fun t ↦ (hW₀ t).trans (u.concatenationMap_start v t).symm)
      τ t).trans (hW₀ t))
    (fun τ t ↦ (hFixed 1 (fun t ↦ (hW₁ t).trans (u.concatenationMap_finish v t).symm)
      τ t).trans (hW₁ t))

/-- Actual strips converging after longitudinal reparametrization to a
literal two-level sewn map eventually have its exact integral class.
No class or weight equality occurs in the hypotheses. -/
theorem Strip.eventually_polygonClass_eq_two_level_of_reparam_tendsto
    {P : Type} {p : Filter P} (R : SquareNeighborhoodRetracts M F L₀ L₁)
    (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁)
    (w : P → Strip D input output) (u : Strip D middle output) (v : Strip D input middle)
    (r : P → C(ChordInterval, ChordInterval))
    (hr₀ : ∀ᶠ n in p, r n 0 = 0) (hr₁ : ∀ᶠ n in p, r n 1 = 1)
    (hlim : Tendsto (fun n ↦ (w n).map.comp (squareLengthReparam (r n))) p (𝓝 (u.concatenationMap v))) :
    ∀ᶠ n in p, (w n).polygonClass = u.polygonClass + v.polygonClass := by
  obtain ⟨ε, hε, hclose⟩ := Strip.exists_pos_polygonClass_eq_concatenation_of_close
    (D := D) (input := input) (middle := middle) (output := output) R hc₀ hc₁
  filter_upwards [hr₀, hr₁, hlim.eventually (Metric.ball_mem_nhds _ hε)] with n h₀ h₁ hn
  exact hclose (w n) u v (r n) h₀ h₁ hn

end JainFirst.Floer
