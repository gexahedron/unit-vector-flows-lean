module

public import JainFirst.Floer.V5.Cards.Morse2Adapted
public import JainFirst.Floer.V5.Cards.MorseMinimum
public import JainFirst.Floer.V5.FlowMorseBreaking
public import TauCeti.Geometry.Manifold.Morse.Sphere.Boundary
public import TauCeti.Geometry.Manifold.Morse.Boundary.UniqueExtremum
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.EquivFin
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V5.TreedDisks
import all JainFirst.Floer.V5.FlowMorseBreaking
import all JainFirst.Floer.V2.GraphCountConstruction
import all TauCeti.Geometry.Manifold.ModelTransport.Boundaryless
import all TauCeti.Geometry.Manifold.Morse.PseudoGradient.ModelTransport

/-!
# Sphere Morse--Smale metrics and the pure minimum pairing

The explicit sphere height function admits an adapted Morse--Smale negative gradient.
This applies to the sphere and circle factors. It does not identify the product fields
or supply the RP³ brane model.

For the actual pure field on a brane support, Morse--Smale transversality and uniqueness
of the index-zero critical point give the two trajectories from each index-one point
to the minimum. Their middle-level slice has a fixed-point-free involution. These two
hypotheses remain explicit: a unique global minimum alone does not imply a unique
index-zero point. The theorem concerns pure trajectories, not the disc-tree summand
of the native unary moduli. No gluing theorem is duplicated here.
-/

public noncomputable section

open Bundle Function Metric Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

/-- The standard height on a sphere has a smooth metric whose negative gradient is
adapted and Morse--Smale. In particular this supplies the S² and S¹ factor models. -/
theorem exists_sphereHeight_morseSmale_metric (v : sphere (0 : E) 1) :
    ∃ (b : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun p : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) p))
      (A : (p : sphere (0 : E) 1) → TangentSpace (𝓡 n) p),
      (∀ p w, b.inner p (A p) w = -(mfderiv (𝓡 n) 𝓘(ℝ) (sphereHeight v) p w)) ∧
      ∃ hA : IsAdaptedPseudoGradient (sphereHeight v) A, hA.IsMorseSmale := by
  have hf := isMorse_sphereHeight (n := n) v
  obtain ⟨b, hb⟩ := hf.exists_contMDiffRiemannianMetric_isAdaptedPseudoGradient_neg_mgradient
  let : RiemannianBundle (fun p : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) p) :=
    ⟨b.toRiemannianMetric⟩
  refine ⟨b, fun p ↦ -Manifold.mgradient (𝓡 n) (sphereHeight v) p,
    ?_, hb, hb.isMorseSmale_sphereHeight⟩
  intro p w
  rw [← b.inner_eq, inner_neg_left, Manifold.inner_mgradient]
  rfl

end Sphere

private theorem exists_pairing_of_natCard_eq_two {T : Type*} (hT : Nat.card T = 2) :
    ∃ σ : T → T, Involutive σ ∧ ∀ u, σ u ≠ u := by
  classical
  let : Finite T := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite T
  let e : T ≃ Fin 2 := Fintype.equivFinOfCardEq (by
    simpa only [Nat.card_eq_fintype_card] using hT)
  let σ := fun u ↦ e.symm (e u).rev
  refine ⟨σ, ?_, ?_⟩
  · intro u
    simp [σ]
  · intro u hu
    have he : (e u).rev = e u := by simpa [σ] using congrArg e hu
    have hv := congrArg Fin.val he
    simp only [Fin.val_rev] at hv
    omega

variable {V E : Type} [Fintype V] [Fintype E]
  {m : MorseData V E} {F : FlowData (V := V) (E := E)} {X : Option V2.Label}

/-- The adapted-field existence theorem supplies precisely FLOW's native pure-model
premise on the same datum. Its Morse--Smale premise is still a separate obligation. -/
theorem exists_smooth_morse_coherent_pureModel_flows
    {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
    (hm : MorseAdmissible D.morse) :
    ∃ F : FlowData (V := V) (E := E),
      SmoothFlows F ∧ MorseFlows D F ∧ V5_1.FlowCoherence F ∧
      ∀ A : V2.Label,
        IsAdaptedPseudoGradient (pureModelFunction D.morse A) (pureModelVector F A) := by
  obtain ⟨F, hs, hg, hc, hA⟩ := exists_smooth_morse_coherent_adapted_flows D hm
  refine ⟨F, hs, hg, hc, fun A ↦ ?_⟩
  simpa only [pureModelFunction, pureModelVector, pureSupportVector,
    BoundarylessModel.IsAdaptedPseudoGradient, V2.decoration] using hA (some A)

local instance (A : V2.Label) :
    CompactSpace (BoundarylessModel (braneModel V E A) (braneSpace V E A)) :=
  (BoundarylessModel.homeomorph (braneModel V E A) (braneSpace V E A)).compactSpace

local instance (A : V2.Label) :
    T2Space (BoundarylessModel (braneModel V E A) (braneSpace V E A)) :=
  (BoundarylessModel.homeomorph (braneModel V E A) (braneSpace V E A)).t2Space

local notation "Iₗ" => braneModel V E (V2.decoration X)
local notation "L" => braneSpace V E (V2.decoration X)
local notation "fₗ" => m.function (V2.decoration X)
local notation "p₀" => m.minimum (V2.decoration X)

/-- The actual pure index-one-to-minimum slice pairs without fixed points. Adaptedness,
Morse--Smale transversality and uniqueness among all index-zero critical points are
explicit geometric hypotheses, not consequences asserted of `MorseAdmissible`. -/
theorem minimum_morseTrajectorySlice_pairing (hm : MorseAdmissible m)
    (hA : IsAdaptedPseudoGradient
      (fₗ ∘ (BoundarylessModel.homeomorph Iₗ L).symm)
      (BoundarylessModel.transportVectorField Iₗ (F.pure X)))
    (hMS : hA.IsMorseSmale)
    (huniq : ∀ p, mfderiv Iₗ 𝓘(ℝ) fₗ p = 0 →
      manifoldMorseIndex Iₗ fₗ p = 0 → p = p₀)
    {q : L} (hq : mfderiv Iₗ 𝓘(ℝ) fₗ q = 0)
    (hi : manifoldMorseIndex Iₗ fₗ q = 1) :
    ∃ σ : hA.morseTrajectorySlice q p₀ → hA.morseTrajectorySlice q p₀,
      Involutive σ ∧ ∀ u, σ u ≠ u := by
  have hf := (BoundarylessModel.isMorse_iff Iₗ fₗ).2 (hm _).1
  have hq' := (BoundarylessModel.mfderiv_source_eq_zero_iff Iₗ 𝓘(ℝ) fₗ q).2 hq
  have hi' : manifoldMorseIndex 𝓘(ℝ, braneModelSpace V E (V2.decoration X))
      (fₗ ∘ (BoundarylessModel.homeomorph Iₗ L).symm) q = 1 := by
    simpa only [BoundarylessModel.manifoldMorseIndex_eq,
      BoundarylessModel.homeomorph_symm_apply] using hi
  have huniq' : ∀ p,
      mfderiv 𝓘(ℝ, braneModelSpace V E (V2.decoration X)) 𝓘(ℝ)
        (fₗ ∘ (BoundarylessModel.homeomorph Iₗ L).symm) p = 0 →
      manifoldMorseIndex 𝓘(ℝ, braneModelSpace V E (V2.decoration X))
        (fₗ ∘ (BoundarylessModel.homeomorph Iₗ L).symm) p = 0 → p = p₀ := by
    intro p hp hp0
    apply huniq p
    · exact (BoundarylessModel.mfderiv_source_eq_zero_iff Iₗ 𝓘(ℝ) fₗ p).1 hp
    · simpa only [BoundarylessModel.manifoldMorseIndex_eq,
        BoundarylessModel.homeomorph_symm_apply] using hp0
  apply exists_pairing_of_natCard_eq_two
  rw [Nat.card_coe_set_eq]
  exact hMS.ncard_morseTrajectorySlice_eq_two_of_unique_index_zero hf hq' hi' huniq'

end JainFirst.Floer.V5
