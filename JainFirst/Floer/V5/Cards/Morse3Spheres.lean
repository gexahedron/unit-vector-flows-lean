module

public import JainFirst.Floer.V5.Cards.Morse3Pi
public import JainFirst.Floer.V5.BraneParameters
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import all TauCeti.Geometry.Manifold.ModelTransport.Boundaryless
import all TauCeti.Geometry.Manifold.Morse.PseudoGradient.ModelTransport
import all JainFirst.Floer.V5.BraneParameters
import all Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Explicit models on sphere products and the torus parameter space

The sum of sphere heights has a Morse--Smale adapted negative gradient and exactly one
index-zero critical point on every finite product of positive-dimensional spheres.
The metric and field are on the original product atlas. In particular this applies to
the antidiagonal parameter space and to the parameter space of the tilted torus.
-/

public noncomputable section

open Bundle Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5.Morse3

section MetricTransport

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ}

/-- A specified native adapted field is the transported negative gradient of a smooth
metric on the original manifold. The field is preserved, rather than chosen again. -/
theorem metric_of_native_adapted (hf : IsMorse I f)
    {Y : (p : BoundarylessModel I M) → TangentSpace 𝓘(ℝ, E) p}
    (hY : IsAdaptedPseudoGradient (f ∘ (BoundarylessModel.homeomorph I M).symm) Y) :
    ∃ (b : ContMDiffRiemannianMetric I ∞ E (fun p : M ↦ TangentSpace I p))
      (A : (p : M) → TangentSpace I p),
      BoundarylessModel.transportVectorField I A = Y ∧
      ∀ p v, b.inner p (A p) v = -(mfderiv I 𝓘(ℝ) f p v) := by
  let : CompactSpace (BoundarylessModel I M) := (BoundarylessModel.homeomorph I M).compactSpace
  let : T2Space (BoundarylessModel I M) := (BoundarylessModel.homeomorph I M).t2Space
  let e := BoundarylessModel.diffeomorph I (M := M) ∞
  let f' := f ∘ (BoundarylessModel.homeomorph I M).symm
  have hf' := (BoundarylessModel.isMorse_iff I f).2 hf
  obtain ⟨b, hb⟩ := hY.exists_contMDiffRiemannianMetric_neg_mgradient_eq hf'.contMDiff
  let : RiemannianBundle (fun p : BoundarylessModel I M ↦ TangentSpace 𝓘(ℝ, E) p) :=
    ⟨b.toRiemannianMetric⟩
  have hinner (p : BoundarylessModel I M) (w : TangentSpace 𝓘(ℝ, E) p) :
      b.inner p (Y p) w = -mvfderiv 𝓘(ℝ, E) f' p w := by
    rw [← hb p, ← b.inner_eq, inner_neg_left, Manifold.inner_mgradient]
  let A := VectorField.mpullback I 𝓘(ℝ, E) (BoundarylessModel.homeomorph I M) Y
  have he : ContMDiff I 𝓘(ℝ, E) (∞ + 1) e := by simpa using e.contMDiff
  let b' := b.pullback e he fun p ↦ (e.isInvertible_mfderiv (by simp)).injective
  refine ⟨b', A, BoundarylessModel.transportVectorField_mpullback I Y, fun p v ↦ ?_⟩
  have hAp : mfderiv I 𝓘(ℝ, E) e p (A p) = Y (e p) :=
    e.mfderiv_apply_mpullback (by simp) Y p
  change b'.inner p (A p) v = -mvfderiv I f p v
  rw [ContMDiffRiemannianMetric.pullback_inner, hAp, hinner]
  have hcomp : f' ∘ e = f := by
    funext q
    exact congrArg f (e.symm_apply_apply q)
  have hd := mfderiv_comp p (hf'.contMDiff.mdifferentiable (by simp) (e p))
    (e.mdifferentiable (by simp) p)
  rw [hcomp] at hd
  exact congrArg Neg.neg (congrArg (fun D ↦ D v) hd.symm)

end MetricTransport

private theorem pairing_of_card_two {T : Type*} (hT : Nat.card T = 2) :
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

section SphereProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
  {ι : Type*} [Fintype ι]

local instance : CompactSpace (PiSpace (EuclideanSpace ℝ (Fin n)) (sphere (0 : E) 1) ι) :=
  (BoundarylessModel.homeomorph (piModel (EuclideanSpace ℝ (Fin n)) ι)
    (ι → sphere (0 : E) 1)).compactSpace

local instance : T2Space (PiSpace (EuclideanSpace ℝ (Fin n)) (sphere (0 : E) 1) ι) :=
  (BoundarylessModel.homeomorph (piModel (EuclideanSpace ℝ (Fin n)) ι)
    (ι → sphere (0 : E) 1)).t2Space

/-- The explicit sum of height functions on the original finite product of spheres. -/
def sphereSum (v : sphere (0 : E) 1) (p : ι → sphere (0 : E) 1) : ℝ :=
  ∑ i, sphereHeight v (p i)

/-- Full finite products of positive-dimensional spheres have Morse--Smale models
with a unique index-zero critical point, for their explicit sum of height functions. -/
theorem sphere_product_model (hn : n ≠ 0) (v : sphere (0 : E) 1) :
    IsMorse (piModel (EuclideanSpace ℝ (Fin n)) ι) (sphereSum (ι := ι) v) ∧
      (∀ p, p ≠ (fun _ : ι ↦ -v) → sphereSum (ι := ι) v (fun _ : ι ↦ -v) < sphereSum (ι := ι) v p) ∧
      mfderiv (piModel (EuclideanSpace ℝ (Fin n)) ι) 𝓘(ℝ) (sphereSum (ι := ι) v)
        (fun _ : ι ↦ -v) = 0 ∧
      (∀ p, mfderiv (piModel (EuclideanSpace ℝ (Fin n)) ι) 𝓘(ℝ) (sphereSum (ι := ι) v) p = 0 →
        manifoldMorseIndex (piModel (EuclideanSpace ℝ (Fin n)) ι) (sphereSum (ι := ι) v) p = 0 →
        p = (fun _ ↦ -v)) ∧
      ∃ (b : ContMDiffRiemannianMetric (piModel (EuclideanSpace ℝ (Fin n)) ι) ∞
          (ι → EuclideanSpace ℝ (Fin n)) (fun p : ι → sphere (0 : E) 1 ↦
            TangentSpace (piModel (EuclideanSpace ℝ (Fin n)) ι) p))
        (A : (p : ι → sphere (0 : E) 1) →
          TangentSpace (piModel (EuclideanSpace ℝ (Fin n)) ι) p),
        (∀ p w, b.inner p (A p) w =
          -(mfderiv (piModel (EuclideanSpace ℝ (Fin n)) ι) 𝓘(ℝ) (sphereSum (ι := ι) v) p w)) ∧
        ∃ hA : IsAdaptedPseudoGradient
          (sphereSum (ι := ι) v ∘ (BoundarylessModel.homeomorph
            (piModel (EuclideanSpace ℝ (Fin n)) ι) (ι → sphere (0 : E) 1)).symm)
          (BoundarylessModel.transportVectorField (piModel (EuclideanSpace ℝ (Fin n)) ι) A),
          hA.IsMorseSmale ∧
          ∀ q, mfderiv 𝓘(ℝ, ι → EuclideanSpace ℝ (Fin n)) 𝓘(ℝ)
              (sphereSum (ι := ι) v ∘ (BoundarylessModel.homeomorph
                (piModel (EuclideanSpace ℝ (Fin n)) ι) (ι → sphere (0 : E) 1)).symm) q = 0 →
            manifoldMorseIndex 𝓘(ℝ, ι → EuclideanSpace ℝ (Fin n))
              (sphereSum (ι := ι) v ∘ (BoundarylessModel.homeomorph
                (piModel (EuclideanSpace ℝ (Fin n)) ι) (ι → sphere (0 : E) 1)).symm) q = 1 →
            ∃ σ : hA.morseTrajectorySlice q
                (piPoint (ι := ι) (E := EuclideanSpace ℝ (Fin n)) (-v)) →
              hA.morseTrajectorySlice q
                (piPoint (ι := ι) (E := EuclideanSpace ℝ (Fin n)) (-v)),
              Involutive σ ∧ ∀ u, σ u ≠ u := by
  obtain ⟨_, X, _, hX, hs⟩ := exists_sphereHeight_morseSmale_metric (n := n) v
  obtain ⟨Y, hfY, huY, hY, hsY⟩ := exists_pi_morseSmale_unique_index_zero
    (ι := ι) (isMorse_sphereHeight (n := n) v) hX hs
      (sphereHeight_unique_index_zero (n := n) hn v)
  let I := piModel (EuclideanSpace ℝ (Fin n)) ι
  let L := ι → sphere (0 : E) 1
  let e := BoundarylessModel.homeomorph I L
  have hf : IsMorse I (sphereSum (ι := ι) v) :=
    (BoundarylessModel.isMorse_iff I (sphereSum (ι := ι) v)).1 hfY
  have hstrict (p : L) (hp : p ≠ (fun _ : ι ↦ -v)) :
      sphereSum (ι := ι) v (fun _ : ι ↦ -v) < sphereSum (ι := ι) v p := by
    exact piFunction_strict_minimum (E := EuclideanSpace ℝ (Fin n))
      (ι := ι) (f := sphereHeight v) (p₀ := -v)
      (fun _ hp ↦ sphereHeight_neg_lt hp) (e p) (fun h ↦ hp (e.injective h))
  have hu (p : L) (hp : mfderiv I 𝓘(ℝ) (sphereSum (ι := ι) v) p = 0)
      (hi : manifoldMorseIndex I (sphereSum (ι := ι) v) p = 0) : p = (fun _ ↦ -v) := by
    apply e.injective
    apply huY
    · exact (BoundarylessModel.mfderiv_source_eq_zero_iff I 𝓘(ℝ) (sphereSum (ι := ι) v) (e p)).2 hp
    · change manifoldMorseIndex 𝓘(ℝ, ι → EuclideanSpace ℝ (Fin n))
        (sphereSum (ι := ι) v ∘ (BoundarylessModel.homeomorph I L).symm)
        (BoundarylessModel.homeomorph I L p) = 0
      exact (BoundarylessModel.manifoldMorseIndex_eq I (sphereSum (ι := ι) v)
        (BoundarylessModel.homeomorph I L p)).trans hi
  have hc : mfderiv I 𝓘(ℝ) (sphereSum (ι := ι) v) (fun _ : ι ↦ -v) = 0 := by
    apply mem_criticalPoints_iff_mfderiv_eq_zero.1
    apply IsLocalMin.mem_criticalPoints
    apply IsMinOn.isLocalMin (s := univ) _ (by simp)
    intro p _
    change sphereSum (ι := ι) v (fun _ : ι ↦ -v) ≤ sphereSum (ι := ι) v p
    by_cases hp : p = (fun _ : ι ↦ -v)
    · rw [hp]
    · exact (hstrict p hp).le
  obtain ⟨b, A, hA, hb⟩ := metric_of_native_adapted hf hY
  refine ⟨hf, hstrict, hc, hu, b, A, hb, ?_⟩
  rw [hA]
  refine ⟨hY, hsY, fun q hq hi ↦ ?_⟩
  apply pairing_of_card_two
  rw [Nat.card_coe_set_eq]
  exact hsY.ncard_morseTrajectorySlice_eq_two_of_unique_index_zero hfY hq hi huY

end SphereProduct

section Branes

variable {V E : Type} [Fintype V] [Fintype E]

local instance :
    CompactSpace (BoundarylessModel (braneModel V E .edge) (braneSpace V E .edge)) :=
  (BoundarylessModel.homeomorph (braneModel V E .edge) (braneSpace V E .edge)).compactSpace

local instance :
    T2Space (BoundarylessModel (braneModel V E .edge) (braneSpace V E .edge)) :=
  (BoundarylessModel.homeomorph (braneModel V E .edge) (braneSpace V E .edge)).t2Space

local instance :
    CompactSpace (BoundarylessModel (braneModel V E .torus) (braneSpace V E .torus)) :=
  (BoundarylessModel.homeomorph (braneModel V E .torus) (braneSpace V E .torus)).compactSpace

local instance :
    T2Space (BoundarylessModel (braneModel V E .torus) (braneSpace V E .torus)) :=
  (BoundarylessModel.homeomorph (braneModel V E .torus) (braneSpace V E .torus)).t2Space

local instance : ChartedSpace (braneChartSpace V E .torus) (Dart E → sphere (0 : ℂ) 1) :=
  inferInstanceAs (ChartedSpace (braneChartSpace V E .torus) (braneSpace V E .torus))

/-- The full edge-brane parameter space, with its literal atlas, has an adapted
Morse--Smale negative gradient and a single index-zero critical point. -/
theorem edge_model (v : UnitSphere) :
    ∃ (b : ContMDiffRiemannianMetric (braneModel V E .edge) ∞ (braneModelSpace V E .edge)
        (fun p : braneSpace V E .edge ↦ TangentSpace (braneModel V E .edge) p))
      (A : (p : braneSpace V E .edge) → TangentSpace (braneModel V E .edge) p),
      IsMorse (braneModel V E .edge) (sphereSum (ι := E) v) ∧
      mfderiv (braneModel V E .edge) 𝓘(ℝ) (sphereSum (ι := E) v) (fun _ : E ↦ -v) = 0 ∧
      (∀ p, mfderiv (braneModel V E .edge) 𝓘(ℝ) (sphereSum (ι := E) v) p = 0 →
        manifoldMorseIndex (braneModel V E .edge) (sphereSum (ι := E) v) p = 0 → p = (fun _ ↦ -v)) ∧
      (∀ p w, b.inner p (A p) w =
        -(mfderiv (braneModel V E .edge) 𝓘(ℝ) (sphereSum (ι := E) v) p w)) ∧
      ∃ hA : IsAdaptedPseudoGradient
        (sphereSum (ι := E) v ∘ (BoundarylessModel.homeomorph
          (braneModel V E .edge) (braneSpace V E .edge)).symm)
        (BoundarylessModel.transportVectorField (braneModel V E .edge) A), hA.IsMorseSmale := by
  let : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  obtain ⟨hf, _, hc, hu, b, A, hb, hA, hs, _⟩ :=
    sphere_product_model (n := 2) (ι := E) (by decide) v
  exact ⟨b, A, hf, hc, hu, hb, hA, hs⟩

/-- Tilting the torus changes its placement, while its actual circle-product
parameter manifold has this adapted Morse--Smale model with a single minimum. -/
theorem torus_model (v : Circle) :
    ∃ (b : ContMDiffRiemannianMetric (braneModel V E .torus) ∞ (braneModelSpace V E .torus)
        (fun p : braneSpace V E .torus ↦ TangentSpace (braneModel V E .torus) p))
      (A : (p : braneSpace V E .torus) → TangentSpace (braneModel V E .torus) p),
      IsMorse (braneModel V E .torus) (sphereSum (ι := Dart E) v) ∧
      mfderiv (braneModel V E .torus) 𝓘(ℝ) (sphereSum (ι := Dart E) v) (fun _ : Dart E ↦ -v) = 0 ∧
      (∀ p, mfderiv (braneModel V E .torus) 𝓘(ℝ) (sphereSum (ι := Dart E) v) p = 0 →
        manifoldMorseIndex (braneModel V E .torus) (sphereSum (ι := Dart E) v) p = 0 →
        p = (fun _ ↦ -v)) ∧
      (∀ p w, b.inner p (A p) w =
        -(mfderiv (braneModel V E .torus) 𝓘(ℝ) (sphereSum (ι := Dart E) v) p w)) ∧
      ∃ hA : IsAdaptedPseudoGradient
        (sphereSum (ι := Dart E) v ∘ (BoundarylessModel.homeomorph
          (braneModel V E .torus) (braneSpace V E .torus)).symm)
        (BoundarylessModel.transportVectorField (braneModel V E .torus) A), hA.IsMorseSmale := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  obtain ⟨hf, _, hc, hu, b, A, hb, hA, hs, _⟩ :=
    sphere_product_model (n := 1) (ι := Dart E) (by decide) v
  exact ⟨b, A, hf, hc, hu, hb, hA, hs⟩

end Branes

end JainFirst.Floer.V5.Morse3
