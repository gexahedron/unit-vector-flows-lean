module

public import JainFirst.Floer.SplitProductProjection
public import JainFirst.Floer.StripClassNaturality
public import JainFirst.Floer.HamiltonianStationaryClass
import all JainFirst.Floer.SplitProductProjection
import all JainFirst.Floer.StripClass

/-! Project the actual integral class with both open chord ends and boundary
labels. Inactive-factor classes vanish before any character specialization. -/

public noncomputable section

open CategoryTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.SplitProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Classes

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  (L₀ L₁ : Set M) (K₀ K₁ : Set N)

/-- The actual first projection on labelled polygon classes. -/
def stripClassFst :
    PolygonClass (TopCat.of (M × N)) (stripLabels (L₀ ×ˢ K₀) (L₁ ×ˢ K₁)) →ₗ[ℤ]
      PolygonClass (TopCat.of M) (stripLabels L₀ L₁) :=
  (PolygonClass.map (X := TopCat.of (M × N)) (Y := TopCat.of M)
    (stripLabels (L₀ ×ˢ K₀) (L₁ ×ˢ K₁)) (stripLabels L₀ L₁)
    (TopCat.ofHom ContinuousMap.fst) id (fun j _p hp ↦ by cases j <;> exact hp.1)).hom

/-- The actual second projection on labelled polygon classes. -/
def stripClassSnd :
    PolygonClass (TopCat.of (M × N)) (stripLabels (L₀ ×ˢ K₀) (L₁ ×ˢ K₁)) →ₗ[ℤ]
      PolygonClass (TopCat.of N) (stripLabels K₀ K₁) :=
  (PolygonClass.map (X := TopCat.of (M × N)) (Y := TopCat.of N)
    (stripLabels (L₀ ×ˢ K₀) (L₁ ×ˢ K₁)) (stripLabels K₀ K₁)
    (TopCat.ofHom ContinuousMap.snd) id (fun j _p hp ↦ by cases j <;> exact hp.2)).hom

end Classes

variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {formA : SmoothTwoForm I M} {formB : SmoothTwoForm J N}
  (A : StripData formA) (B : StripData formB) (P : StripData (formA.prod formB))
  (hAform : formA.IsNondegenerate) (hBform : formB.IsNondegenerate)
  (hH : ∀ t p, P.hamiltonian (t, p) = A.hamiltonian (t, p.1) + B.hamiltonian (t, p.2))
  (hJ : ∀ (t : ℝ) (p : M × N) (w : TangentSpace (I.prod J) p),
    P.complexStructure.tangentEndomorphism (t, p) w =
      (A.complexStructure.tangentEndomorphism (t, p.1) w.1,
        B.complexStructure.tangentEndomorphism (t, p.2) w.2))
  {L₀ L₁ : Set M} {K₀ K₁ : Set N}
  {x y : HamiltonianChord P (L₀ ×ˢ K₀) (L₁ ×ˢ K₁)}

/-- The first projected integral class is the class of the actual factor solution. -/
theorem stripFst_polygonClass (u : Strip P x y) :
    stripClassFst L₀ L₁ K₀ K₁ u.polygonClass =
      (stripFst A B P hAform hBform hH hJ u).polygonClass := by
  exact u.polygonClass_naturality (stripFst A B P hAform hBform hH hJ u)
    ContinuousMap.fst (fun j _p hp ↦ by cases j <;> exact hp.1) (fun _ ↦ rfl)

/-- The second projected integral class is the class of the actual factor solution. -/
theorem stripSnd_polygonClass (u : Strip P x y) :
    stripClassSnd L₀ L₁ K₀ K₁ u.polygonClass =
      (stripSnd A B P hAform hBform hH hJ u).polygonClass := by
  exact u.polygonClass_naturality (stripSnd A B P hAform hBform hH hJ u)
    ContinuousMap.snd (fun j _p hp ↦ by cases j <;> exact hp.2) (fun _ ↦ rfl)

/-- A stationary first factor contributes zero to the projected integral class. -/
theorem stripClassFst_eq_zero_of_stationary (u : Strip P x y)
    (h : StationaryStrip A (stripFst A B P hAform hBform hH hJ u)) :
    stripClassFst L₀ L₁ K₀ K₁ u.polygonClass = 0 := by
  rw [stripFst_polygonClass A B P hAform hBform hH hJ]
  exact stationaryStrip_polygonClass_zero _ h

/-- A stationary second factor contributes zero to the projected integral class. -/
theorem stripClassSnd_eq_zero_of_stationary (u : Strip P x y)
    (h : StationaryStrip B (stripSnd A B P hAform hBform hH hJ u)) :
    stripClassSnd L₀ L₁ K₀ K₁ u.polygonClass = 0 := by
  rw [stripSnd_polygonClass A B P hAform hBform hH hJ]
  exact stationaryStrip_polygonClass_zero _ h

end JainFirst.Floer.SplitProduct
