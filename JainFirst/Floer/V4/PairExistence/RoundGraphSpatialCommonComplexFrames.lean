module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialComplexFrame
public import JainFirst.Floer.V4.PairExistence.StripProductCommonComplexFrames
public import JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
import all JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialComplexFrame
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSymplecticFrame
import all JainFirst.Floer.V4.PairExistence.StripProductTransportComparison

/-!
# Common complex frames on the original Hamiltonian chord faces

The full centre frame retains the forward height flow. The same flow acts on
two strips with common chords, so the existing straightened model comparison
also identifies their actual tangent frames along the whole end faces. The
first frame is read through the inverse axial comparison, matching the
unfrozen boundary coordinates of the relative analytic index theorem.
-/

public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Floer.V4

open Floer StripProductTransport

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The finite-rotation certificate already forces literal constancy on a
constant compactified end; no decay estimate is required. -/
theorem SphereStripCertifiedTails.matrix_end_eq
    {w : C(ChordInterval × ChordInterval, UnitSphere)}
    {R : C(ChordInterval × ChordInterval, Matrix (Fin 3) (Fin 3) ℝ)}
    (hR : SphereStripCertifiedTails w R) (d : Bool)
    {p : UnitSphere} (hp : ∀ t, w (stripCompactEndPoint d t) = p)
    (t : ChordInterval) :
    R (stripCompactEndPoint d t) = R (stripCompactEndPoint d stripTransportMidpoint) := by
  obtain ⟨n, a, A, r, hr, hdata⟩ := hR d
  have hr₀ : if d then r ≤ ((stripCompactEndPoint d t).1 : ℝ)
      else ((stripCompactEndPoint d t).1 : ℝ) ≤ r := by
    cases d <;> exact hr.le
  have hr₁ : if d then r ≤ ((stripCompactEndPoint d stripTransportMidpoint).1 : ℝ)
      else ((stripCompactEndPoint d stripTransportMidpoint).1 : ℝ) ≤ r := hr₀
  have h₀ := (hdata (stripCompactEndPoint d t) hr₀).1
  have h₁ := (hdata (stripCompactEndPoint d stripTransportMidpoint) hr₁).1
  simp only [stripCompactEndPoint] at hp h₀ h₁
  simp only [hp] at h₀ h₁
  exact h₀.trans h₁.symm

/-- The product certificate supplies the precise matrix constancy used in
common-end frame comparisons. -/
theorem StripProductTransport.matrix_end_eq_of_certified
    {ι : Type} [Fintype ι]
    {w : C(ChordInterval × ChordInterval, ι → UnitSphere)}
    (T : StripProductTransport w)
    (hT : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate w i) (T.coords i).matrix)
    (d : Bool) {p : ι → UnitSphere}
    (hp : ∀ t, w (stripCompactEndPoint d t) = p) (t : ChordInterval) :
    T.matrixMap (stripCompactEndPoint d t) =
      T.matrixMap (stripCompactEndPoint d stripTransportMidpoint) := by
  funext i
  exact (hT i).matrix_end_eq d (fun t ↦ congrFun (hp t) i) t

/-- The actual comparison is unchanged when both transport matrices are
unchanged. This applies pointwise along the complete compactified ends. -/
theorem StripProductTransport.modelComparison_eq_of_matrixMap_eq
    {ι : Type} [Fintype ι]
    {u v : C(ChordInterval × ChordInterval, ι → UnitSphere)}
    (T : StripProductTransport u) (S : StripProductTransport v)
    {q q' r r' : ChordInterval × ChordInterval}
    (hT : T.matrixMap q = T.matrixMap q') (hS : S.matrixMap r = S.matrixMap r') :
    modelComparison T S q r = modelComparison T S q' r' := by
  apply ContinuousLinearEquiv.ext
  funext x
  apply (S.tangentFromModel r).injective
  rw [tangentFromModel_modelComparison, tangentFromModel_eq_of_matrixMap_eq S hS,
    tangentFromModel_modelComparison]
  exact T.tangentFromModel_eq_of_matrixMap_eq hT x

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u v : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))
  (S : StripProductTransport (heightGraphStripStraightenedMap G X Y φ v))

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "U₀" => heightGraphStripStraightenedMap G X Y φ u
local notation "U₁" => heightGraphStripStraightenedMap G X Y φ v
local notation "mid" => stripTransportMidpoint
local notation "endQ" d:arg t:arg => stripCompactEndPoint d t

/-- Equality in the straightened coordinates implies equality of the
original physical strip point, including nonconstant chord ends. -/
theorem roundGraphSpatialMap_eq_of_straightened_eq {q : Square} (hp : U₀ q = U₁ q) :
    u.map q = v.map q := by
  rw [← heightGraphStripStraightenedMap_forward G X Y φ u q,
    ← heightGraphStripStraightenedMap_forward G X Y φ v q, hp]

/-- The original centre frames differ by the exact geometric comparison
of their straightened product frames. -/
theorem roundGraphSpatialCentreFrame_modelComparison {q : Square} (hp : U₀ q = U₁ q)
    (x : Fibre) :
    @Eq (D → EuclideanSpace ℝ (Fin 2))
      (roundGraphSpatialCentreFrame G φ v S q (modelComparison T S q q x))
      (roundGraphSpatialCentreFrame G φ u T q x) := by
  let R := TiltedTorus.productRotation (fun d : D ↦
    sphereHeightRotation (roundGraphHeightAxes G φ X Y d) (q.2 : ℝ))
  calc
    _ = (mfderiv (sphereProductModel D) (sphereProductModel D) R (U₁ q)
        (S.tangentFromModel q (modelComparison T S q q x)) : Fibre) :=
      roundGraphSpatialCentreFrame_apply G φ v S q _
    _ = (mfderiv (sphereProductModel D) (sphereProductModel D) R (U₀ q)
        (T.tangentFromModel q x) : Fibre) := by
      rw [tangentFromModel_modelComparison, ← hp]
    _ = _ := (roundGraphSpatialCentreFrame_apply G φ u T q x).symm

variable (e f : (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Dart E → ℂ))
  (he : ∀ x, e (StripProductTransport.modelStructure
    (u := heightGraphStripStraightenedMap G X Y φ u) x) = Complex.I • e x)
  (hf : ∀ x, f (StripProductTransport.modelStructure
    (u := heightGraphStripStraightenedMap G X Y φ v) x) = Complex.I • f x)

/-- In the actual common complex tangent core, the full original centre
frames satisfy the same literal comparison identity. -/
theorem roundGraphSpatialComplexFrame_modelComparison
    {q : Square} (hp : U₀ q = U₁ q) (x : D → ℂ) :
    roundGraphSpatialComplexFrame G φ v S f hf q
      (f (modelComparison T S q q (e.symm x))) =
        roundGraphSpatialComplexFrame G φ u T e he q x := by
  rw [roundGraphSpatialComplexFrame_apply, roundGraphSpatialComplexFrame_apply,
    f.symm_apply_apply, roundGraphSpatialCentreFrame_modelComparison G φ u v T S hp]
  rw [roundGraphSpatialMap_eq_of_straightened_eq G φ u v hp]

omit e f he hf

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedSpace ℝ H]
  [IsScalarTower ℝ ℂ H]
  (e f : (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] H)
  (he : ∀ x, e (StripProductTransport.modelStructure
    (u := heightGraphStripStraightenedMap G X Y φ u) x) = Complex.I • e x)
  (hf : ∀ x, f (StripProductTransport.modelStructure
    (u := heightGraphStripStraightenedMap G X Y φ v) x) = Complex.I • f x)
  (a : H ≃L[ℂ] (Dart E → ℂ))
  (C : (ChordInterval × ChordInterval) → H ≃L[ℂ] H)

/-- The first original strip frame in the common coordinates of the second,
with the actual axial comparison inverted. -/
def roundGraphSpatialAlignedFirstComplexFrame (q : Square) :
    (D → ℂ) ≃L[ℂ] (D → ℂ) :=
  ((a.symm.trans (C q).symm).trans a).trans
    (roundGraphSpatialComplexFrame G φ u T (e.trans (realComplexReadout a))
      (modelCoordinates_readout_intertwines e he a) q)

/-- Joint continuity is inherited from the actual original centre frame
and the actual inverse comparison on the square. -/
theorem continuous_roundGraphSpatialAlignedFirstComplexFrame_totalSpace
    (hCi : Continuous (fun z : Square × H ↦ (C z.1).symm z.2)) :
    Continuous (fun z : Square × (D → ℂ) ↦
      (⟨u.map z.1, roundGraphSpatialAlignedFirstComplexFrame G φ u T e he a C z.1 z.2⟩ :
        (sphereProductComplexTangentCore D).TotalSpace)) := by
  have hG := a.continuous.comp (hCi.comp
    (continuous_fst.prodMk (a.symm.continuous.comp continuous_snd)))
  exact (continuous_roundGraphSpatialComplexFrame_totalSpace G φ u T
    (e.trans (realComplexReadout a)) (modelCoordinates_readout_intertwines e he a)).comp
      (continuous_fst.prodMk hG)

/-- The inverse axial comparison aligns the two full complex frames at
any common straightened point. -/
theorem roundGraphSpatialAlignedFirstComplexFrame_eq_of_modelComparison
    {q : Square} (hp : U₀ q = U₁ q)
    (hC : ∀ x : Fibre, C q (e x) = f (modelComparison T S q q x)) :
    roundGraphSpatialAlignedFirstComplexFrame G φ u T e he a C q =
      roundGraphSpatialComplexFrame G φ v S (f.trans (realComplexReadout a))
        (modelCoordinates_readout_intertwines f hf a) q := by
  apply ContinuousLinearEquiv.ext
  funext x
  let y := a ((C q).symm (a.symm x))
  have hread : (f.trans (realComplexReadout a))
      (modelComparison T S q q ((e.trans (realComplexReadout a)).symm y)) = x := by
    change a (f (modelComparison T S q q (e.symm (a.symm y)))) = x
    rw [← hC]
    change a (C q (e (e.symm (a.symm (a ((C q).symm (a.symm x))))))) = x
    rw [a.symm_apply_apply, e.apply_symm_apply, (C q).apply_symm_apply, a.apply_symm_apply]
  have hc := roundGraphSpatialComplexFrame_modelComparison G φ u v T S
    (e.trans (realComplexReadout a)) (f.trans (realComplexReadout a))
    (modelCoordinates_readout_intertwines e he a) (modelCoordinates_readout_intertwines f hf a)
    hp y
  rw [hread] at hc
  exact hc.symm

/-- Certified matrix constancy and the midpoint comparison align the
original complex frames on both whole Hamiltonian chord faces. -/
theorem roundGraphSpatialAlignedFirstComplexFrame_eq_on_end_faces
    (hT : ∀ (d : Bool) (t : ChordInterval), T.matrixMap (endQ d t) = T.matrixMap (endQ d mid))
    (hS : ∀ (d : Bool) (t : ChordInterval), S.matrixMap (endQ d t) = S.matrixMap (endQ d mid))
    (hp : ∀ d : Bool, U₀ (endQ d mid) = U₁ (endQ d mid))
    (hC : ∀ (d : Bool) (t : ChordInterval) (x : Fibre),
      C (endQ d t) (e x) = f (modelComparison T S (endQ d mid) (endQ d mid) x))
    (d : Bool) (t : ChordInterval) :
    roundGraphSpatialAlignedFirstComplexFrame G φ u T e he a C (endQ d t) =
      roundGraphSpatialComplexFrame G φ v S (f.trans (realComplexReadout a))
        (modelCoordinates_readout_intertwines f hf a) (endQ d t) := by
  have hpq : U₀ (endQ d t) = U₁ (endQ d t) :=
    (map_eq_of_matrixMap_eq T (hT d t)).trans
      ((hp d).trans (map_eq_of_matrixMap_eq S (hS d t)).symm)
  apply roundGraphSpatialAlignedFirstComplexFrame_eq_of_modelComparison
    G φ u v T S e f he hf a C hpq
  intro x
  rw [hC, modelComparison_eq_of_matrixMap_eq T S (hT d t) (hS d t)]

/-- The first actual extending squared determinant frame in common coordinates. -/
def roundGraphSpatialCommonFirstDeterminantFrame
    (hCi : Continuous (fun z : Square × H ↦ (C z.1).symm z.2)) :
    C(Square, (squaredDeterminantCore (sphereProductComplexTangentCore D)).TotalSpace) :=
  squaredDeterminantFrame (sphereProductComplexTangentCore D) u.map
    (roundGraphSpatialAlignedFirstComplexFrame G φ u T e he a C)
    (continuous_roundGraphSpatialAlignedFirstComplexFrame_totalSpace G φ u T e he a C hCi)

/-- The second actual extending squared determinant frame in those same coordinates. -/
def roundGraphSpatialCommonSecondDeterminantFrame :
    C(Square, (squaredDeterminantCore (sphereProductComplexTangentCore D)).TotalSpace) :=
  squaredDeterminantFrame (sphereProductComplexTangentCore D) v.map
    (roundGraphSpatialComplexFrame G φ v S (f.trans (realComplexReadout a))
      (modelCoordinates_readout_intertwines f hf a))
    (continuous_roundGraphSpatialComplexFrame_totalSpace G φ v S
      (f.trans (realComplexReadout a)) (modelCoordinates_readout_intertwines f hf a))

@[simp]
theorem roundGraphSpatialCommonFirstDeterminantFrame_proj
    (hCi : Continuous (fun z : Square × H ↦ (C z.1).symm z.2)) (q : Square) :
    (roundGraphSpatialCommonFirstDeterminantFrame G φ u T e he a C hCi q).proj = u.map q := by
  exact squaredDeterminantFrame_proj _ _ _ _ q

@[simp]
theorem roundGraphSpatialCommonSecondDeterminantFrame_proj (q : Square) :
    (roundGraphSpatialCommonSecondDeterminantFrame G φ v S f hf a q).proj = v.map q := by
  exact squaredDeterminantFrame_proj _ _ _ _ q

/-- The first extending determinant frame never vanishes. -/
theorem roundGraphSpatialCommonFirstDeterminantFrame_ne_zero
    (hCi : Continuous (fun z : Square × H ↦ (C z.1).symm z.2)) (q : Square) :
    (roundGraphSpatialCommonFirstDeterminantFrame G φ u T e he a C hCi q).2 ≠ 0 :=
  squaredDeterminantFrameVector_ne_zero _ _ _ q

/-- The second extending determinant frame never vanishes. -/
theorem roundGraphSpatialCommonSecondDeterminantFrame_ne_zero (q : Square) :
    (roundGraphSpatialCommonSecondDeterminantFrame G φ v S f hf a q).2 ≠ 0 :=
  squaredDeterminantFrameVector_ne_zero _ _ _ q

/-- The two genuine extending determinant frames agree along the complete
original Hamiltonian chord faces. -/
theorem roundGraphSpatialCommonDeterminantFrames_eq_on_end_faces
    (hCi : Continuous (fun z : Square × H ↦ (C z.1).symm z.2))
    (hT : ∀ (d : Bool) (t : ChordInterval), T.matrixMap (endQ d t) = T.matrixMap (endQ d mid))
    (hS : ∀ (d : Bool) (t : ChordInterval), S.matrixMap (endQ d t) = S.matrixMap (endQ d mid))
    (hp : ∀ d : Bool, U₀ (endQ d mid) = U₁ (endQ d mid))
    (hC : ∀ (d : Bool) (t : ChordInterval) (x : Fibre),
      C (endQ d t) (e x) = f (modelComparison T S (endQ d mid) (endQ d mid) x))
    (d : Bool) (t : ChordInterval) :
    roundGraphSpatialCommonFirstDeterminantFrame G φ u T e he a C hCi (endQ d t) =
      roundGraphSpatialCommonSecondDeterminantFrame G φ v S f hf a (endQ d t) := by
  have hpq : U₀ (endQ d t) = U₁ (endQ d t) :=
    (map_eq_of_matrixMap_eq T (hT d t)).trans
      ((hp d).trans (map_eq_of_matrixMap_eq S (hS d t)).symm)
  apply TotalSpace.ext
  · exact roundGraphSpatialMap_eq_of_straightened_eq G φ u v hpq
  · apply heq_of_eq
    change LinearMap.det ((roundGraphSpatialAlignedFirstComplexFrame G φ u T e he a C
      (endQ d t)).toLinearEquiv : (D → ℂ) →ₗ[ℂ] (D → ℂ)) ^ 2 =
        LinearMap.det ((roundGraphSpatialComplexFrame G φ v S
          (f.trans (realComplexReadout a)) (modelCoordinates_readout_intertwines f hf a)
          (endQ d t)).toLinearEquiv : (D → ℂ) →ₗ[ℂ] (D → ℂ)) ^ 2
    rw [roundGraphSpatialAlignedFirstComplexFrame_eq_on_end_faces
      G φ u v T S e f he hf a C hT hS hp hC]

end JainFirst.Floer.V4
