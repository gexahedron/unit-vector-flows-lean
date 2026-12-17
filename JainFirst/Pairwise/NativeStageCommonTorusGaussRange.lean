module

public import JainFirst.Pairwise.NativeStageCommonTorusDeterminantData
import all JainFirst.Pairwise.NativeStageCommonTorusDeterminantData
public import TauCeti.Geometry.Manifold.MFDeriv.Pi
public import TauCeti.LinearAlgebra.Pi
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.Floer.V4.PairExistence.GraphBraneDeterminantSections
import all JainFirst.Unconditional.Polygon.Index.AmbientMaslov
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# Actual tangent ranges along the common inactive torus

SOURCE-ONLY, UNCOMPILED. The determinant-data import is a contained draft.
One fixed complex coordinate split separates active and inactive darts. The
actual native-stage and old all-torus differentials then have constant active
ranges and the SAME varying inactive circle range. Every differential identity
is derived from the literal original parametrizations. No desired Gauss-plane,
Maslov, numerical degree or index equality is assumed.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Pairwise.NativeStageCommonTorus

open Floer Floer.V4 GraphCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [Fintype E] [DecidableEq E]

abbrev StageActiveDart (s : Finset E) := {d : Dart E // d.1 ∈ s}

/-- Restrict the original complex coordinates to the two complementary
dart subsets. This equivalence is fixed before the common torus point. -/
def stageComplexSplit (s : Finset E) :
    (Dart E → ℂ) ≃L[ℂ]
      ((StageActiveDart s → ℂ) × (StageEquatorDart s → ℂ)) :=
  (LinearEquiv.piEquivPiSubtypeProd ℂ (fun d : Dart E ↦ d.1 ∈ s)
    (fun _ ↦ ℂ)).toContinuousLinearEquiv

theorem stageComplexSplit_apply (s : Finset E) (x : Dart E → ℂ) :
    stageComplexSplit s x = (fun d ↦ x d.val, fun d ↦ x d.val) := by
  change LinearEquiv.piEquivPiSubtypeProd ℂ (fun d : Dart E ↦ d.1 ∈ s)
    (fun _ : Dart E ↦ ℂ) x = _
  exact LinearEquiv.piEquivPiSubtypeProd_apply ℂ (fun d : Dart E ↦ d.1 ∈ s)
    (fun _ : Dart E ↦ ℂ) x

/-- The actual scalar complex sphere coordinate already used by the full
product atlas. -/
def stageScalarComplexCoordinate (x : UnitSphere) : OnePoint ℂ :=
  roundRiemannSphere.symm x

theorem contMDiff_stageScalarComplexCoordinate :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ stageScalarComplexCoordinate :=
  roundRiemannSphere.symm.contMDiff.of_le (by simp)

omit [DecidableEq E] in
theorem potentialSphereCoordinates_eq_stageScalarComplexCoordinate
    (x : Dart E → UnitSphere) (d : Dart E) :
    potentialSphereCoordinates (Dart E) x d = stageScalarComplexCoordinate (x d) := by
  rw [potentialSphereCoordinates_apply, stageScalarComplexCoordinate,
    roundRiemannSphere_symm_apply]

/-- One actual complex coordinate of the antidiagonal immersion. -/
def stageActiveComplexCoordinate (b : Bool) (x : UnitSphere) : OnePoint ℂ :=
  stageScalarComplexCoordinate (if b then -x else x)

theorem contMDiff_stageActiveComplexCoordinate (b : Bool) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (stageActiveComplexCoordinate b) := by
  cases b
  · exact contMDiff_stageScalarComplexCoordinate
  · exact contMDiff_stageScalarComplexCoordinate.comp contMDiff_neg_sphere

/-- The actual complex-coordinate circle immersion, with its original
physical round parametrization retained. -/
def stageInactiveComplexCoordinate (w : Circle) : OnePoint ℂ :=
  stageScalarComplexCoordinate (equatorBraneParam w)

theorem contMDiff_stageInactiveComplexCoordinate :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ stageInactiveComplexCoordinate :=
  contMDiff_stageScalarComplexCoordinate.comp contMDiff_equatorBraneParam

def stageInactiveComplexDerivative (w : Circle) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ :=
  mfderiv (𝓡 1) 𝓘(ℝ, ℂ) stageInactiveComplexCoordinate w

/-- The entire active block differential, at the same fixed original
antidiagonal point at every active edge. Both paired dart components share
the SAME native sphere tangent vector. -/
def fixedStageActiveComplexDerivative (s : Finset E) :
    ((↑s : Type) → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (StageActiveDart s → ℂ) :=
  ContinuousLinearMap.pi fun d ↦
    (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (stageActiveComplexCoordinate d.val.2) fixedActivePoint).comp
      (ContinuousLinearMap.proj ⟨d.val.1, d.property⟩)

def fixedStageActiveComplexPlane (s : Finset E) : Submodule ℝ (StageActiveDart s → ℂ) :=
  (fixedStageActiveComplexDerivative s).toLinearMap.range

/-- The shared actual inactive circle tangent block at the supplied point. -/
def commonInactiveComplexPlane (s : Finset E) (p : commonTorusCarrier s) :
    Submodule ℝ (StageEquatorDart s → ℂ) :=
  Submodule.pi Set.univ fun d ↦ (stageInactiveComplexDerivative (p d)).toLinearMap.range

private theorem complexPi_self_model (D : Type) [Fintype D] :
    ModelWithCorners.pi (fun _ : D ↦ 𝓘(ℝ, ℂ)) = 𝓘(ℝ, D → ℂ) := by
  ext1 <;> simp [ModelWithCorners.pi]

private theorem mfderiv_complexComponent {D A F H : Type} [Fintype D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {J : ModelWithCorners ℝ F H} [TopologicalSpace A] [ChartedSpace H A]
    {f : A → D → OnePoint ℂ} {p : A}
    (hf : MDifferentiableAt J 𝓘(ℝ, D → ℂ) f p) (d : D) (v : TangentSpace J p) :
    mfderiv J 𝓘(ℝ, ℂ) ((fun x : D → OnePoint ℂ ↦ x d) ∘ f) p v =
      mfderiv J 𝓘(ℝ, D → ℂ) f p v d := by
  have he := TauCeti.hasMFDerivAt_apply (I := fun _ : D ↦ 𝓘(ℝ, ℂ)) d (f p)
  rw [complexPi_self_model] at he
  rw [mfderiv_comp_apply p he.mdifferentiableAt hf, he.mfderiv] ; rfl

/-- The actual full native-stage immersion in the original product complex
coordinates. -/
def nativeStageComplexMap (s : Finset E) (q : NativeStageCarrier s) :
    Dart E → OnePoint ℂ := potentialSphereCoordinates (Dart E) (nativeStageParam s q)

private theorem nativeStageComplexMap_coordinate_active (s : Finset E)
    (e : E) (he : e ∈ s) (b : Bool) :
    (fun q : NativeStageCarrier s ↦ nativeStageComplexMap s q (e, b)) =
      stageActiveComplexCoordinate b ∘ (fun q : NativeStageCarrier s ↦ q.1 ⟨e, he⟩) := by
  funext q
  rw [nativeStageComplexMap, potentialSphereCoordinates_eq_stageScalarComplexCoordinate]
  simp only [nativeStageParam, dite_eq_left he, stageActiveComplexCoordinate,
    Function.comp_apply]

private theorem nativeStageComplexMap_coordinate_inactive (s : Finset E)
    (d : StageEquatorDart s) :
    (fun q : NativeStageCarrier s ↦ nativeStageComplexMap s q d.val) =
      stageInactiveComplexCoordinate ∘ (fun q : NativeStageCarrier s ↦ q.2 d) := by
  funext q
  rw [nativeStageComplexMap, potentialSphereCoordinates_eq_stageScalarComplexCoordinate]
  simp only [nativeStageParam, dite_eq_right d.property,
    stageInactiveComplexCoordinate, Function.comp_apply]

theorem nativeStageComplexMap_mfderiv_active (s : Finset E) (p : commonTorusCarrier s)
    (v : TangentSpace (nativeStageModel s) (commonCarrierInclusion s p))
    (e : E) (he : e ∈ s) (b : Bool) :
    mfderiv (nativeStageModel s) 𝓘(ℝ, Dart E → ℂ) (nativeStageComplexMap s)
        (commonCarrierInclusion s p) v (e, b) =
      mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (stageActiveComplexCoordinate b) fixedActivePoint (v.1 ⟨e, he⟩) := by
  let q := commonCarrierInclusion s p
  have hf : MDifferentiableAt (nativeStageModel s) 𝓘(ℝ, Dart E → ℂ)
      (nativeStageComplexMap s) q :=
    ((potentialSphereCoordinates (Dart E)).contMDiff.comp
      (contMDiff_nativeStageParam s)).mdifferentiableAt (by simp)
  have hc := mfderiv_complexComponent hf (e, b) v
  change mfderiv (nativeStageModel s) 𝓘(ℝ, ℂ)
    (fun q : NativeStageCarrier s ↦ nativeStageComplexMap s q (e, b)) q v = _ at hc
  rw [nativeStageComplexMap_coordinate_active s e he b] at hc
  have hev := (TauCeti.hasMFDerivAt_apply
    (I := fun _ : (↑s : Type) ↦ 𝓡 2) ⟨e, he⟩ q.1).comp q
      (hasMFDerivAt_fst (I := sphereProductModel (↑s : Type))
        (I' := ModelWithCorners.pi fun _ : StageEquatorDart s ↦ 𝓡 1) q)
  have h := mfderiv_comp_apply q
    ((contMDiff_stageActiveComplexCoordinate b).mdifferentiableAt (by simp))
    hev.mdifferentiableAt v
  rw [hev.mfderiv] at h
  exact hc.symm.trans h

theorem nativeStageComplexMap_mfderiv_inactive (s : Finset E) (p : commonTorusCarrier s)
    (v : TangentSpace (nativeStageModel s) (commonCarrierInclusion s p))
    (d : StageEquatorDart s) :
    mfderiv (nativeStageModel s) 𝓘(ℝ, Dart E → ℂ) (nativeStageComplexMap s)
        (commonCarrierInclusion s p) v d.val = stageInactiveComplexDerivative (p d) (v.2 d) := by
  let q := commonCarrierInclusion s p
  have hf : MDifferentiableAt (nativeStageModel s) 𝓘(ℝ, Dart E → ℂ)
      (nativeStageComplexMap s) q :=
    ((potentialSphereCoordinates (Dart E)).contMDiff.comp
      (contMDiff_nativeStageParam s)).mdifferentiableAt (by simp)
  have hc := mfderiv_complexComponent hf d.val v
  change mfderiv (nativeStageModel s) 𝓘(ℝ, ℂ)
    (fun q : NativeStageCarrier s ↦ nativeStageComplexMap s q d.val) q v = _ at hc
  rw [nativeStageComplexMap_coordinate_inactive s d] at hc
  have hev := (TauCeti.hasMFDerivAt_apply
    (I := fun _ : StageEquatorDart s ↦ 𝓡 1) d q.2).comp q
      (hasMFDerivAt_snd (I := sphereProductModel (↑s : Type))
        (I' := ModelWithCorners.pi fun _ : StageEquatorDart s ↦ 𝓡 1) q)
  have h := mfderiv_comp_apply q
    (contMDiff_stageInactiveComplexCoordinate.mdifferentiableAt (by simp))
    hev.mdifferentiableAt v
  rw [hev.mfderiv] at h
  exact hc.symm.trans h

/-- The true complete stage differential range splits into one fixed active
range and the actual varying inactive circle range. -/
theorem nativeStageComplexMap_range_map_stageComplexSplit (s : Finset E)
    (p : commonTorusCarrier s) :
    ((mfderiv (nativeStageModel s) 𝓘(ℝ, Dart E → ℂ) (nativeStageComplexMap s)
      (commonCarrierInclusion s p)).toLinearMap.range).map
        ((stageComplexSplit s).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      (fixedStageActiveComplexPlane s).prod (commonInactiveComplexPlane s p) := by
  ext w
  constructor
  · rintro ⟨x, ⟨v, rfl⟩, rfl⟩
    constructor
    · refine ⟨v.1, ?_⟩
      funext d
      change fixedStageActiveComplexDerivative s v.1 d = (stageComplexSplit s _).1 d
      rw [stageComplexSplit_apply]
      exact (nativeStageComplexMap_mfderiv_active s p v d.val.1 d.property d.val.2).symm
    · apply Submodule.mem_pi.2
      intro d _
      refine ⟨v.2 d, ?_⟩
      change stageInactiveComplexDerivative (p d) (v.2 d) = (stageComplexSplit s _).2 d
      rw [stageComplexSplit_apply]
      exact (nativeStageComplexMap_mfderiv_inactive s p v d).symm
  · rintro ⟨⟨a, ha⟩, hb⟩
    have hpre (d : StageEquatorDart s) : ∃ b,
        stageInactiveComplexDerivative (p d) b = w.2 d :=
      Submodule.mem_pi.1 hb d (Set.mem_univ d)
    choose b hb using hpre
    refine ⟨_, ⟨(a, b), rfl⟩, ?_⟩
    apply Prod.ext
    · funext d
      change (stageComplexSplit s _).1 d = w.1 d
      rw [stageComplexSplit_apply]
      exact (nativeStageComplexMap_mfderiv_active s p (a, b)
        d.val.1 d.property d.val.2).trans (congrFun ha d)
    · funext d
      change (stageComplexSplit s _).2 d = w.2 d
      rw [stageComplexSplit_apply]
      exact (nativeStageComplexMap_mfderiv_inactive s p (a, b) d).trans (hb d)

variable {V : Type} [Fintype V] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Read the actual torus carrier as its original product of circles. -/
@[no_expose] def originalTorusCircleParam (s : Finset E) (p : commonTorusCarrier s) : Dart E → Circle :=
  commonTorusOriginalTorusParam G φ s p

def commonTorusBasePoint (s : Finset E) : commonTorusCarrier s := fun _ ↦ 1

theorem originalTorusCircleParam_inactive (s : Finset E) (p : commonTorusCarrier s)
    (d : StageEquatorDart s) : originalTorusCircleParam G φ s p d.val = p d := by
  apply isEmbedding_equatorBraneParam.injective
  have h := congrFun (commonTorusOriginalTorusParam_embedding G φ s p) d.val
  change equatorBraneParam (originalTorusCircleParam G φ s p d.val) = commonTorusParam s p d.val at h
  exact h.trans (commonTorusParam_inactive s p d.val d.property)

theorem originalTorusCircleParam_active (s : Finset E) (p : commonTorusCarrier s)
    (d : StageActiveDart s) :
    originalTorusCircleParam G φ s p d.val =
      originalTorusCircleParam G φ s (commonTorusBasePoint s) d.val := by
  apply isEmbedding_equatorBraneParam.injective
  have hp := congrFun (commonTorusOriginalTorusParam_embedding G φ s p) d.val
  have hq := congrFun
    (commonTorusOriginalTorusParam_embedding G φ s (commonTorusBasePoint s)) d.val
  change equatorBraneParam (originalTorusCircleParam G φ s p d.val) = commonTorusParam s p d.val at hp
  change equatorBraneParam (originalTorusCircleParam G φ s (commonTorusBasePoint s) d.val) =
    commonTorusParam s (commonTorusBasePoint s) d.val at hq
  apply hp.trans
  apply Eq.trans _ hq.symm
  rcases d with ⟨⟨e, b⟩, he⟩
  cases b
  · rw [commonTorusParam_active_false s p e he,
      commonTorusParam_active_false s (commonTorusBasePoint s) e he]
  · rw [commonTorusParam_active_true s p e he,
      commonTorusParam_active_true s (commonTorusBasePoint s) e he]

/-- The actual all-torus active block is constant, since its physical active
coordinates are fixed. No explicit choice of circle angle is needed. -/
def fixedTorusActiveComplexPlane (s : Finset E) : Submodule ℝ (StageActiveDart s → ℂ) :=
  Submodule.pi Set.univ fun d ↦ (stageInactiveComplexDerivative
    (originalTorusCircleParam G φ s (commonTorusBasePoint s) d.val)).toLinearMap.range

def nativeTorusComplexMap (w : Dart E → Circle) : Dart E → OnePoint ℂ :=
  potentialSphereCoordinates (Dart E) (torusBraneParam w)

omit [DecidableEq E] in
theorem nativeTorusComplexMap_mfderiv_component (w : Dart E → Circle)
    (v : TangentSpace (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1) w) (d : Dart E) :
    mfderiv (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1) 𝓘(ℝ, Dart E → ℂ)
      nativeTorusComplexMap w v d = stageInactiveComplexDerivative (w d) (v d) := by
  have hf : MDifferentiableAt (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
      𝓘(ℝ, Dart E → ℂ) nativeTorusComplexMap w :=
    ((potentialSphereCoordinates (Dart E)).contMDiff.comp
      contMDiff_torusBraneParam).mdifferentiableAt (by simp)
  have hc := mfderiv_complexComponent hf d v
  have he : (fun q : Dart E → Circle ↦ nativeTorusComplexMap q d) =
      stageInactiveComplexCoordinate ∘ (fun q : Dart E → Circle ↦ q d) := by
    funext q
    rw [nativeTorusComplexMap, potentialSphereCoordinates_eq_stageScalarComplexCoordinate] ; rfl
  change mfderiv (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1) 𝓘(ℝ, ℂ)
    (fun q : Dart E → Circle ↦ nativeTorusComplexMap q d) w v = _ at hc
  rw [he] at hc
  have hev := TauCeti.hasMFDerivAt_apply (I := fun _ : Dart E ↦ 𝓡 1) d w
  have h := mfderiv_comp_apply w
    (contMDiff_stageInactiveComplexCoordinate.mdifferentiableAt (by simp))
    hev.mdifferentiableAt v
  rw [hev.mfderiv] at h
  exact hc.symm.trans h

/-- The actual native-stage chosen support witness is the actual common
stage carrier point, by injectivity of the original parametrization. -/
theorem commonTorusStagePlane_map_stageComplexSplit (s : Finset E)
    (p : commonTorusCarrier s) :
    (commonTorusStagePlane G φ s p).map
        ((stageComplexSplit s).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      (fixedStageActiveComplexPlane s).prod (commonInactiveComplexPlane s p) := by
  let z : (nativeStageBrane s).support :=
    ⟨commonTorusParam s p, (nativeStageBrane_support s).symm ▸ commonTorusParam_mem_stage s p⟩
  have hz : z.property.choose = commonCarrierInclusion s p :=
    (injective_nativeStageParam s) z.property.choose_spec
  change ((mfderiv (nativeStageModel s) 𝓘(ℝ, Dart E → ℂ) (nativeStageComplexMap s)
    z.property.choose).toLinearMap.range).map _ = _
  rw [hz]
  exact nativeStageComplexMap_range_map_stageComplexSplit s p

/-- The calibrated actual all-torus plane has the same inactive block as
the native stage and a fixed active block under the SAME fixed split. -/
theorem commonTorusOriginalTorusPlane_map_stageComplexSplit (s : Finset E)
    (p : commonTorusCarrier s) :
    (commonTorusOriginalTorusPlane G φ s p).map
        ((stageComplexSplit s).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      (fixedTorusActiveComplexPlane G φ s).prod (commonInactiveComplexPlane s p) := by
  let w := originalTorusCircleParam G φ s p
  change ((mfderiv (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1) 𝓘(ℝ, Dart E → ℂ)
    nativeTorusComplexMap w).toLinearMap.range).map _ = _
  ext x
  constructor
  · rintro ⟨y, ⟨v, rfl⟩, rfl⟩
    constructor
    · apply Submodule.mem_pi.2
      intro d _
      refine ⟨v d.val, ?_⟩
      have h := nativeTorusComplexMap_mfderiv_component w v d.val
      rw [show w d.val = originalTorusCircleParam G φ s (commonTorusBasePoint s) d.val from
        originalTorusCircleParam_active G φ s p d] at h
      change stageInactiveComplexDerivative
        (originalTorusCircleParam G φ s (commonTorusBasePoint s) d.val) (v d.val) =
          (stageComplexSplit s _).1 d
      rw [stageComplexSplit_apply]
      exact h.symm
    · apply Submodule.mem_pi.2
      intro d _
      refine ⟨v d.val, ?_⟩
      have h := nativeTorusComplexMap_mfderiv_component w v d.val
      rw [show w d.val = p d from originalTorusCircleParam_inactive G φ s p d] at h
      change stageInactiveComplexDerivative (p d) (v d.val) = (stageComplexSplit s _).2 d
      rw [stageComplexSplit_apply]
      exact h.symm
  · rintro ⟨ha, hb⟩
    have hpreA (d : StageActiveDart s) : ∃ a,
        stageInactiveComplexDerivative
          (originalTorusCircleParam G φ s (commonTorusBasePoint s) d.val) a = x.1 d :=
      Submodule.mem_pi.1 ha d (Set.mem_univ d)
    have hpreB (d : StageEquatorDart s) : ∃ b,
        stageInactiveComplexDerivative (p d) b = x.2 d :=
      Submodule.mem_pi.1 hb d (Set.mem_univ d)
    choose a ha using hpreA
    choose b hb using hpreB
    let v (d : Dart E) : EuclideanSpace ℝ (Fin 1) :=
      if h : d.1 ∈ s then a ⟨d, h⟩ else b ⟨d, h⟩
    refine ⟨_, ⟨v, rfl⟩, ?_⟩
    apply Prod.ext
    · funext d
      change (stageComplexSplit s _).1 d = x.1 d
      rw [stageComplexSplit_apply]
      have h := nativeTorusComplexMap_mfderiv_component w v d.val
      rw [show w d.val = originalTorusCircleParam G φ s (commonTorusBasePoint s) d.val from
        originalTorusCircleParam_active G φ s p d] at h
      simp only [v, dite_eq_left d.property] at h
      exact h.trans (ha d)
    · funext d
      change (stageComplexSplit s _).2 d = x.2 d
      rw [stageComplexSplit_apply]
      have h := nativeTorusComplexMap_mfderiv_component w v d.val
      rw [show w d.val = p d from originalTorusCircleParam_inactive G φ s p d] at h
      simp only [v, dite_eq_right d.property] at h
      exact h.trans (hb d)

end JainFirst.Pairwise.NativeStageCommonTorus
