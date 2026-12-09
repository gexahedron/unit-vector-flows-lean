module

public import JainFirst.Pairwise.NativeGraphModuli
public import JainFirst.Floer.Cards.PolygonRepeatedLabel

/-! Comparison of the common graph character with the product of the native
vertex characters. The comparison is on actual labelled classes; no reference
paths or endpoint gauges are chosen. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Classical TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.GraphCoefficients

open Floer NativeTorusWeights NativeTrineWeights
local notation "Zₘ" => ModuleCat.of ℤ ℤ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The actual two boundary labels at the all-equator stage. -/
abbrev baseLabels : Bool → Set (Ambient E) :=
  stripLabels G.vertexConstraint (edgeStage (∅ : Finset E))

/-- Every vertex projection carries both graph boundary conditions into the
corresponding native local boundary condition. -/
theorem vertexProjection_base_mapsTo (v : V) (b : Bool) :
    Set.MapsTo (TopCat.ofHom (vertexProjection G φ v)) (baseLabels G b) (nativeLabels b) := by
  cases b
  · exact vertexProjection_mem G φ v
  · intro x hx i
    have hh : ∀ e b, (x (e,b) : Vec3) 2 = 0 := by
      intro e b
      have he : ∀ b, (x (e,b) : Vec3) 2 = 0 := by simpa [edgeStage] using hx e
      exact he b
    change (trineSphereProjection i (vertexProjection G φ v x) : Vec3) 2 = 0
    change (((trineSphereProjection i).comp (vertexProjection G φ v)) x : Vec3) 2 = 0
    rw [vertexProjection_coordinate]
    exact hh _ _

/-- The actual pair projection at either retained boundary label. -/
def basePairProjection (v : V) (b : Bool) :
    TopPair.ofSubset (X := TopCat.of (Ambient E)) (baseLabels G b) ⟶ nativeLabelPair b :=
  TopPair.ofSubsetMap (TopCat.ofHom (vertexProjection G φ v))
    (vertexProjection_base_mapsTo G φ v b)

/-- Projection of the full open graph class to a native vertex factor. -/
def baseClassProjection (v : V) :
    PolygonClass (TopCat.of (Ambient E)) (baseLabels G) ⟶
      PolygonClass (TopCat.of TrineProduct) nativeLabels :=
  PolygonClass.map (X := TopCat.of (Ambient E)) (Y := TopCat.of TrineProduct) (baseLabels G) nativeLabels (TopCat.ofHom (vertexProjection G φ v)) id
    (vertexProjection_base_mapsTo G φ v)

/-- A projected single-label class is its ordinary relative homology image. -/
theorem baseClassProjection_disc (v : V) (b : Bool)
    (z : ↥((TopPair.ofSubset (X := TopCat.of (Ambient E)) (baseLabels G b)).singularHomology Zₘ 2)) :
    baseClassProjection G φ v (PolygonClass.disc (X := TopCat.of (Ambient E)) (baseLabels G) b z) =
      PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels b
        (TopPair.singularHomologyMap (basePairProjection G φ v b) Zₘ 2 z) := by
  exact ConcreteCategory.congr_hom
    (PolygonClass.map_disc (X := TopCat.of (Ambient E)) (Y := TopCat.of TrineProduct) (baseLabels G) nativeLabels
      (TopCat.ofHom (vertexProjection G φ v)) id (vertexProjection_base_mapsTo G φ v) b) z

/-- The vertex disc retains its original graph label. -/
theorem stageClassMap_disc_vertex (s : Finset E)
    (z : ↥((vertexPair G).singularHomology Zₘ 2)) :
    stageClassMap G s (PolygonClass.disc (X := TopCat.of (Ambient E))
      (stripLabels G.vertexConstraint (edgeStage s)) false z) =
      PolygonClass.disc (X := TopCat.of (Ambient E)) (labels G) none z := by
  have h := ConcreteCategory.congr_hom
    (PolygonClass.map_disc (X := TopCat.of (Ambient E)) (Y := TopCat.of (Ambient E)) (stripLabels G.vertexConstraint (edgeStage s)) (labels G)
      (𝟙 (TopCat.of (Ambient E))) (stageLabel s) (stageLabel_mapsTo G s) false) z
  have hp : PolygonClass.labelPairMap (X := TopCat.of (Ambient E)) (Y := TopCat.of (Ambient E)) (stripLabels G.vertexConstraint (edgeStage s))
      (labels G) (𝟙 (TopCat.of (Ambient E))) (stageLabel s) (stageLabel_mapsTo G s) false = 𝟙 _ :=
    TopPair.ofSubsetMap_id _
  rw [hp, TopPair.singularHomologyMap_id] at h
  exact h

/-- The stage disc retains its original graph label. -/
theorem stageClassMap_disc_stage (s : Finset E)
    (z : ↥((stagePair s).singularHomology Zₘ 2)) :
    stageClassMap G s (PolygonClass.disc (X := TopCat.of (Ambient E))
      (stripLabels G.vertexConstraint (edgeStage s)) true z) =
      PolygonClass.disc (X := TopCat.of (Ambient E)) (labels G) (some s) z := by
  have h := ConcreteCategory.congr_hom
    (PolygonClass.map_disc (X := TopCat.of (Ambient E)) (Y := TopCat.of (Ambient E)) (stripLabels G.vertexConstraint (edgeStage s)) (labels G)
      (𝟙 (TopCat.of (Ambient E))) (stageLabel s) (stageLabel_mapsTo G s) true) z
  have hp : PolygonClass.labelPairMap (X := TopCat.of (Ambient E)) (Y := TopCat.of (Ambient E)) (stripLabels G.vertexConstraint (edgeStage s))
      (labels G) (𝟙 (TopCat.of (Ambient E))) (stageLabel s) (stageLabel_mapsTo G s) true = 𝟙 _ :=
    TopPair.ofSubsetMap_id _
  rw [hp, TopPair.singularHomologyMap_id] at h
  exact h

/-- The native trine degree of a dart is the degree in its numbered vertex factor. -/
theorem vertexDartDegree_numbered (v : V) (i : Fin 3)
    (z : ↥((vertexPair G).singularHomology Zₘ 2)) :
    vertexDartDegree G φ (φ v i).val z =
      nativeTrineDoubleDegrees
        (TopPair.singularHomologyMap (basePairProjection G φ v false) Zₘ 2 z) i := by
  have key : ∀ (w : V) (_ : w = v) (hw : G.vertex (φ v i).val = w),
      nativeTrineDoubleDegrees
        (TopPair.singularHomologyMap (vertexPairProjection G φ w) Zₘ 2 z)
        ((φ w).symm ⟨(φ v i).val,hw⟩) =
      nativeTrineDoubleDegrees
        (TopPair.singularHomologyMap (basePairProjection G φ v false) Zₘ 2 z) i := by
    rintro w rfl hw
    change nativeTrineDoubleDegrees _ ((φ w).symm (φ w i)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  exact key _ (φ v i).property rfl

/-- The two pole maps commute with the actual vertex projection. -/
theorem basePairProjection_pole (v : V) (i : Fin 3) (k : Bool) :
    basePairProjection G φ v true ≫ nativeTorusPolePairMap i k =
      stagePolePairMap (∅ : Finset E) (φ v i).val.1 (by simp) (φ v i).val.2 k := by
  rw [basePairProjection, nativeTorusPolePairMap, ← TopPair.ofSubsetMap_comp]
  rotate_left
  · intro x hx
    change nativePole k ≠ trineSphereProjection i (vertexProjection G φ v x)
    intro hp
    have hh := vertexProjection_base_mapsTo G φ v true hx i
    change (trineSphereProjection i (vertexProjection G φ v x) : Vec3) 2 = 0 at hh
    rw [← hp, nativePole_height] at hh
    cases k <;> norm_num at hh
  unfold stagePolePairMap
  congr 1
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Prod.ext
  · rfl
  · exact congrArg (fun f : C(Ambient E, UnitSphere) ↦ f x)
      (vertexProjection_coordinate G φ v i)

/-- Pole degrees in a vertex factor are the corresponding literal dart-pole degrees. -/
theorem basePairProjection_poleDegree (v : V) (i : Fin 3) (k : Bool)
    (z : ↥((stagePair (∅ : Finset E)).singularHomology Zₘ 2)) :
    nativeTorusPoleDegree i k
      (TopPair.singularHomologyMap (basePairProjection G φ v true) Zₘ 2 z) =
      stagePoleDegree (∅ : Finset E) (φ v i).val.1 (by simp) (φ v i).val.2 k z := by
  have h := congrArg (fun p ↦ TopPair.singularHomologyMap p Zₘ 2 ≫ diagonalRelativeDegree)
    (basePairProjection_pole G φ v i k)
  rw [TopPair.singularHomologyMap_comp, Category.assoc] at h
  exact ConcreteCategory.congr_hom h z

/-- Regroup the dart monomials by their actual incident vertices. -/
theorem dart_monomial_product {K : Type} [Field K] (f : E → Kˣ) (a : Dart E → ℤ) :
    (∏ e, f e ^ (a (e,false) + a (e,true))) =
      ∏ v, ∏ i : Fin 3, f (φ v i).val.1 ^ a (φ v i).val := by
  let e : (Σ _ : V, Fin 3) ≃ Dart E :=
    (Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv G.vertex)
  have he := e.prod_comp (fun d : Dart E ↦ f d.1 ^ a d)
  rw [Fintype.prod_sigma, Fintype.prod_prod_type] at he
  simpa only [e, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
    Equiv.sigmaFiberEquiv_apply, Fin.prod_univ_two, Fintype.prod_bool, zpow_add, mul_comm] using he.symm

variable {K : Type} [Field K]

/-- The common graph evaluation after specializing the already constructed
integer exponents at the circulation. -/
def baseEvaluation (f : E → Kˣ) :
    PolygonClass (TopCat.of (Ambient E)) (baseLabels G) →ₗ[ℤ] Additive Kˣ :=
  (CanonicalDoubleWeights.sphereRootCharacter f).toIntLinearMap.comp (stageExponent G φ ∅)

/-- The product evaluation uses the same native character at every vertex,
with the inverse-circulation convention. -/
def vertexProductEvaluation (f : E → Kˣ) :
    PolygonClass (TopCat.of (Ambient E)) (baseLabels G) →ₗ[ℤ] Additive Kˣ :=
  ∑ v, (nativePolygonEvaluation (fun i ↦ (f (φ v i).val.1)⁻¹)).comp
    (baseClassProjection G φ v).hom

/-- The multiplicative product evaluation is the product of actual native
factor weights. -/
theorem vertexProductEvaluation_apply (f : E → Kˣ)
    (a : PolygonClass (TopCat.of (Ambient E)) (baseLabels G)) :
    (vertexProductEvaluation G φ f a).toMul =
      ∏ v, nativePolygonWeight (fun i ↦ (f (φ v i).val.1)⁻¹) (baseClassProjection G φ v a) := by
  simp only [vertexProductEvaluation, LinearMap.sum_apply, LinearMap.comp_apply,
    toMul_sum, nativePolygonWeight]

/-- The common graph character is the native vertex monomial on every
single-boundary relative class. -/
theorem baseEvaluation_disc_vertex (f : E → Kˣ)
    (z : ↥((vertexPair G).singularHomology Zₘ 2)) :
    (baseEvaluation G φ f
      (PolygonClass.disc (X := TopCat.of (Ambient E)) (baseLabels G) false z)).toMul =
      ∏ e, f e ^ (-(vertexDegrees G φ z e)) := by
  change stripWeight f (polygonExponent G φ
    (stageClassMap G ∅ (PolygonClass.disc
      (X := TopCat.of (Ambient E)) (baseLabels G) false z))) = _
  rw [stageClassMap_disc_vertex, polygonExponent_disc]
  rfl

/-- The all-equator disc has exactly the common graph pole-degree monomial. -/
theorem baseEvaluation_disc_torus (f : E → Kˣ)
    (z : ↥((stagePair (∅ : Finset E)).singularHomology Zₘ 2)) :
    (baseEvaluation G φ f
      (PolygonClass.disc (X := TopCat.of (Ambient E)) (baseLabels G) true z)).toMul =
      ∏ e, f e ^ (-(stageDegrees (∅ : Finset E) z e)) := by
  change stripWeight f (polygonExponent G φ
    (stageClassMap G ∅ (PolygonClass.disc
      (X := TopCat.of (Ambient E)) (baseLabels G) true z))) = _
  rw [stageClassMap_disc_stage, polygonExponent_disc]
  rfl

/-- The product and common graph evaluations agree on actual vertex discs. -/
theorem baseEvaluation_vertexProduct_disc_vertex (f : E → Kˣ)
    (z : ↥((vertexPair G).singularHomology Zₘ 2)) :
    baseEvaluation G φ f
      (PolygonClass.disc (X := TopCat.of (Ambient E)) (baseLabels G) false z) =
    vertexProductEvaluation G φ f
      (PolygonClass.disc (X := TopCat.of (Ambient E)) (baseLabels G) false z) := by
  apply (show Function.Injective (Additive.toMul : Additive Kˣ → Kˣ) from fun _ _ h ↦ h)
  rw [baseEvaluation_disc_vertex, vertexProductEvaluation_apply]
  simp_rw [baseClassProjection_disc, nativePolygonWeight, nativePolygonEvaluation_disc]
  change (∏ e, f e ^ (-(vertexDartDegree G φ (e,false) z + vertexDartDegree G φ (e,true) z))) =
    ∏ v, ∏ i : Fin 3, (f (φ v i).val.1)⁻¹ ^ nativeTrineDoubleDegrees
      (TopPair.singularHomologyMap (basePairProjection G φ v false) Zₘ 2 z) i
  have h := dart_monomial_product G φ f (fun d ↦ -vertexDartDegree G φ d z)
  calc
    _ = ∏ v, ∏ i : Fin 3, f (φ v i).val.1 ^ (-vertexDartDegree G φ (φ v i).val z) := by
      simpa only [neg_add] using h
    _ = _ := by
      apply Finset.prod_congr rfl
      intro v _
      apply Finset.prod_congr rfl
      intro i _
      simpa only [zpow_neg, inv_zpow] using
        congrArg (fun n : ℤ ↦ f (φ v i).val.1 ^ (-n))
          (vertexDartDegree_numbered G φ v i z)

/-- The product and common graph evaluations agree on actual all-equator discs. -/
theorem baseEvaluation_vertexProduct_disc_torus (f : E → Kˣ)
    (z : ↥((stagePair (∅ : Finset E)).singularHomology Zₘ 2)) :
    baseEvaluation G φ f
      (PolygonClass.disc (X := TopCat.of (Ambient E)) (baseLabels G) true z) =
    vertexProductEvaluation G φ f
      (PolygonClass.disc (X := TopCat.of (Ambient E)) (baseLabels G) true z) := by
  apply (show Function.Injective (Additive.toMul : Additive Kˣ → Kˣ) from fun _ _ h ↦ h)
  rw [baseEvaluation_disc_torus, vertexProductEvaluation_apply]
  simp_rw [baseClassProjection_disc, nativePolygonWeight, nativePolygonEvaluation_disc]
  change (∏ e, f e ^ (-(stageDegrees (∅ : Finset E) z e))) =
    ∏ v, ∏ i : Fin 3, (f (φ v i).val.1)⁻¹ ^ nativeTorusDegrees
      (TopPair.singularHomologyMap (basePairProjection G φ v true) Zₘ 2 z) i
  have h := dart_monomial_product G φ f (fun d ↦
    -(stagePoleDegree (∅ : Finset E) d.1 (by simp) d.2 false z +
      stagePoleDegree (∅ : Finset E) d.1 (by simp) d.2 true z))
  calc
    _ = ∏ e, f e ^ (-(stagePoleDegree ∅ e (by simp) false false z +
          stagePoleDegree ∅ e (by simp) false true z) +
        -(stagePoleDegree ∅ e (by simp) true false z +
          stagePoleDegree ∅ e (by simp) true true z)) := by
      apply Finset.prod_congr rfl
      intro e _
      congr 1
      simp only [stageDegrees, Finset.notMem_empty, dite_false]
      change -(stagePoleDegree ∅ e _ false false z + stagePoleDegree ∅ e _ false true z +
          stagePoleDegree ∅ e _ true false z + stagePoleDegree ∅ e _ true true z) = _
      ring
    _ = ∏ v, ∏ i : Fin 3, f (φ v i).val.1 ^
        (-(stagePoleDegree ∅ (φ v i).val.1 (by simp) (φ v i).val.2 false z +
          stagePoleDegree ∅ (φ v i).val.1 (by simp) (φ v i).val.2 true z)) := h
    _ = _ := by
      apply Finset.prod_congr rfl
      intro v _
      apply Finset.prod_congr rfl
      intro i _
      have hd : nativeTorusDegrees
          (TopPair.singularHomologyMap (basePairProjection G φ v true) Zₘ 2 z) i =
          stagePoleDegree ∅ (φ v i).val.1 (by simp) (φ v i).val.2 false z +
          stagePoleDegree ∅ (φ v i).val.1 (by simp) (φ v i).val.2 true z :=
        congrArg₂ (· + ·) (basePairProjection_poleDegree G φ v i false z)
          (basePairProjection_poleDegree G φ v i true z)
      simpa only [zpow_neg, inv_zpow] using
        congrArg (fun n : ℤ ↦ f (φ v i).val.1 ^ (-n)) hd.symm

/-- On every closed labelled graph class, the common graph character is the
product of the native vertex characters. -/
theorem baseEvaluation_vertexProduct_closed (f : E → Kˣ)
    (a : PolygonClass (TopCat.of (Ambient E)) (baseLabels G))
    (ha : PolygonClass.boundary (X := TopCat.of (Ambient E)) (baseLabels G) a = 0) :
    baseEvaluation G φ f a = vertexProductEvaluation G φ f a := by
  have hX : ((TopCat.toSSet.obj (TopCat.of (Ambient E))).chainComplex Zₘ).ExactAt 1 := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact ambient_homologyOne_zero
  apply PolygonClass.evaluations_agree_closed
    (X := TopCat.of (Ambient E)) (M := ModuleCat.of ℤ (Additive Kˣ))
    (baseLabels G) false hX (baseEvaluation G φ f) (vertexProductEvaluation G φ f) _ a ha
  intro b z
  cases b
  · exact baseEvaluation_vertexProduct_disc_vertex G φ f z
  · exact baseEvaluation_vertexProduct_disc_torus G φ f z

/-- Open classes with the same actual end chain have the same discrepancy
between the common graph evaluation and the product evaluation. -/
theorem baseEvaluation_vertexProduct_same_boundary (f : E → Kˣ)
    (a b : PolygonClass (TopCat.of (Ambient E)) (baseLabels G))
    (h : PolygonClass.boundary (X := TopCat.of (Ambient E)) (baseLabels G) a =
      PolygonClass.boundary (X := TopCat.of (Ambient E)) (baseLabels G) b) :
    baseEvaluation G φ f a - vertexProductEvaluation G φ f a =
      baseEvaluation G φ f b - vertexProductEvaluation G φ f b := by
  have hc : PolygonClass.boundary (X := TopCat.of (Ambient E)) (baseLabels G) (a-b) = 0 := by
    rw [map_sub, h, sub_self]
  have he := baseEvaluation_vertexProduct_closed G φ f (a-b) hc
  rw [map_sub, map_sub] at he
  exact sub_eq_sub_iff_add_eq_add.mpr
    ((sub_eq_sub_iff_add_eq_add.mp he).trans (add_comm _ _))

end JainFirst.Pairwise.GraphCoefficients
