module

public import JainFirst.Unconditional.CylindricalEndBlocks.Carriers
public import JainFirst.Pairwise.NativeCylindricalBrokenCharacters
public import JainFirst.Pairwise.NativeCylindricalBrokenCharactersRemaining
public import JainFirst.Pairwise.NativeCylindricalEndGraphNormalization
public import JainFirst.Pairwise.NativeStageDegreeArea
import all JainFirst.Pairwise.ClockedSquareCoefficientGauge
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
import all JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage
import all JainFirst.Pairwise.NativeCylindricalTraceIncomingPair
import all JainFirst.Pairwise.NativeCylindricalTraceSphereCoefficient
import all JainFirst.Pairwise.NativeGraphDegrees
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.StripQuotientClass
import all JainFirst.Floer.Cards.PolygonMapDisc

/-!
# Exact character restriction and derived endpoint gauges on all three cylindrical ends

Restricts the single global cylindrical labelled evaluation `movingEvaluation`
(`NativeCylindricalBroken.Characters`) along the literal full-dart fibre inclusions
`outgoingEndClassMap` (`k = 0`, all stages `s`) and `incomingEndClassMap` (`k = 1, 2`,
proper stages `edge ∉ s`), and proves:

1. **Exact lower disc character (`false`, all `k = 0, 1, 2`):** matches
   `imageBrane G.vertexConstraint moved movedHomotopy (branes G φ none)` (`lower-cylinder-weight--fibre-restriction`).
2. **Exact upper disc character (`true`, all `k = 0, 1, 2`, all edges `f : E`):** matches
   `nativeTraceEndUpperBrane G φ hR hsmall edge (endIndex edge s k)`:
   * untouched edges `f ≠ edge` via `NativeCylindricalBrokenCharactersRemaining`,
   * incoming torus `f = edge, k = 1` via linear planar `TopPair.Homotopy` along `im = 0, re < -WB.C`
     and `cylindricalTraceHalfMaslov_incoming` (`trace-character`),
   * incoming antidiagonal `f = edge, k = 2` via `antidiagonalSphere_absolute_surjective` and
     `cylindricalTraceHalfMaslov_incomingSphere`,
   * outgoing image sphere `f = edge, k = 0` via `nativeTraceSphereEndPairIso` and
     `cylindricalTraceHalfMaslov_outgoingSphere`.
3. **Derived endpoint gauges:** via `exists_clockedSquare_endpoint_gauge` on the simply connected
   ambient `Ambient E = Dart E → UnitSphere`, composed with `nativeTraceEndGlobalModuli_evaluation`
   (Hamiltonian flow gauge back to `Q.data p (endIndex edge s k)` using `member_timeOneHomeomorph_eq`),
   and composed with `nativeTraceEndFalseModuli_normalization` for both false ends (`k = 1, 2`)
   against the original unmoved `GraphCoefficients.polygonDegrees G φ` (`stageExponent G φ`).
4. **Multiplicative weight readback:** both literal paper-restriction equality and explicit
   generator-unit conjugation `w_cyl(q) = u(y) * w_end(q) * u(x)⁻¹` for `movingWeight`.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndBlocks

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.GraphCoefficients
  JainFirst.CoefficientTransport
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalBroken.Characters
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false

local instance endBlocksCharsVec3FactInst : Fact (Module.finrank ℝ Vec3 = 2 + 1) :=
  ⟨by simp [Vec3]⟩

local instance endBlocksCharsSphereManifoldInst : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

local instance endBlocksCharsProductManifoldInst {D : Type} [Fintype D] :
    IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-! ## Generic helper lemmas for pair maps and `stageDegrees` -/

section Helpers

private theorem spherePair_push_eq_of_homotopy {R : ℝ} (hR : 0 < R)
    (f g : antidiagonalPair ⟶ cylindricalTracePair hR)
    (H : TopCat.Homotopy (TopPair.Hom.fst f) (TopPair.Hom.fst g))
    (b : ↥(antidiagonalPair.singularHomology Zₘ 2)) :
    TopPair.singularHomologyMap f Zₘ 2 b = TopPair.singularHomologyMap g Zₘ 2 b := by
  obtain ⟨a, rfl⟩ := antidiagonalSphere_absolute_surjective b
  have hf := ConcreteCategory.congr_hom (TopPair.singularHomologyπ_naturality f Zₘ 2) a
  have hg := ConcreteCategory.congr_hom (TopPair.singularHomologyπ_naturality g Zₘ 2) a
  simp only [ModuleCat.comp_apply] at hf hg
  exact hf.symm.trans ((congrArg ((cylindricalTracePair hR).singularHomologyπ Zₘ 2)
    (ConcreteCategory.congr_hom
      (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor H Zₘ 2) a)).trans hg)

private def constantSliceHomotopy (z w : ℂ) :
    ContinuousMap.Homotopy (cylindricalTraceSphereSlice z) (cylindricalTraceSphereSlice w) where
  toFun p := ((1 - (p.1 : ℝ)) • z + (p.1 : ℝ) • w, p.2)
  continuous_toFun := by fun_prop
  map_zero_left _ := by simp [cylindricalTraceSphereSlice]
  map_one_left _ := by simp [cylindricalTraceSphereSlice]

private theorem stageDegrees_apply_mem {E : Type} [DecidableEq E]
    (s : Finset E) (B : ↥((stagePair s).singularHomology Zₘ 2)) (f : E) (hf : f ∈ s) :
    stageDegrees s B f = 2 * stageDiagonalDegree s f hf B := by
  erw [GraphCoefficients.stageDegrees, ModuleCat.ofHom_apply, LinearMap.pi_apply, dite_eq_left hf]
  rfl

private theorem stageDegrees_apply_notMem {E : Type} [DecidableEq E]
    (s : Finset E) (B : ↥((stagePair s).singularHomology Zₘ 2)) (f : E) (hf : f ∉ s) :
    stageDegrees s B f =
      stagePoleDegree s f hf false false B + stagePoleDegree s f hf false true B +
      stagePoleDegree s f hf true false B + stagePoleDegree s f hf true true B := by
  erw [GraphCoefficients.stageDegrees, ModuleCat.ofHom_apply, LinearMap.pi_apply, dite_eq_right hf]
  rfl

private theorem fin2Bool_sum (g : Fin 2 × Bool → ℤ) :
    ∑ v : Fin 2 × Bool, g v =
      g (0, false) + g (0, true) + g (1, false) + g (1, true) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fintype.sum_bool]
  ring

/-- Multiplicative identity converting an additive evaluation gauge into a unit-conjugation
identity for inverse-circulation `stripWeight`. -/
theorem stripWeight_neg_of_gauge {E K : Type} [Fintype E] [Field K] (f : E → Kˣ)
    {a b gx gy : E → ℤ} (h : a - b = gx - gy) :
    stripWeight f (-a) =
      stripWeight f gy * stripWeight f (-b) * (stripWeight f gx)⁻¹ := by
  have he : -a = gy + (-b) + (-gx) := by
    funext e
    have h' := congrFun h e
    simp only [Pi.sub_apply] at h'
    simp only [Pi.add_apply, Pi.neg_apply]
    omega
  rw [he]
  simp only [stripWeight, Pi.add_apply, Pi.neg_apply, zpow_add, zpow_neg,
    Finset.prod_mul_distrib, Finset.prod_inv_distrib]

/-- Equality of time-one homeomorphisms transfers `nativeTraceEndImageModuliEvaluation` across
`moduliTransport`. -/
theorem nativeTraceEndImageModuli_transport_eq {V E : Type} [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (edge : E)
    (P : StripData (sphereProductForm (Dart E)))
    (i : Finset E × Bool)
    {h : Ambient E ≃ₜ Ambient E}
    (H : ContinuousMap.Homotopic (ContinuousMap.id (Ambient E)) (h : C(Ambient E, Ambient E)))
    (hh : chordTimeOneHomeomorph P (sphereProductForm_isSymplectic (Dart E)) = h)
    {L₀ L₁ : Set (Ambient E)}
    (hL : chordFinalLower P G.vertexConstraint = L₀)
    (hU : nativeTraceEndUpperSupport hR hsmall edge i = L₁)
    (hMaps : ∀ b : Bool, MapsTo (𝟙 (TopCat.of (Ambient E))) (stripLabels L₀ L₁ b)
      (nativeTraceEndImageLabels G hR hsmall edge h (nativeTraceEndPairLabels i b)))
    {x y : HamiltonianChord P G.vertexConstraint (nativeTraceEndUpperSupport hR hsmall edge i)}
    (q : StripModuli (chordFinalFrameChord P (sphereProductForm_isSymplectic (Dart E)) x)
      (chordFinalFrameChord P (sphereProductForm_isSymplectic (Dart E)) y)) :
    nativeTraceEndImagePolygonDegrees G φ hR hsmall edge h H
        (PolygonClass.map (X := TopCat.of (Ambient E)) (Y := TopCat.of (Ambient E))
          (stripLabels L₀ L₁) (nativeTraceEndImageLabels G hR hsmall edge h)
          (𝟙 (TopCat.of (Ambient E))) (nativeTraceEndPairLabels i) hMaps
          (moduliTransport rfl hL hU q).polygonClass) =
      nativeTraceEndImageModuliEvaluation G φ hR hsmall edge P i q := by
  subst hL hU hh
  rfl

end Helpers

/-! ## Exact lower and upper disc character restrictions -/

section DiscCharacters

variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  (moved : Ambient E ≃ₜ Ambient E)
  (movedHomotopy : ContinuousMap.Homotopic (ContinuousMap.id (Ambient E))
    (moved : C(Ambient E, Ambient E)))
  {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)

/-- Restriction of the single global cylindrical evaluation `movingEvaluation` along any literal
full-dart fibre inclusion `fullEndClassMap`. -/
def fibreRestrictedEvaluation (s : Finset E) (prof : ℝ → ℝ) (x : ℝ)
    (L₁ : Set (Ambient E))
    (hU : NativeCylindricalDiagonal.Fibre.compactUpper hR (remainingStage edge s)
      (cobordismFixedPlanarParam prof x) = compactSupport edge L₁) :
    PolygonClass (TopCat.of (Ambient E)) (stripLabels (moved '' G.vertexConstraint) L₁)
      →ₗ[ℤ] (E → ℤ) :=
  (movingEvaluation G φ edge moved movedHomotopy hR hsmall s prof).comp
    (fullEndClassMap edge hR prof x (moved '' G.vertexConstraint) L₁ (remainingStage edge s) hU).hom

private theorem lower_fibre_comp_id {V E : Type} [Fintype E] [DecidableEq E]
    (G : Graph V E) (edge : E) (moved : Ambient E ≃ₜ Ambient E)
    {R : ℝ} (hR : 0 < R) (s : Finset E) (prof : ℝ → ℝ) (x : ℝ)
    (L₁ : Set (Ambient E))
    (hU : NativeCylindricalDiagonal.Fibre.compactUpper hR (remainingStage edge s)
      (cobordismFixedPlanarParam prof x) = compactSupport edge L₁) :
    TopPair.ofSubsetMap
        (B := moved '' G.vertexConstraint)
        (B' := cobordismFixedBoundaryLower prof (compactSupport edge (moved '' G.vertexConstraint)))
        (fullEndInclusion edge prof x)
        (fullEndInclusion_labels edge hR prof x (moved '' G.vertexConstraint) L₁
          (remainingStage edge s) hU false) ≫
      TopPair.ofSubsetMap
        (B := cobordismFixedBoundaryLower prof (compactSupport edge (moved '' G.vertexConstraint)))
        (B' := commonLowerLabel G edge moved)
        (𝟙 (TopCat.of (CylindricalTarget edge)))
        (movingLabels_mapsTo G edge moved hR s prof false) ≫
      commonLowerAssembly G edge moved ≫
      imageCylinderProjection G moved =
      𝟙 (imageLabelPair G moved none) := by
  apply TopPair.hom_ext_of_fst
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp,
    commonLowerAssembly_fst, TopPair.Hom.fst_id]
  apply TopCat.ext
  intro p
  have hι : TopPair.Hom.fst (TopPair.ofSubsetMap (fullEndInclusion edge prof x)
      (fullEndInclusion_labels edge hR prof x (moved '' G.vertexConstraint) L₁
        (remainingStage edge s) hU false)) p = fullEndInclusion edge prof x p :=
    ConcreteCategory.congr_hom (TopPair.ofSubsetMap_fst _ _) p
  have hj : ∀ z, TopPair.Hom.fst (TopPair.ofSubsetMap (𝟙 (TopCat.of (CylindricalTarget edge)))
      (movingLabels_mapsTo G edge moved hR s prof false)) z = z := fun z ↦
    ConcreteCategory.congr_hom (TopPair.ofSubsetMap_fst _ _) z
  have hp : ∀ z, TopPair.Hom.fst (imageCylinderProjection G moved) z = z.2 := fun z ↦ by
    dsimp only [imageCylinderProjection]
    exact ConcreteCategory.congr_hom (TopPair.ofSubsetMap_fst _ _) z
  exact (hp _).trans (congrArg Prod.snd
    (congrArg (originalCylinderAssembly edge) ((hj _).trans hι)) |>.trans
      (assemble_coordinates edge p))

/-- **Lower disc character (`lower-cylinder-weight--fibre-restriction`, all three ends):**
restricting `movingEvaluation` to any constant planar fibre `x` reproduces the exact transported
vertex brane character `imageBrane G.vertexConstraint moved movedHomotopy (branes G φ none)`. -/
theorem fibreRestrictedEvaluation_lower_disc (s : Finset E) (prof : ℝ → ℝ) (x : ℝ)
    (L₁ : Set (Ambient E))
    (hU : NativeCylindricalDiagonal.Fibre.compactUpper hR (remainingStage edge s)
      (cobordismFixedPlanarParam prof x) = compactSupport edge L₁)
    (B : ↥((TopPair.ofSubset (X := TopCat.of (Ambient E))
      (moved '' G.vertexConstraint)).singularHomology Zₘ 2)) :
    fibreRestrictedEvaluation G φ edge moved movedHomotopy hR hsmall s prof x L₁ hU
        (PolygonClass.disc (X := TopCat.of (Ambient E))
          (stripLabels (moved '' G.vertexConstraint) L₁) false B) =
      (imageBrane G.vertexConstraint moved movedHomotopy (branes G φ none)).evaluate B := by
  let Lsrc := stripLabels (moved '' G.vertexConstraint) L₁
  let Lmid := movingLabels G edge moved hR s prof
  let ι₀ : imageLabelPair G moved none ⟶
      TopPair.ofSubset (X := TopCat.of (CylindricalTarget edge)) (Lmid false) :=
    TopPair.ofSubsetMap (fullEndInclusion edge prof x)
      (fullEndInclusion_labels edge hR prof x (moved '' G.vertexConstraint) L₁
        (remainingStage edge s) hU false)
  let j₀ : TopPair.ofSubset (X := TopCat.of (CylindricalTarget edge)) (Lmid false) ⟶
      commonLowerPair G edge moved :=
    TopPair.ofSubsetMap (𝟙 (TopCat.of (CylindricalTarget edge)))
      (movingLabels_mapsTo G edge moved hR s prof false)
  have hmap₁ := ConcreteCategory.congr_hom
    (PolygonClass.map_disc (X := TopCat.of (Ambient E))
      (Y := TopCat.of (CylindricalTarget edge)) Lsrc Lmid
      (fullEndInclusion edge prof x) id
      (fullEndInclusion_labels edge hR prof x (moved '' G.vertexConstraint) L₁
        (remainingStage edge s) hU) false) B
  have hmap₂ := ConcreteCategory.congr_hom
    (PolygonClass.map_disc (X := TopCat.of (CylindricalTarget edge))
      (Y := TopCat.of (CylindricalTarget edge)) Lmid (commonLabels G edge moved hR s)
      (𝟙 (TopCat.of (CylindricalTarget edge))) id
      (movingLabels_mapsTo G edge moved hR s prof) false)
    (TopPair.singularHomologyMap ι₀ Zₘ 2 B)
  have hclass : movingClassMap G edge moved hR s prof
      (fullEndClassMap edge hR prof x (moved '' G.vertexConstraint) L₁ (remainingStage edge s) hU
        (PolygonClass.disc (X := TopCat.of (Ambient E)) Lsrc false B)) =
      PolygonClass.disc (X := TopCat.of (CylindricalTarget edge))
        (commonLabels G edge moved hR s) false
        (TopPair.singularHomologyMap j₀ Zₘ 2 (TopPair.singularHomologyMap ι₀ Zₘ 2 B)) :=
    (congrArg (movingClassMap G edge moved hR s prof) hmap₁).trans hmap₂
  have hlhs : fibreRestrictedEvaluation G φ edge moved movedHomotopy hR hsmall s prof x L₁ hU
      (PolygonClass.disc (X := TopCat.of (Ambient E)) Lsrc false B) =
      vertexDegrees G φ
        (TopPair.singularHomologyMap (imagePairIso G.vertexConstraint moved).inv Zₘ 2
          (TopPair.singularHomologyMap (imageCylinderProjection G moved) Zₘ 2
            (TopPair.singularHomologyMap (commonLowerAssembly G edge moved) Zₘ 2
              (TopPair.singularHomologyMap j₀ Zₘ 2
                (TopPair.singularHomologyMap ι₀ Zₘ 2 B))))) :=
    (congrArg (cylindricalPolygonDegrees G φ edge moved movedHomotopy hR hsmall s) hclass).trans
      (cylindricalPolygonDegrees_lower_disc G φ edge moved movedHomotopy hR hsmall s _)
  have hrhs : (imageBrane G.vertexConstraint moved movedHomotopy (branes G φ none)).evaluate B =
      vertexDegrees G φ
        (TopPair.singularHomologyMap (imagePairIso G.vertexConstraint moved).inv Zₘ 2 B) :=
    (imageBrane_evaluate G.vertexConstraint moved movedHomotopy (branes G φ none) B).trans
      (branes_evaluate G φ none _)
  have hhom : TopPair.singularHomologyMap (imageCylinderProjection G moved) Zₘ 2
      (TopPair.singularHomologyMap (commonLowerAssembly G edge moved) Zₘ 2
        (TopPair.singularHomologyMap j₀ Zₘ 2
          (TopPair.singularHomologyMap ι₀ Zₘ 2 B))) = B := by
    have hcomp := lower_fibre_comp_id G edge moved hR s prof x L₁ hU
    have hm : TopPair.singularHomologyMap ι₀ Zₘ 2 ≫
        TopPair.singularHomologyMap j₀ Zₘ 2 ≫
        TopPair.singularHomologyMap (commonLowerAssembly G edge moved) Zₘ 2 ≫
        TopPair.singularHomologyMap (imageCylinderProjection G moved) Zₘ 2 =
        TopPair.singularHomologyMap (𝟙 (imageLabelPair G moved none)) Zₘ 2 := by
      have h0 := congrArg (fun m ↦ TopPair.singularHomologyMap m Zₘ 2) hcomp
      rw [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp,
        TopPair.singularHomologyMap_comp] at h0
      exact h0
    exact ConcreteCategory.congr_hom (hm.trans (TopPair.singularHomologyMap_id _ Zₘ 2)) B
  exact hlhs.trans ((congrArg (fun c ↦ vertexDegrees G φ
    (TopPair.singularHomologyMap (imagePairIso G.vertexConstraint moved).inv Zₘ 2 c)) hhom).trans
    hrhs.symm)

/-- Helper pushing an upper disc along `fibreRestrictedEvaluation` to `actualUpperDegrees`. -/
private theorem fibreRestrictedEvaluation_upper_disc_eq (s : Finset E) (prof : ℝ → ℝ) (x : ℝ)
    (L₁ : Set (Ambient E))
    (hU : NativeCylindricalDiagonal.Fibre.compactUpper hR (remainingStage edge s)
      (cobordismFixedPlanarParam prof x) = compactSupport edge L₁)
    (B : ↥((TopPair.ofSubset (X := TopCat.of (Ambient E)) L₁).singularHomology Zₘ 2)) :
    fibreRestrictedEvaluation G φ edge moved movedHomotopy hR hsmall s prof x L₁ hU
        (PolygonClass.disc (X := TopCat.of (Ambient E))
          (stripLabels (moved '' G.vertexConstraint) L₁) true B) =
      actualUpperDegrees edge hR hsmall s
        (TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (B := L₁) (B' := cobordismFixedBoundaryUpper hR (remainingStage edge s))
            (fullEndInclusion edge prof x)
            (fullEndInclusion_labels edge hR prof x (moved '' G.vertexConstraint) L₁
              (remainingStage edge s) hU true)) Zₘ 2 B) := by
  let Lsrc := stripLabels (moved '' G.vertexConstraint) L₁
  let Lmid := movingLabels G edge moved hR s prof
  have hmap := ConcreteCategory.congr_hom
    (PolygonClass.map_disc (X := TopCat.of (Ambient E))
      (Y := TopCat.of (CylindricalTarget edge)) Lsrc Lmid
      (fullEndInclusion edge prof x) id
      (fullEndInclusion_labels edge hR prof x (moved '' G.vertexConstraint) L₁
        (remainingStage edge s) hU) true) B
  change movingEvaluation G φ edge moved movedHomotopy hR hsmall s prof
    (fullEndClassMap edge hR prof x (moved '' G.vertexConstraint) L₁ (remainingStage edge s) hU
      (PolygonClass.disc (X := TopCat.of (Ambient E)) Lsrc true B)) = _
  erw [hmap]
  exact movingEvaluation_upper_disc G φ edge moved movedHomotopy hR hsmall s prof _

/-- Untouched-edge upper disc equality (`f ≠ edge`) whenever `L₁ = edgeStage s'` and
`f ∈ s' ↔ f ∈ s`. -/
private theorem upper_remaining_stage_eq (s s' : Finset E) (prof : ℝ → ℝ) (x : ℝ)
    (hU : NativeCylindricalDiagonal.Fibre.compactUpper hR (remainingStage edge s)
      (cobordismFixedPlanarParam prof x) = compactSupport edge (edgeStage s'))
    (B : ↥((stagePair s').singularHomology Zₘ 2)) (f : E) (hf : f ≠ edge)
    (hmem : f ∈ s' ↔ f ∈ s) :
    actualUpperDegrees edge hR hsmall s
        (TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (B := edgeStage s')
            (B' := cobordismFixedBoundaryUpper hR (remainingStage edge s))
            (fullEndInclusion edge prof x)
            (fullEndInclusion_labels edge hR prof x (moved '' G.vertexConstraint) (edgeStage s')
              (remainingStage edge s) hU true)) Zₘ 2 B) f =
      stageDegrees s' B f := by
  let ι₁ : stagePair s' ⟶ actualUpperPair edge hR s :=
    TopPair.ofSubsetMap (fullEndInclusion edge prof x)
      (fullEndInclusion_labels edge hR prof x (moved '' G.vertexConstraint) (edgeStage s')
        (remainingStage edge s) hU true)
  by_cases hs : f ∈ s
  · have hs' : f ∈ s' := hmem.mpr hs
    rw [actualUpperDegrees_remaining_diagonal edge hR s hsmall _ f hf hs,
      stageDegrees_apply_mem s' B f hs']
    apply congrArg (fun z : ℤ ↦ 2 * z)
    have hpair : ι₁ ≫ remainingDiagonalPair edge hR s f hf hs =
        stageDiagonalPairMap s' f hs' := by
      apply TopPair.hom_ext_of_fst
      rw [TopPair.Hom.fst_comp]
      dsimp only [ι₁, remainingDiagonalPair, stageDiagonalPairMap]
      erw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
      apply TopCat.ext
      intro p
      rfl
    change ((TopPair.singularHomologyMap ι₁ Zₘ 2 ≫
      TopPair.singularHomologyMap (remainingDiagonalPair edge hR s f hf hs) Zₘ 2) ≫
      diagonalRelativeDegree) B = _
    rw [← TopPair.singularHomologyMap_comp, hpair]
    rfl
  · have hs' : f ∉ s' := fun h ↦ hs (hmem.mp h)
    rw [actualUpperDegrees_remaining_poles edge hR s hsmall _ f hf hs,
      stageDegrees_apply_notMem s' B f hs']
    have hp (b k : Bool) : remainingPoleDegree edge hR s f hf hs b k
        (TopPair.singularHomologyMap ι₁ Zₘ 2 B) = stagePoleDegree s' f hs' b k B := by
      have hpair : ι₁ ≫ remainingPolePair edge hR s f hf hs b k =
          stagePolePairMap s' f hs' b k := by
        apply TopPair.hom_ext_of_fst
        rw [TopPair.Hom.fst_comp]
        dsimp only [ι₁, remainingPolePair, stagePolePairMap]
        erw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
        apply TopCat.ext
        intro p
        rfl
      change ((TopPair.singularHomologyMap ι₁ Zₘ 2 ≫
        TopPair.singularHomologyMap (remainingPolePair edge hR s f hf hs b k) Zₘ 2) ≫
        diagonalRelativeDegree) B = _
      rw [← TopPair.singularHomologyMap_comp, hpair]
      rfl
    rw [hp, hp, hp, hp]

/-- Project an inactive selected edge `edge ∉ s` from `stagePair s` to `equatorTorusPair 2`. -/
def stageTorusPairMap (s : Finset E) (he : edge ∉ s) :
    stagePair s ⟶ equatorTorusPair 2 :=
  TopPair.ofSubsetMap
    (TopCat.ofHom
      ⟨fun p : Ambient E ↦
          ![OnePoint.homeomorphSphere.symm (p (edge, false)),
            OnePoint.homeomorphSphere.symm (p (edge, true))],
        continuous_pi fun i ↦ by
          fin_cases i
          · exact OnePoint.homeomorphSphere.symm.continuous.comp (continuous_apply (edge, false))
          · exact OnePoint.homeomorphSphere.symm.continuous.comp (continuous_apply (edge, true))⟩)
    (fun p hp ↦ (mem_equatorTorus_iff).2 fun i ↦ by
      fin_cases i
      · exact stageEquatorCoordinate_mapsTo s edge he false hp
      · exact stageEquatorCoordinate_mapsTo s edge he true hp)

/-- **Incoming torus upper disc character (`k = 1`, `edge ∉ s`, `trace-character`):**
matches `stageDegrees s` on EVERY edge `f : E` (both `f = edge` and `f ≠ edge`). -/
theorem incoming_torus_upper_disc (W : NativeCylindricalTestWindow hR)
    (s : Finset E) (he : edge ∉ s)
    (B : ↥((stagePair s).singularHomology Zₘ 2)) :
    fibreRestrictedEvaluation G φ edge moved movedHomotopy hR hsmall s
        W.incomingProfile W.torusCrossing (edgeStage s)
        (incoming_compactUpper edge W s he 0)
        (PolygonClass.disc (X := TopCat.of (Ambient E))
          (stripLabels (moved '' G.vertexConstraint) (edgeStage s)) true B) =
      stageDegrees s B := by
  rw [fibreRestrictedEvaluation_upper_disc_eq]
  let ι₁ : stagePair s ⟶ actualUpperPair edge hR s :=
    TopPair.ofSubsetMap (fullEndInclusion edge W.incomingProfile W.torusCrossing)
      (fullEndInclusion_labels edge hR W.incomingProfile W.torusCrossing
        (moved '' G.vertexConstraint) (edgeStage s) (remainingStage edge s)
        (incoming_compactUpper edge W s he 0) true)
  funext f
  by_cases hf : f = edge
  · subst f
    rw [actualUpperDegrees_selected, stageDegrees_apply_notMem s B edge he]
    let him_pos : 0 < horizontalTraceRotation.im := horizontalTraceRotation_im_pos
    let q : ℝ := max (5 * R) (W.C / (2 * horizontalTraceRotation.im)) + 1
    have hq : 5 * R < q := by
      dsimp only [q]
      linarith [le_max_left (5 * R) (W.C / (2 * horizontalTraceRotation.im))]
    let c : ℂ := cobordismFixedPlanarParam W.incomingProfile W.torusCrossing
    let w : ℂ := cylindricalTraceIncomingPlanar q
    have hc_re : c.re < -W.C := by
      have hmem := W.torusCrossing_mem
      have hcre : c.re = W.torusCrossing := cobordismFixedPlanarParam_re _ _
      linarith [hmem.2]
    have hc_im : c.im = 0 := by
      rw [cobordismFixedPlanarParam_im, ((W.torus_level_iff _).mpr rfl)]
    have hw_re : w.re < -W.C := by
      have hq' : W.C / (2 * horizontalTraceRotation.im) < q := by
        dsimp only [q]
        linarith [le_max_right (5 * R) (W.C / (2 * horizontalTraceRotation.im))]
      have h2 : 0 < 2 * horizontalTraceRotation.im := by linarith
      have hmul : W.C < 2 * horizontalTraceRotation.im * q := by
        have := (div_lt_iff₀ h2).mp hq'
        linarith
      change ((-2 * horizontalTraceRotation.im) • (q : ℂ)).re < -W.C
      simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      linarith
    have hw_im : w.im = 0 := by
      change ((-2 * horizontalTraceRotation.im) • (q : ℂ)).im = 0
      simp [Complex.real_smul]
    let g₀ : stagePair s ⟶ cylindricalTracePair hR := ι₁ ≫ upperTraceProjection edge hR s
    let g₁ : stagePair s ⟶ cylindricalTracePair hR :=
      stageTorusPairMap edge s he ≫
        (cylindricalTraceIncomingSlicePair hR hsmall hq ≫
          cylindricalTraceIncomingPairMap hR hsmall hq)
    let Hmap : C(unitInterval × Ambient E, ℂ × (UnitSphere × UnitSphere)) :=
      ⟨fun z ↦ ((1 - (z.1 : ℝ)) • c + (z.1 : ℝ) • w, (z.2 (edge, false), z.2 (edge, true))),
        by fun_prop⟩
    have Hmem (t : unitInterval) (p : edgeStage s) : Hmap (t, p.val) ∈ cylindricalTrace hR := by
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hre : (Hmap (t, p.val)).1.re < -W.C := by
        change ((1 - (t : ℝ)) • c + (t : ℝ) • w).re < -W.C
        rw [Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
        by_cases ht : (t : ℝ) = 0
        · rw [ht]; linarith [hc_re]
        · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
          have h1 : (1 - (t : ℝ)) * c.re ≤ (1 - (t : ℝ)) * (-W.C) :=
            mul_le_mul_of_nonneg_left hc_re.le (sub_nonneg.mpr ht1)
          have h2 : (t : ℝ) * w.re < (t : ℝ) * (-W.C) :=
            mul_lt_mul_of_pos_left hw_re htpos
          linarith
      have him : (Hmap (t, p.val)).1.im = 0 := by
        change ((1 - (t : ℝ)) • c + (t : ℝ) • w).im = 0
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, hc_im, hw_im, mul_zero, add_zero]
      have hstage : ∀ b, (p.val (edge, b) : Vec3) 2 = 0 := by
        simpa [he] using p.property edge
      exact (W.left _ hre).2 (Or.inl ⟨him, hstage false, hstage true⟩)
    have hg₀_fst (p : Ambient E) :
        TopPair.Hom.fst g₀ p = (c, (p (edge, false), p (edge, true))) := by
      dsimp only [g₀, ι₁]
      rw [TopPair.Hom.fst_comp, TopCat.comp_app, upperTraceProjection_fst,
        TopPair.ofSubsetMap_fst]
      erw [TopCat.ofHom_apply, fullEndInclusion_apply]
      rfl
    have hg₁_fst (p : Ambient E) :
        TopPair.Hom.fst g₁ p = (w, (p (edge, false), p (edge, true))) := by
      dsimp only [g₁]
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopCat.comp_app, TopCat.comp_app]
      have hinc : ∀ z, TopPair.Hom.fst (cylindricalTraceIncomingPairMap hR hsmall hq) z = z :=
        fun _ ↦ rfl
      rw [hinc, cylindricalTraceIncomingSlicePair_fst]
      have hst : TopPair.Hom.fst (stageTorusPairMap edge s he) p =
          ![OnePoint.homeomorphSphere.symm (p (edge, false)),
            OnePoint.homeomorphSphere.symm (p (edge, true))] := by
        dsimp only [stageTorusPairMap]
        rw [TopPair.ofSubsetMap_fst]; rfl
      rw [hst]
      simp [w]
    let HP : TopPair.Homotopy g₀ g₁ :=
      { fst :=
          { toFun := Hmap
            continuous_toFun := Hmap.continuous
            map_zero_left := fun p ↦ by
              rw [hg₀_fst]
              simp [Hmap]
            map_one_left := fun p ↦ by
              rw [hg₁_fst]
              simp [Hmap] }
        snd :=
          { toFun := fun z ↦ ⟨Hmap (z.1, z.2.val), Hmem z.1 z.2⟩
            continuous_toFun := Continuous.subtype_mk
              (Hmap.continuous.comp (continuous_fst.prodMk
                (continuous_subtype_val.comp continuous_snd))) _
            map_zero_left := fun p ↦ by
              apply Subtype.ext
              have hw : ((TopPair.Hom.snd g₀ p).val) = TopPair.Hom.fst g₀ p.val :=
                TopPair.Hom.w_apply g₀ p
              change Hmap (0, p.val) = (TopPair.Hom.snd g₀ p).val
              rw [hw, hg₀_fst]; simp [Hmap]
            map_one_left := fun p ↦ by
              apply Subtype.ext
              have hw : ((TopPair.Hom.snd g₁ p).val) = TopPair.Hom.fst g₁ p.val :=
                TopPair.Hom.w_apply g₁ p
              change Hmap (1, p.val) = (TopPair.Hom.snd g₁ p).val
              rw [hw, hg₁_fst]; simp [Hmap] }
        w := by
          apply TopCat.ext
          intro z
          rfl }
    have hh := ConcreteCategory.congr_hom (HP.congr_singularHomologyMap Zₘ 2) B
    have hcomp₀ : TopPair.singularHomologyMap g₀ Zₘ 2 B =
        TopPair.singularHomologyMap (upperTraceProjection edge hR s) Zₘ 2
          (TopPair.singularHomologyMap ι₁ Zₘ 2 B) := by
      dsimp only [g₀]
      rw [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply]
    have hcomp₁ : TopPair.singularHomologyMap g₁ Zₘ 2 B =
        cylindricalTraceModelPush hR hsmall hq
          (TopPair.singularHomologyMap (stageTorusPairMap edge s he) Zₘ 2 B) := by
      dsimp only [g₁, cylindricalTraceModelPush]
      rw [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply]
    rw [← hcomp₀, hh, hcomp₁, cylindricalTraceHalfMaslov_incoming hR hsmall hq, fin2Bool_sum]
    have hproj (i : Fin 2) (k : Bool) :
        torusHemisphereDegree (i, k)
          (TopPair.singularHomologyMap (stageTorusPairMap edge s he) Zₘ 2 B) =
        stagePoleDegree s edge he (decide (i = 1)) k B := by
      have hp : stageTorusPairMap edge s he ≫ equatorTorusProjection i =
          stageEquatorPairMap s edge he (decide (i = 1)) := by
        apply TopPair.hom_ext_of_fst
        rw [TopPair.Hom.fst_comp]
        dsimp only [stageTorusPairMap, equatorTorusProjection, stageEquatorPairMap]
        erw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
        apply TopCat.ext
        intro p
        fin_cases i <;> rfl
      rw [← stageEquatorDegree_eq_stagePoleDegree s edge he (decide (i = 1)) k]
      change ((TopPair.singularHomologyMap (stageTorusPairMap edge s he) Zₘ 2 ≫
        TopPair.singularHomologyMap (equatorTorusProjection i) Zₘ 2) ≫ hemisphereDegree k) B = _
      rw [← TopPair.singularHomologyMap_comp, hp]
    rw [hproj 0 false, hproj 0 true, hproj 1 false, hproj 1 true]
    rfl
  · exact upper_remaining_stage_eq G edge moved hR hsmall s s W.incomingProfile W.torusCrossing
      (incoming_compactUpper edge W s he 0) B f hf Iff.rfl

/-- **Incoming antidiagonal upper disc character (`k = 2`, `edge ∉ s`, `trace-character`):**
matches `stageDegrees (insert edge s)` on EVERY edge `f : E`. -/
theorem incoming_anti_upper_disc (W : NativeCylindricalTestWindow hR)
    (s : Finset E) (he : edge ∉ s)
    (B : ↥((stagePair (insert edge s)).singularHomology Zₘ 2)) :
    fibreRestrictedEvaluation G φ edge moved movedHomotopy hR hsmall s
        W.incomingProfile W.antidiagonalCrossing (edgeStage (insert edge s))
        (incoming_compactUpper edge W s he 1)
        (PolygonClass.disc (X := TopCat.of (Ambient E))
          (stripLabels (moved '' G.vertexConstraint) (edgeStage (insert edge s))) true B) =
      stageDegrees (insert edge s) B := by
  rw [fibreRestrictedEvaluation_upper_disc_eq]
  let ι₁ : stagePair (insert edge s) ⟶ actualUpperPair edge hR s :=
    TopPair.ofSubsetMap (fullEndInclusion edge W.incomingProfile W.antidiagonalCrossing)
      (fullEndInclusion_labels edge hR W.incomingProfile W.antidiagonalCrossing
        (moved '' G.vertexConstraint) (edgeStage (insert edge s)) (remainingStage edge s)
        (incoming_compactUpper edge W s he 1) true)
  funext f
  by_cases hf : f = edge
  · subst f
    have hmem : edge ∈ insert edge s := Finset.mem_insert_self edge s
    rw [actualUpperDegrees_selected, stageDegrees_apply_mem (insert edge s) B edge hmem]
    let c : ℂ := cobordismFixedPlanarParam W.incomingProfile W.antidiagonalCrossing
    have hc_re : c.re < -W.C := by
      have hcre : c.re = W.antidiagonalCrossing := cobordismFixedPlanarParam_re _ _
      linarith [W.antidiagonalCrossing_mem.2]
    have hc_im : c.im = 8 * R * horizontalTraceRotation.im := by
      rw [cobordismFixedPlanarParam_im, ((W.antidiagonal_level_iff _).mpr rfl)]
    let fc : antidiagonalPair ⟶ cylindricalTracePair hR :=
      TopPair.ofHom (TopCat.ofHom (cylindricalTraceSphereSlice c))
        (TopCat.ofHom ⟨fun p : UnitSphere ↦
          ⟨(c, p, -p), (W.left _ hc_re).2 (Or.inr ⟨hc_im, by simp⟩)⟩, by fun_prop⟩)
        (by ext; rfl)
    have hfac : ι₁ ≫ upperTraceProjection edge hR s =
        stageAntidiagonalPairMap (insert edge s) edge hmem ≫ fc := by
      apply TopPair.hom_ext_of_fst
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, upperTraceProjection_fst]
      dsimp only [ι₁]
      rw [TopPair.ofSubsetMap_fst]
      apply TopCat.ext
      intro p
      rw [TopCat.comp_app, TopCat.comp_app]
      erw [TopCat.ofHom_apply, fullEndInclusion_apply]
    have hpush : TopPair.singularHomologyMap (upperTraceProjection edge hR s) Zₘ 2
        (TopPair.singularHomologyMap ι₁ Zₘ 2 B) =
        TopPair.singularHomologyMap (cylindricalTraceIncomingSpherePairMap hR hsmall) Zₘ 2
          (TopPair.singularHomologyMap (stageAntidiagonalPairMap (insert edge s) edge hmem)
            Zₘ 2 B) := by
      calc
        _ = TopPair.singularHomologyMap (ι₁ ≫ upperTraceProjection edge hR s) Zₘ 2 B := by
              rw [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply]
        _ = TopPair.singularHomologyMap fc Zₘ 2
              (TopPair.singularHomologyMap (stageAntidiagonalPairMap (insert edge s) edge hmem)
                Zₘ 2 B) := by
              rw [hfac, TopPair.singularHomologyMap_comp, ModuleCat.comp_apply]
        _ = _ := spherePair_push_eq_of_homotopy hR fc
              (cylindricalTraceIncomingSpherePairMap hR hsmall)
              (constantSliceHomotopy c (cylindricalTraceSphereIncomingPlanar hR hsmall)) _
    rw [hpush, cylindricalTraceHalfMaslov_incomingSphere hR hsmall]
    apply congrArg (fun z : ℤ ↦ 2 * z)
    exact ConcreteCategory.congr_hom
      (stageAntidiagonalDegree_eq_stageDiagonalDegree (insert edge s) edge hmem) B
  · exact upper_remaining_stage_eq G edge moved hR hsmall s (insert edge s)
      W.incomingProfile W.antidiagonalCrossing (incoming_compactUpper edge W s he 1)
      B f hf ⟨fun h ↦ (Finset.mem_insert.mp h).resolve_left hf, Finset.mem_insert_of_mem⟩

/-- **Outgoing image sphere upper disc character (`k = 0`, every stage `s`, `trace-character`):**
matches `nativeTraceEndUpperBrane G φ hR hsmall edge (insert edge s, true)` on EVERY edge `f : E`. -/
theorem outgoing_upper_disc (W : NativeCylindricalTestWindow hR) (s : Finset E)
    (B : ↥((TopPair.ofSubset (X := TopCat.of (Ambient E))
      (nativeTraceOutgoingStage R s edge)).singularHomology Zₘ 2)) :
    fibreRestrictedEvaluation G φ edge moved movedHomotopy hR hsmall s
        W.outgoingProfile W.outgoingCrossing (nativeTraceOutgoingStage R s edge)
        (outgoing_compactUpper edge W s)
        (PolygonClass.disc (X := TopCat.of (Ambient E))
          (stripLabels (moved '' G.vertexConstraint) (nativeTraceOutgoingStage R s edge)) true B) =
      (nativeTraceEndUpperBrane G φ hR hsmall edge (insert edge s, true)).evaluate
        (TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (B := nativeTraceOutgoingStage R s edge)
            (B' := nativeTraceEndUpperSupport hR hsmall edge (insert edge s, true))
            (𝟙 (TopCat.of (Ambient E)))
            (fun _ hp ↦ (nativeTraceEndUpperSupport_outgoing hR hsmall edge s).symm ▸ hp))
          Zₘ 2 B) := by
  rw [fibreRestrictedEvaluation_upper_disc_eq, nativeTraceEndUpperBrane_evaluate_true]
  let idEnd : TopPair.ofSubset (X := TopCat.of (Ambient E)) (nativeTraceOutgoingStage R s edge) ⟶
      nativeTraceEndUpperPair hR hsmall edge (insert edge s, true) :=
    TopPair.ofSubsetMap (𝟙 (TopCat.of (Ambient E)))
      (fun _ hp ↦ (nativeTraceEndUpperSupport_outgoing hR hsmall edge s).symm ▸ hp)
  let hEnd := nativeTraceEdgeEndHomeomorph hR hsmall edge
  let retPair : TopPair.ofSubset (X := TopCat.of (Ambient E)) (nativeTraceOutgoingStage R s edge) ⟶
      stagePair (insert edge s) :=
    idEnd ≫ (imagePairIso (edgeStage (insert edge s)) hEnd).inv
  let ι₁ : TopPair.ofSubset (X := TopCat.of (Ambient E)) (nativeTraceOutgoingStage R s edge) ⟶
      actualUpperPair edge hR s :=
    TopPair.ofSubsetMap (fullEndInclusion edge W.outgoingProfile W.outgoingCrossing)
      (fullEndInclusion_labels edge hR W.outgoingProfile W.outgoingCrossing
        (moved '' G.vertexConstraint) (nativeTraceOutgoingStage R s edge) (remainingStage edge s)
        (outgoing_compactUpper edge W s) true)
  have hret_eq : TopPair.singularHomologyMap
      (imagePairIso (edgeStage (insert edge s)) hEnd).inv Zₘ 2
      (TopPair.singularHomologyMap idEnd Zₘ 2 B) =
      TopPair.singularHomologyMap retPair Zₘ 2 B := by
    change (TopPair.singularHomologyMap idEnd Zₘ 2 ≫
      TopPair.singularHomologyMap (imagePairIso (edgeStage (insert edge s)) hEnd).inv Zₘ 2) B = _
    rw [← TopPair.singularHomologyMap_comp]
  rw [hret_eq]
  funext f
  by_cases hf : f = edge
  · subst f
    have hmem : edge ∈ insert edge s := Finset.mem_insert_self edge s
    rw [actualUpperDegrees_selected, stageDegrees_apply_mem (insert edge s) _ edge hmem]
    let c : ℂ := cobordismFixedPlanarParam W.outgoingProfile W.outgoingCrossing
    have hc_re : W.C < c.re := by
      have hcre : c.re = W.outgoingCrossing := cobordismFixedPlanarParam_re _ _
      linarith [W.outgoingCrossing_mem.1]
    have hc_im : c.im = -4 * R * horizontalTraceRotation.im := by
      rw [cobordismFixedPlanarParam_im, ((W.outgoing_level_iff _).mpr rfl)]
    let outProj : TopPair.ofSubset (X := TopCat.of (Ambient E)) (nativeTraceOutgoingStage R s edge) ⟶
        nativeOutgoingSpherePair R :=
      TopPair.ofSubsetMap
        (TopCat.ofHom ((ContinuousMap.eval (edge, false)).prodMk (ContinuousMap.eval (edge, true))))
        (fun _ hp ↦ hp.1)
    let fout : nativeOutgoingSpherePair R ⟶ cylindricalTracePair hR :=
      TopPair.ofHom (TopCat.ofHom (cylindricalTraceSphereSlice c))
        (TopCat.ofHom ⟨fun p : nativeSmoothedSurgerySphere R ↦
          ⟨(c, p.val), (W.right _ hc_re).2 ⟨hc_im, p.property⟩⟩, by fun_prop⟩)
        (by ext; rfl)
    have hfac : ι₁ ≫ upperTraceProjection edge hR s = outProj ≫ fout := by
      apply TopPair.hom_ext_of_fst
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, upperTraceProjection_fst]
      dsimp only [ι₁, outProj]
      rw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
      apply TopCat.ext
      intro p
      rw [TopCat.comp_app, TopCat.comp_app]
      erw [TopCat.ofHom_apply, fullEndInclusion_apply]
    have hfout_eq (a : ↥((nativeOutgoingSpherePair R).singularHomology Zₘ 2)) :
        TopPair.singularHomologyMap fout Zₘ 2 a =
        TopPair.singularHomologyMap (cylindricalTraceOutgoingSpherePairMap hR hsmall) Zₘ 2 a := by
      let b := TopPair.singularHomologyMap (nativeTraceSphereEndPairIso hR hsmall).inv Zₘ 2 a
      have ha : TopPair.singularHomologyMap (nativeTraceSphereEndPairIso hR hsmall).hom Zₘ 2 b = a := by
        rw [← ModuleCat.comp_apply, ← TopPair.singularHomologyMap_comp, Iso.inv_hom_id,
          TopPair.singularHomologyMap_id, ModuleCat.id_apply]
      rw [← ha]
      let hs : C(UnitSphere × UnitSphere, UnitSphere × UnitSphere) :=
        nativeSphereEndHomeomorph (nativeTraceSphereEndData hR hsmall)
      let HH : ContinuousMap.Homotopy
          ((cylindricalTraceSphereSlice c).comp hs)
          ((cylindricalTraceSphereSlice (cylindricalTraceSphereOutgoingPlanar hR hsmall)).comp hs) :=
        { toFun := fun z ↦
            ((1 - (z.1 : ℝ)) • c +
              (z.1 : ℝ) • cylindricalTraceSphereOutgoingPlanar hR hsmall, hs z.2)
          continuous_toFun := by fun_prop
          map_zero_left := fun p ↦ by simp [cylindricalTraceSphereSlice]
          map_one_left := fun p ↦ by simp [cylindricalTraceSphereSlice] }
      have hsph := spherePair_push_eq_of_homotopy hR
        ((nativeTraceSphereEndPairIso hR hsmall).hom ≫ fout)
        ((nativeTraceSphereEndPairIso hR hsmall).hom ≫
          cylindricalTraceOutgoingSpherePairMap hR hsmall) HH b
      simpa only [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply] using hsph
    have hpush : TopPair.singularHomologyMap (upperTraceProjection edge hR s) Zₘ 2
        (TopPair.singularHomologyMap ι₁ Zₘ 2 B) =
        TopPair.singularHomologyMap (cylindricalTraceOutgoingSpherePairMap hR hsmall) Zₘ 2
          (TopPair.singularHomologyMap outProj Zₘ 2 B) := by
      calc
        _ = TopPair.singularHomologyMap (ι₁ ≫ upperTraceProjection edge hR s) Zₘ 2 B := by
              rw [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply]
        _ = TopPair.singularHomologyMap fout Zₘ 2
              (TopPair.singularHomologyMap outProj Zₘ 2 B) := by
              rw [hfac, TopPair.singularHomologyMap_comp, ModuleCat.comp_apply]
        _ = _ := hfout_eq _
    rw [hpush, cylindricalTraceHalfMaslov_outgoingSphere hR hsmall]
    apply congrArg (fun z : ℤ ↦ 2 * z)
    have hcomm : outProj ≫ (nativeTraceSphereEndPairIso hR hsmall).inv =
        retPair ≫ stageAntidiagonalPairMap (insert edge s) edge hmem := by
      apply TopPair.hom_ext_of_fst
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
      dsimp only [outProj, retPair, idEnd]
      rw [TopPair.Hom.fst_comp, imagePairIso_inv_fst]
      erw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
      apply TopCat.ext
      intro p
      rw [TopCat.comp_app, TopCat.comp_app, TopCat.comp_app]
      erw [TopCat.id_app, TopCat.ofHom_apply, TopCat.ofHom_apply]
      exact (nativeTraceEdgeEndHomeomorphInv_at_edge hR hsmall edge p).symm
    rw [← stageAntidiagonalDegree_eq_stageDiagonalDegree (insert edge s) edge hmem]
    change ((TopPair.singularHomologyMap outProj Zₘ 2 ≫
      TopPair.singularHomologyMap (nativeTraceSphereEndPairIso hR hsmall).inv Zₘ 2) ≫
      antidiagonalSecondHomologyIso.hom) B =
      ((TopPair.singularHomologyMap retPair Zₘ 2 ≫
      TopPair.singularHomologyMap (stageAntidiagonalPairMap (insert edge s) edge hmem) Zₘ 2) ≫
      antidiagonalSecondHomologyIso.hom) B
    rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp, hcomm]
  · have hmem : f ∈ insert edge s ↔ f ∈ s :=
      ⟨fun h ↦ (Finset.mem_insert.mp h).resolve_left hf, Finset.mem_insert_of_mem⟩
    by_cases hs : f ∈ s
    · have hs' : f ∈ insert edge s := hmem.mpr hs
      rw [actualUpperDegrees_remaining_diagonal edge hR s hsmall _ f hf hs,
        stageDegrees_apply_mem (insert edge s) _ f hs']
      apply congrArg (fun z : ℤ ↦ 2 * z)
      have hpair : ι₁ ≫ remainingDiagonalPair edge hR s f hf hs =
          retPair ≫ stageDiagonalPairMap (insert edge s) f hs' := by
        apply TopPair.hom_ext_of_fst
        rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
        dsimp only [ι₁, remainingDiagonalPair, retPair, idEnd, stageDiagonalPairMap]
        rw [TopPair.Hom.fst_comp, imagePairIso_inv_fst]
        erw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst,
          TopPair.ofSubsetMap_fst]
        apply TopCat.ext
        intro p
        rw [TopCat.comp_app, TopCat.comp_app, TopCat.comp_app]
        erw [TopCat.id_app, fullEndInclusion_apply, TopCat.ofHom_apply, TopCat.ofHom_apply,
          TopCat.ofHom_apply]
        change (p (f, false), p (f, true)) =
          (nativeTraceEdgeEndHomeomorphInv hR hsmall edge p (f, false),
            nativeTraceEdgeEndHomeomorphInv hR hsmall edge p (f, true))
        rw [nativeTraceEdgeEndHomeomorphInv_away hR hsmall edge p (f, false) hf,
          nativeTraceEdgeEndHomeomorphInv_away hR hsmall edge p (f, true) hf]
      change ((TopPair.singularHomologyMap ι₁ Zₘ 2 ≫
        TopPair.singularHomologyMap (remainingDiagonalPair edge hR s f hf hs) Zₘ 2) ≫
        diagonalRelativeDegree) B =
        ((TopPair.singularHomologyMap retPair Zₘ 2 ≫
        TopPair.singularHomologyMap (stageDiagonalPairMap (insert edge s) f hs') Zₘ 2) ≫
        diagonalRelativeDegree) B
      rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp, hpair]
    · have hs' : f ∉ insert edge s := fun h ↦ hs (hmem.mp h)
      rw [actualUpperDegrees_remaining_poles edge hR s hsmall _ f hf hs,
        stageDegrees_apply_notMem (insert edge s) _ f hs']
      have hp (b k : Bool) : remainingPoleDegree edge hR s f hf hs b k
          (TopPair.singularHomologyMap ι₁ Zₘ 2 B) =
          stagePoleDegree (insert edge s) f hs' b k
            (TopPair.singularHomologyMap retPair Zₘ 2 B) := by
        have hpair : ι₁ ≫ remainingPolePair edge hR s f hf hs b k =
            retPair ≫ stagePolePairMap (insert edge s) f hs' b k := by
          apply TopPair.hom_ext_of_fst
          rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
          dsimp only [ι₁, remainingPolePair, retPair, idEnd, stagePolePairMap]
          rw [TopPair.Hom.fst_comp, imagePairIso_inv_fst]
          erw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst,
            TopPair.ofSubsetMap_fst]
          apply TopCat.ext
          intro p
          rw [TopCat.comp_app, TopCat.comp_app, TopCat.comp_app]
          erw [TopCat.id_app, fullEndInclusion_apply, TopCat.ofHom_apply, TopCat.ofHom_apply,
            TopCat.ofHom_apply]
          change (NativeTorusWeights.nativePole k, p (f, b)) =
            (NativeTorusWeights.nativePole k, nativeTraceEdgeEndHomeomorphInv hR hsmall edge p (f, b))
          rw [nativeTraceEdgeEndHomeomorphInv_away hR hsmall edge p (f, b) hf]
        change ((TopPair.singularHomologyMap ι₁ Zₘ 2 ≫
          TopPair.singularHomologyMap (remainingPolePair edge hR s f hf hs b k) Zₘ 2) ≫
          diagonalRelativeDegree) B =
          ((TopPair.singularHomologyMap retPair Zₘ 2 ≫
          TopPair.singularHomologyMap (stagePolePairMap (insert edge s) f hs' b k) Zₘ 2) ≫
          diagonalRelativeDegree) B
        rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp, hpair]
      rw [hp, hp, hp, hp]

end DiscCharacters

/-! ## Derived endpoint gauges for retained cylindrical members -/

section RetainedGauges

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "hωF" => sphereProductForm_isSymplectic (Dart E)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "P₀" => originalHeightData hRef upper hUpper a (∅, false)
local notation "MovedH" => chordTimeOneHomeomorph P₀ (sphereProductForm_isSymplectic (Dart E))
local notation "MovedHt" => chordTimeOneHomotopic P₀ (sphereProductForm_isSymplectic (Dart E))
local notation "Moved" => originalMovedLower G hRef upper hUpper a
local notation "EndSup" i:max => nativeTraceEndUpperSupport hR (Fact.out (p := R < 1 / 8)) edge i
local notation "hSmall" => Fact.out (p := R < 1 / 8)

/-- The single global cylindrical evaluation attached to the retained seed height datum `P₀`,
evaluated on any profile `prof : ℝ → ℝ`. -/
def retainedMovingEvaluation (s : Finset E) (prof : ℝ → ℝ) :
    PolygonClass (TopCat.of (CylindricalTarget edge))
        (movingLabels G edge MovedH hR s prof) →ₗ[ℤ] (E → ℤ) :=
  movingEvaluation G φ edge MovedH MovedHt hR hSmall s prof

/-- The single global inverse-circulation exponent attached to `P₀`. -/
def retainedMovingExponent (s : Finset E) (prof : ℝ → ℝ) :
    PolygonClass (TopCat.of (CylindricalTarget edge))
        (movingLabels G edge MovedH hR s prof) →ₗ[ℤ] (E → ℤ) :=
  movingExponent G φ edge MovedH MovedHt hR hSmall s prof

/-- The single global inverse-circulation weight attached to `P₀`. -/
def retainedMovingWeight {K : Type} [Field K] (s : Finset E) (prof : ℝ → ℝ) (f : E → Kˣ)
    (c : PolygonClass (TopCat.of (CylindricalTarget edge))
      (movingLabels G edge MovedH hR s prof)) : Kˣ :=
  movingWeight G φ edge MovedH MovedHt hR hSmall s prof f c

/-- Paper-restriction evaluation on the full outgoing end `Q.data p (insert edge s, true)`. -/
def outgoingPaperModuliEvaluation (p : HilbertParameters) (s : Finset E)
    {x y : HamiltonianChord (Q.data p (endIndex edge s 0)) G.vertexConstraint
      (EndSup (endIndex edge s 0))} (q : StripModuli x y) : E → ℤ :=
  retainedMovingEvaluation (G := G) (φ := φ) (edge := edge) (hRef := hRef)
    (upper := upper) (hUpper := hUpper) (hR := hR) (a := a) s (WB).outgoingProfile
    (outgoingEndClassMap edge WB s Moved
      (moduliTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s 0))
        (endUpperSupport_eq_originalUpper s 0)
        (chordFinalFrameModuliHomeomorph hωF q)).polygonClass)

/-- Exact literal equality of `retainedMovingEvaluation` along `outgoingFullModuliHomeomorph`
with `outgoingPaperModuliEvaluation`. -/
theorem outgoingFullModuli_paperEvaluation (p : HilbertParameters) (s : Finset E)
    (b : HilbertParameters)
    {x y : HamiltonianChord (Q.data p (endIndex edge s 0)) G.vertexConstraint
      (EndSup (endIndex edge s 0))} (q : StripModuli x y) :
    retainedMovingEvaluation (G := G) (φ := φ) (edge := edge) (hRef := hRef)
        (upper := upper) (hUpper := hUpper) (hR := hR) (a := a) s (WB).outgoingProfile
        (outgoingFullModuliHomeomorph hQ W p s b q).polygonClass =
      outgoingPaperModuliEvaluation hQ W p s q := by
  let qm : StripModuli
      (chordTransport (P₂ := memberFinalData (Q := Q) p (endIndex edge s 0)) rfl
        (member_chordFinalLower_eq hQ p (endIndex edge s 0))
        (endUpperSupport_eq_originalUpper s 0) (chordFinalFrameChord (Q.data p _) hωF x))
      (chordTransport (P₂ := memberFinalData (Q := Q) p (endIndex edge s 0)) rfl
        (member_chordFinalLower_eq hQ p (endIndex edge s 0))
        (endUpperSupport_eq_originalUpper s 0) (chordFinalFrameChord (Q.data p _) hωF y)) :=
    moduliTransport (P₂ := memberFinalData (Q := Q) p (endIndex edge s 0)) rfl
      (member_chordFinalLower_eq hQ p (endIndex edge s 0))
      (endUpperSupport_eq_originalUpper s 0) (chordFinalFrameModuliHomeomorph hωF q)
  exact congrArg (retainedMovingEvaluation (G := G) (φ := φ) (edge := edge) (hRef := hRef)
    (upper := upper) (hUpper := hUpper) (hR := hR) (a := a) s (WB).outgoingProfile)
    (outgoingFinalModuliHomeomorph_polygonClass hQ W p s b qm)

/-- Paper-restriction evaluation on the incoming diagonal end `Q.data p (endIndex edge s i.succ)`
(`i = 0`: torus `(s, false)`; `i = 1`: antidiagonal `(insert edge s, false)`). -/
def incomingPaperModuliEvaluation (p : HilbertParameters) (s : Finset E) (he : edge ∉ s)
    (i : Fin 2)
    {x y : HamiltonianChord (Q.data p (endIndex edge s i.succ)) G.vertexConstraint
      (EndSup (endIndex edge s i.succ))} (q : StripModuli x y) : E → ℤ :=
  retainedMovingEvaluation (G := G) (φ := φ) (edge := edge) (hRef := hRef)
    (upper := upper) (hUpper := hUpper) (hR := hR) (a := a) s (WB).incomingProfile
    (incomingEndClassMap edge WB s he Moved i
      (moduliTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s i.succ))
        (endUpperSupport_eq_originalUpper s i.succ)
        (chordFinalFrameModuliHomeomorph hωF q)).polygonClass)

/-- Exact literal equality of `retainedMovingEvaluation` along `incomingFullModuliHomeomorph`
with `incomingPaperModuliEvaluation`. -/
theorem incomingFullModuli_paperEvaluation (p : HilbertParameters) (s : Finset E) (he : edge ∉ s)
    (b : HilbertParameters) (i : Fin 2)
    {x y : HamiltonianChord (Q.data p (endIndex edge s i.succ)) G.vertexConstraint
      (EndSup (endIndex edge s i.succ))} (q : StripModuli x y) :
    retainedMovingEvaluation (G := G) (φ := φ) (edge := edge) (hRef := hRef)
        (upper := upper) (hUpper := hUpper) (hR := hR) (a := a) s (WB).incomingProfile
        (incomingFullModuliHomeomorph hQ W p s he b i q).polygonClass =
      incomingPaperModuliEvaluation hQ W p s he i q := by
  let qm : StripModuli
      (chordTransport (P₂ := memberFinalData (Q := Q) p (endIndex edge s i.succ)) rfl
        (member_chordFinalLower_eq hQ p (endIndex edge s i.succ))
        (endUpperSupport_eq_originalUpper s i.succ) (chordFinalFrameChord (Q.data p _) hωF x))
      (chordTransport (P₂ := memberFinalData (Q := Q) p (endIndex edge s i.succ)) rfl
        (member_chordFinalLower_eq hQ p (endIndex edge s i.succ))
        (endUpperSupport_eq_originalUpper s i.succ) (chordFinalFrameChord (Q.data p _) hωF y)) :=
    moduliTransport (P₂ := memberFinalData (Q := Q) p (endIndex edge s i.succ)) rfl
      (member_chordFinalLower_eq hQ p (endIndex edge s i.succ))
      (endUpperSupport_eq_originalUpper s i.succ) (chordFinalFrameModuliHomeomorph hωF q)
  exact congrArg (retainedMovingEvaluation (G := G) (φ := φ) (edge := edge) (hRef := hRef)
    (upper := upper) (hUpper := hUpper) (hR := hR) (a := a) s (WB).incomingProfile)
    (incomingFinalModuliHomeomorph_polygonClass hQ W p s he b i qm)

/-- Generic clocked-square endpoint gauge comparing `fibreRestrictedEvaluation` with
`nativeTraceEndImagePolygonDegrees` on a final-frame datum `P`. -/
private theorem exists_finalFrame_gauge (P : StripData (sphereProductForm (Dart E)))
    (s : Finset E) (prof : ℝ → ℝ) (x : ℝ) (idx : Finset E × Bool) (L₁ : Set (Ambient E))
    (hSup : EndSup idx = L₁)
    (hU : NativeCylindricalDiagonal.Fibre.compactUpper hR (remainingStage edge s)
      (cobordismFixedPlanarParam prof x) = compactSupport edge L₁)
    (hUpperDisc : ∀ B : ↥((TopPair.ofSubset (X := TopCat.of (Ambient E)) L₁).singularHomology Zₘ 2),
      fibreRestrictedEvaluation G φ edge MovedH MovedHt hR hSmall s prof x L₁ hU
          (PolygonClass.disc (X := TopCat.of (Ambient E)) (stripLabels Moved L₁) true B) =
        (nativeTraceEndUpperBrane G φ hR hSmall edge idx).evaluate
          (TopPair.singularHomologyMap
            (TopPair.ofSubsetMap (B := L₁) (B' := EndSup idx)
              (𝟙 (TopCat.of (Ambient E))) (fun _ hp ↦ hSup.symm ▸ hp)) Zₘ 2 B)) :
    ∃ gauge : HamiltonianChord P Moved L₁ → (E → ℤ),
      ∀ {c₁ c₂ : HamiltonianChord P Moved L₁} (u : Strip P c₁ c₂),
        nativeTraceEndImagePolygonDegrees G φ hR hSmall edge MovedH MovedHt
          (PolygonClass.map (X := TopCat.of (Ambient E)) (Y := TopCat.of (Ambient E))
            (stripLabels Moved L₁)
            (nativeTraceEndImageLabels G hR hSmall edge MovedH)
            (𝟙 (TopCat.of (Ambient E))) (nativeTraceEndPairLabels idx)
            (fun b _ hp ↦ by
              cases b
              · exact hp
              · change _ ∈ EndSup idx; rwa [hSup]) u.polygonClass) -
        fibreRestrictedEvaluation G φ edge MovedH MovedHt hR hSmall s prof x L₁ hU u.polygonClass =
          gauge c₁ - gauge c₂ := by
  let : SimplyConnectedSpace (Ambient E) :=
    NativeStageArea.compactStageAmbient_simplyConnected (E := E)
  let τ : Bool → ChordInterval := Bool.rec 0 1
  let L := stripLabels Moved L₁
  let K := nativeTraceEndImageLabels G hR hSmall edge MovedH
  let υ := nativeTraceEndPairLabels idx
  let f : C(ChordInterval × Ambient E, Ambient E) := ⟨Prod.snd, continuous_snd⟩
  have hf (b : Bool) (z : Ambient E) (hz : z ∈ L b) : f (τ b, z) ∈ K (υ b) := by
    cases b
    · exact hz
    · change z ∈ EndSup idx; rwa [hSup]
  let old := fibreRestrictedEvaluation G φ edge MovedH MovedHt hR hSmall s prof x L₁ hU
  let new := nativeTraceEndImagePolygonDegrees G φ hR hSmall edge MovedH MovedHt
  have hdisc (b : Bool)
      (d : ↥((TopPair.ofSubset (X := TopCat.of (Ambient E)) (L b)).singularHomology Zₘ 2)) :
      new (PolygonClass.disc (X := TopCat.of (Ambient E)) K (υ b) (TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (B := L b) (B' := K (υ b)) (clockedSlice τ f b)
          (clockedSlice_mapsTo τ L id K υ f hf b)) Zₘ 2 d)) =
        old (PolygonClass.disc (X := TopCat.of (Ambient E)) L b d) := by
    unfold old new
    rw [nativeTraceEndImagePolygonDegrees_disc]
    cases b with
    | false =>
      have he : TopPair.ofSubsetMap (B := L false) (B' := K (υ false))
          (clockedSlice τ f false) (clockedSlice_mapsTo τ L id K υ f hf false) =
          𝟙 (TopPair.ofSubset (X := TopCat.of (Ambient E)) Moved) := by
        apply TopPair.hom_ext_of_fst
        erw [TopPair.ofSubsetMap_fst, TopPair.Hom.fst_id]
        apply TopCat.ext
        intro z; rfl
      rw [he]
      change (imageBrane G.vertexConstraint MovedH MovedHt (branes G φ none)).evaluate
        (TopPair.singularHomologyMap (𝟙 _) Zₘ 2 d) = _
      rw [TopPair.singularHomologyMap_id, ModuleCat.id_apply]
      exact (fibreRestrictedEvaluation_lower_disc G φ edge MovedH MovedHt hR hSmall s prof x L₁ hU d).symm
    | true =>
      have he : TopPair.ofSubsetMap (B := L true) (B' := K (υ true))
          (clockedSlice τ f true) (clockedSlice_mapsTo τ L id K υ f hf true) =
          TopPair.ofSubsetMap (B := L₁) (B' := EndSup idx)
            (𝟙 (TopCat.of (Ambient E))) (fun _ hp ↦ by change _ ∈ EndSup idx; rwa [hSup]) := by
        apply TopPair.hom_ext_of_fst
        rw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
        apply TopCat.ext
        intro z; rfl
      rw [he]
      exact (hUpperDisc d).symm
  let x₀ : Ambient E := Classical.choice inferInstance
  obtain ⟨gauge, hg⟩ := exists_clockedSquare_endpoint_gauge (X := Ambient E) (Y := Ambient E)
    τ L id K υ f hf false true rfl rfl x₀ old new hdisc
    (fun c : HamiltonianChord P Moved L₁ ↦ c.val)
    (fun c ↦ c.property.1) (fun c ↦ c.property.2.1)
  refine ⟨gauge, fun {c₁ c₂} u ↦ ?_⟩
  have h := hg c₁ c₂ u.map u.atLower u.atUpper
    (ContinuousMap.ext u.atInput) (ContinuousMap.ext u.atOutput)
  rw [Strip.polygonClass_eq_signedSquareClass]
  erw [signedSquareClass_map]
  exact h

/-- **Derived outgoing endpoint gauge (`k = 0`, every stage `s`):** compares the global cylindrical
evaluation `retainedMovingEvaluation` on `retainedData hQ W p s b` directly with the independent
enlarged-family evaluation `nativeTraceEndModuliEvaluation` on `Q.data p (insert edge s, true)`. -/
theorem exists_outgoing_nativeTraceEnd_gauge (p : HilbertParameters) (s : Finset E) :
    ∃ gauge : HamiltonianChord (Q.data p (endIndex edge s 0)) G.vertexConstraint
        (EndSup (endIndex edge s 0)) → (E → ℤ),
      ∀ (b : HilbertParameters)
        {x y : HamiltonianChord (Q.data p (endIndex edge s 0)) G.vertexConstraint
          (EndSup (endIndex edge s 0))}
        (q : StripModuli x y),
        retainedMovingEvaluation (G := G) (φ := φ) (edge := edge) (hRef := hRef)
            (upper := upper) (hUpper := hUpper) (hR := hR) (a := a) s (WB).outgoingProfile
            (outgoingFullModuliHomeomorph hQ W p s b q).polygonClass -
          nativeTraceEndModuliEvaluation G φ hR hSmall edge (Q.data p (endIndex edge s 0))
            (endIndex edge s 0) q =
          gauge x - gauge y := by
  let idx := endIndex edge s 0
  let P := Q.data p idx
  let Pf := memberFinalData (Q := Q) p idx
  let hL := member_chordFinalLower_eq hQ p idx
  let hSup := endUpperSupport_eq_originalUpper (R := R) (hR := hR) (edge := edge) s 0
  obtain ⟨gFinal, hgFinal⟩ := exists_finalFrame_gauge (G := G) (φ := φ) (edge := edge)
    (hRef := hRef) (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
    Pf s (WB).outgoingProfile (WB).outgoingCrossing idx (originalUpper (R := R) edge s 0)
    hSup (outgoing_compactUpper edge WB s)
    (fun B ↦ outgoing_upper_disc G φ edge MovedH MovedHt hR hSmall WB s B)
  let toFinal (x : HamiltonianChord P G.vertexConstraint (EndSup idx)) :
      HamiltonianChord Pf Moved (originalUpper (R := R) edge s 0) :=
    chordTransport rfl hL hSup (chordFinalFrameChord P hωF x)
  refine ⟨fun x ↦ nativeTraceEndGlobalGauge G φ hR hSmall edge P idx x - gFinal (toFinal x),
    fun b {x y} q ↦ ?_⟩
  rw [outgoingFullModuli_paperEvaluation hQ W p s b q]
  let qf := chordFinalFrameModuliHomeomorph hωF q
  have h1 : nativeTraceEndImageModuliEvaluation G φ hR hSmall edge P idx qf -
      outgoingPaperModuliEvaluation hQ W p s q =
      gFinal (toFinal x) - gFinal (toFinal y) := by
    rw [← nativeTraceEndImageModuli_transport_eq G φ hR hSmall edge P idx MovedHt
      (member_timeOneHomeomorph_eq hQ p idx) hL hSup
      (fun b _ hp ↦ by cases b; exact hp; change _ ∈ EndSup idx; rwa [hSup]) qf]
    have hmod (qv : StripModuli (toFinal x) (toFinal y)) :
        nativeTraceEndImagePolygonDegrees G φ hR hSmall edge MovedH MovedHt
          (PolygonClass.map (X := TopCat.of (Ambient E)) (Y := TopCat.of (Ambient E))
            (stripLabels Moved (originalUpper (R := R) edge s 0))
            (nativeTraceEndImageLabels G hR hSmall edge MovedH)
            (𝟙 (TopCat.of (Ambient E))) (nativeTraceEndPairLabels idx)
            (fun b _ hp ↦ by cases b; exact hp; change _ ∈ EndSup idx; rwa [hSup])
            qv.polygonClass) -
        fibreRestrictedEvaluation G φ edge MovedH MovedHt hR hSmall s
          (WB).outgoingProfile (WB).outgoingCrossing (originalUpper (R := R) edge s 0)
          (outgoing_compactUpper edge WB s) qv.polygonClass =
          gFinal (toFinal x) - gFinal (toFinal y) :=
      Quotient.inductionOn qv fun v ↦ hgFinal v.val
    exact hmod (moduliTransport (P₂ := Pf) rfl hL hSup qf)
  have h2 := nativeTraceEndGlobalModuli_evaluation G φ hR hSmall edge P idx q
  calc
    outgoingPaperModuliEvaluation hQ W p s q -
        nativeTraceEndModuliEvaluation G φ hR hSmall edge P idx q
      = (nativeTraceEndImageModuliEvaluation G φ hR hSmall edge P idx qf -
          nativeTraceEndModuliEvaluation G φ hR hSmall edge P idx q) -
        (nativeTraceEndImageModuliEvaluation G φ hR hSmall edge P idx qf -
          outgoingPaperModuliEvaluation hQ W p s q) := by abel
    _ = _ := by
      rw [h2, h1]
      funext e
      simp only [Pi.sub_apply]
      ring

/-- **Derived incoming endpoint gauge (`k = 1, 2`, every proper stage `edge ∉ s`):** compares the
global cylindrical evaluation `retainedMovingEvaluation` on `retainedData hQ W p s b` directly with
the independent enlarged-family evaluation `nativeTraceEndModuliEvaluation` on
`Q.data p (endIndex edge s i.succ)`. -/
theorem exists_incoming_nativeTraceEnd_gauge (p : HilbertParameters) (s : Finset E)
    (he : edge ∉ s) (i : Fin 2) :
    ∃ gauge : HamiltonianChord (Q.data p (endIndex edge s i.succ)) G.vertexConstraint
        (EndSup (endIndex edge s i.succ)) → (E → ℤ),
      ∀ (b : HilbertParameters)
        {x y : HamiltonianChord (Q.data p (endIndex edge s i.succ)) G.vertexConstraint
          (EndSup (endIndex edge s i.succ))}
        (q : StripModuli x y),
        retainedMovingEvaluation (G := G) (φ := φ) (edge := edge) (hRef := hRef)
            (upper := upper) (hUpper := hUpper) (hR := hR) (a := a) s (WB).incomingProfile
            (incomingFullModuliHomeomorph hQ W p s he b i q).polygonClass -
          nativeTraceEndModuliEvaluation G φ hR hSmall edge (Q.data p (endIndex edge s i.succ))
            (endIndex edge s i.succ) q =
          gauge x - gauge y := by
  let idx := endIndex edge s i.succ
  let P := Q.data p idx
  let Pf := memberFinalData (Q := Q) p idx
  let hL := member_chordFinalLower_eq hQ p idx
  let hSup := endUpperSupport_eq_originalUpper (R := R) (hR := hR) (edge := edge) s i.succ
  have hUpperDisc :
      ∀ B : ↥((TopPair.ofSubset (X := TopCat.of (Ambient E))
          (originalUpper (R := R) edge s i.succ)).singularHomology Zₘ 2),
        fibreRestrictedEvaluation G φ edge MovedH MovedHt hR hSmall s
            (WB).incomingProfile (NativeCylindricalActualEnds.incomingParameter WB i)
            (originalUpper (R := R) edge s i.succ) (incoming_compactUpper edge WB s he i)
            (PolygonClass.disc (X := TopCat.of (Ambient E))
              (stripLabels Moved (originalUpper (R := R) edge s i.succ)) true B) =
          (nativeTraceEndUpperBrane G φ hR hSmall edge idx).evaluate
            (TopPair.singularHomologyMap
              (TopPair.ofSubsetMap (B := originalUpper (R := R) edge s i.succ)
                (B' := EndSup idx) (𝟙 (TopCat.of (Ambient E))) (fun _ hp ↦ hSup.symm ▸ hp))
              Zₘ 2 B) := by
    fin_cases i
    · intro B
      have hid : TopPair.ofSubsetMap (B := edgeStage s) (B' := edgeStage s)
          (𝟙 (TopCat.of (Ambient E))) (fun _ hp ↦ hp) = 𝟙 (stagePair s) := by
        apply TopPair.hom_ext_of_fst
        erw [TopPair.ofSubsetMap_fst, TopPair.Hom.fst_id]
        apply TopCat.ext; intro z; rfl
      change _ = (nativeTraceEndUpperBrane G φ hR hSmall edge (s, false)).evaluate
        (TopPair.singularHomologyMap _ Zₘ 2 B)
      erw [hid, TopPair.singularHomologyMap_id, ModuleCat.id_apply,
        nativeTraceEndUpperBrane_evaluate_false]
      exact incoming_torus_upper_disc G φ edge MovedH MovedHt hR hSmall WB s he B
    · intro B
      have hid : TopPair.ofSubsetMap (B := edgeStage (insert edge s))
          (B' := edgeStage (insert edge s))
          (𝟙 (TopCat.of (Ambient E))) (fun _ hp ↦ hp) = 𝟙 (stagePair (insert edge s)) := by
        apply TopPair.hom_ext_of_fst
        erw [TopPair.ofSubsetMap_fst, TopPair.Hom.fst_id]
        apply TopCat.ext; intro z; rfl
      change _ = (nativeTraceEndUpperBrane G φ hR hSmall edge (insert edge s, false)).evaluate
        (TopPair.singularHomologyMap _ Zₘ 2 B)
      erw [hid, TopPair.singularHomologyMap_id, ModuleCat.id_apply,
        nativeTraceEndUpperBrane_evaluate_false]
      exact incoming_anti_upper_disc G φ edge MovedH MovedHt hR hSmall WB s he B
  obtain ⟨gFinal, hgFinal⟩ := exists_finalFrame_gauge (G := G) (φ := φ) (edge := edge)
    (hRef := hRef) (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
    Pf s (WB).incomingProfile (NativeCylindricalActualEnds.incomingParameter WB i)
    idx (originalUpper (R := R) edge s i.succ) hSup (incoming_compactUpper edge WB s he i)
    hUpperDisc
  let toFinal (x : HamiltonianChord P G.vertexConstraint (EndSup idx)) :
      HamiltonianChord Pf Moved (originalUpper (R := R) edge s i.succ) :=
    chordTransport rfl hL hSup (chordFinalFrameChord P hωF x)
  refine ⟨fun x ↦ nativeTraceEndGlobalGauge G φ hR hSmall edge P idx x - gFinal (toFinal x),
    fun b {x y} q ↦ ?_⟩
  rw [incomingFullModuli_paperEvaluation hQ W p s he b i q]
  let qf := chordFinalFrameModuliHomeomorph hωF q
  have h1 : nativeTraceEndImageModuliEvaluation G φ hR hSmall edge P idx qf -
      incomingPaperModuliEvaluation hQ W p s he i q =
      gFinal (toFinal x) - gFinal (toFinal y) := by
    rw [← nativeTraceEndImageModuli_transport_eq G φ hR hSmall edge P idx MovedHt
      (member_timeOneHomeomorph_eq hQ p idx) hL hSup
      (fun b _ hp ↦ by cases b; exact hp; change _ ∈ EndSup idx; rwa [hSup]) qf]
    have hmod (qv : StripModuli (toFinal x) (toFinal y)) :
        nativeTraceEndImagePolygonDegrees G φ hR hSmall edge MovedH MovedHt
          (PolygonClass.map (X := TopCat.of (Ambient E)) (Y := TopCat.of (Ambient E))
            (stripLabels Moved (originalUpper (R := R) edge s i.succ))
            (nativeTraceEndImageLabels G hR hSmall edge MovedH)
            (𝟙 (TopCat.of (Ambient E))) (nativeTraceEndPairLabels idx)
            (fun b _ hp ↦ by cases b; exact hp; change _ ∈ EndSup idx; rwa [hSup])
            qv.polygonClass) -
        fibreRestrictedEvaluation G φ edge MovedH MovedHt hR hSmall s
          (WB).incomingProfile (NativeCylindricalActualEnds.incomingParameter WB i)
          (originalUpper (R := R) edge s i.succ)
          (incoming_compactUpper edge WB s he i) qv.polygonClass =
          gFinal (toFinal x) - gFinal (toFinal y) :=
      Quotient.inductionOn qv fun v ↦ hgFinal v.val
    exact hmod (moduliTransport (P₂ := Pf) rfl hL hSup qf)
  have h2 := nativeTraceEndGlobalModuli_evaluation G φ hR hSmall edge P idx q
  calc
    incomingPaperModuliEvaluation hQ W p s he i q -
        nativeTraceEndModuliEvaluation G φ hR hSmall edge P idx q
      = (nativeTraceEndImageModuliEvaluation G φ hR hSmall edge P idx qf -
          nativeTraceEndModuliEvaluation G φ hR hSmall edge P idx q) -
        (nativeTraceEndImageModuliEvaluation G φ hR hSmall edge P idx qf -
          incomingPaperModuliEvaluation hQ W p s he i q) := by abel
    _ = _ := by
      rw [h2, h1]
      funext e
      simp only [Pi.sub_apply]
      ring

/-- **Derived incoming torus gauge vs original `GraphCoefficients.polygonDegrees G φ` (`k = 1`):**
compares `retainedMovingEvaluation` directly with the original unmoved pairwise graph evaluation on
`Q.data p (s, false)`. -/
theorem exists_incoming_torus_graph_gauge (p : HilbertParameters) (s : Finset E) (he : edge ∉ s) :
    ∃ gauge : HamiltonianChord (Q.data p (s, false)) G.vertexConstraint (edgeStage s) → (E → ℤ),
      ∀ (b : HilbertParameters)
        {x y : HamiltonianChord (Q.data p (s, false)) G.vertexConstraint (edgeStage s)}
        (q : StripModuli x y),
        retainedMovingEvaluation (G := G) (φ := φ) (edge := edge) (hRef := hRef)
            (upper := upper) (hUpper := hUpper) (hR := hR) (a := a) s (WB).incomingProfile
            (incomingFullModuliHomeomorph hQ W p s he b 0 q).polygonClass -
          polygonDegrees G φ (stageClassMap G s q.polygonClass) =
          gauge x - gauge y := by
  obtain ⟨g₀, hg₀⟩ := exists_incoming_nativeTraceEnd_gauge hQ W p s he 0
  let g₁ := nativeTraceEndFalseNormalizationGauge G φ hR hSmall edge (Q.data p (s, false)) s
  refine ⟨fun x ↦ g₀ x + g₁ x, fun b {x y} q ↦ ?_⟩
  have h1 := hg₀ b q
  have h2 := nativeTraceEndFalseModuli_normalization G φ hR hSmall edge (Q.data p (s, false)) s q
  calc
    _ = (retainedMovingEvaluation (G := G) (φ := φ) (edge := edge) (hRef := hRef)
            (upper := upper) (hUpper := hUpper) (hR := hR) (a := a) s (WB).incomingProfile
            (incomingFullModuliHomeomorph hQ W p s he b 0 q).polygonClass -
          nativeTraceEndModuliEvaluation G φ hR hSmall edge (Q.data p (s, false)) (s, false) q) +
        (nativeTraceEndModuliEvaluation G φ hR hSmall edge (Q.data p (s, false)) (s, false) q -
          polygonDegrees G φ (stageClassMap G s q.polygonClass)) := by abel
    _ = _ := by erw [h1, h2]; dsimp only [g₁]; abel

/-- **Derived incoming antidiagonal gauge vs original `GraphCoefficients.polygonDegrees G φ`
(`k = 2`):** compares `retainedMovingEvaluation` directly with the original unmoved pairwise graph
evaluation on `Q.data p (insert edge s, false)`. -/
theorem exists_incoming_anti_graph_gauge (p : HilbertParameters) (s : Finset E) (he : edge ∉ s) :
    ∃ gauge : HamiltonianChord (Q.data p (insert edge s, false)) G.vertexConstraint
        (edgeStage (insert edge s)) → (E → ℤ),
      ∀ (b : HilbertParameters)
        {x y : HamiltonianChord (Q.data p (insert edge s, false)) G.vertexConstraint
          (edgeStage (insert edge s))}
        (q : StripModuli x y),
        retainedMovingEvaluation (G := G) (φ := φ) (edge := edge) (hRef := hRef)
            (upper := upper) (hUpper := hUpper) (hR := hR) (a := a) s (WB).incomingProfile
            (incomingFullModuliHomeomorph hQ W p s he b 1 q).polygonClass -
          polygonDegrees G φ (stageClassMap G (insert edge s) q.polygonClass) =
          gauge x - gauge y := by
  obtain ⟨g₀, hg₀⟩ := exists_incoming_nativeTraceEnd_gauge hQ W p s he 1
  let g₁ := nativeTraceEndFalseNormalizationGauge G φ hR hSmall edge
    (Q.data p (insert edge s, false)) (insert edge s)
  refine ⟨fun x ↦ g₀ x + g₁ x, fun b {x y} q ↦ ?_⟩
  have h1 := hg₀ b q
  have h2 := nativeTraceEndFalseModuli_normalization G φ hR hSmall edge
    (Q.data p (insert edge s, false)) (insert edge s) q
  calc
    _ = (retainedMovingEvaluation (G := G) (φ := φ) (edge := edge) (hRef := hRef)
            (upper := upper) (hUpper := hUpper) (hR := hR) (a := a) s (WB).incomingProfile
            (incomingFullModuliHomeomorph hQ W p s he b 1 q).polygonClass -
          nativeTraceEndModuliEvaluation G φ hR hSmall edge (Q.data p (insert edge s, false))
            (insert edge s, false) q) +
        (nativeTraceEndModuliEvaluation G φ hR hSmall edge (Q.data p (insert edge s, false))
            (insert edge s, false) q -
          polygonDegrees G φ (stageClassMap G (insert edge s) q.polygonClass)) := by abel
    _ = _ := by erw [h1, h2]; dsimp only [g₁]; abel

include hQ W in
/-- Explicit outgoing endpoint gauge independent of the cylindrical parameter `b`. -/
def outgoingNativeTraceEndGauge (p : HilbertParameters) (s : Finset E) :
    HamiltonianChord (Q.data p (endIndex edge s 0)) G.vertexConstraint
      (EndSup (endIndex edge s 0)) → (E → ℤ) :=
  (exists_outgoing_nativeTraceEnd_gauge hQ W p s).choose

theorem outgoingFullModuli_weight_eq_nativeTraceEnd {K : Type} [Field K]
    (p : HilbertParameters) (s : Finset E) (b : HilbertParameters) (f : E → Kˣ)
    {x y : HamiltonianChord (Q.data p (endIndex edge s 0)) G.vertexConstraint
      (EndSup (endIndex edge s 0))} (q : StripModuli x y) :
    retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
        (upper := upper) (hUpper := hUpper) (hR := hR) (a := a) s (WB).outgoingProfile f
        (outgoingFullModuliHomeomorph hQ W p s b q).polygonClass =
      stripWeight f (outgoingNativeTraceEndGauge hQ W p s y) *
        stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hSmall edge
          (Q.data p (endIndex edge s 0)) (endIndex edge s 0) q) *
        (stripWeight f (outgoingNativeTraceEndGauge hQ W p s x))⁻¹ :=
  stripWeight_neg_of_gauge f ((exists_outgoing_nativeTraceEnd_gauge hQ W p s).choose_spec b q)

include hQ W in
/-- Explicit incoming endpoint gauge vs `nativeTraceEndModuliEvaluation`, independent of `b`. -/
def incomingNativeTraceEndGauge (p : HilbertParameters) (s : Finset E) (he : edge ∉ s)
    (i : Fin 2) :
    HamiltonianChord (Q.data p (endIndex edge s i.succ)) G.vertexConstraint
      (EndSup (endIndex edge s i.succ)) → (E → ℤ) :=
  (exists_incoming_nativeTraceEnd_gauge hQ W p s he i).choose

theorem incomingFullModuli_weight_eq_nativeTraceEnd {K : Type} [Field K]
    (p : HilbertParameters) (s : Finset E) (he : edge ∉ s) (b : HilbertParameters)
    (i : Fin 2) (f : E → Kˣ)
    {x y : HamiltonianChord (Q.data p (endIndex edge s i.succ)) G.vertexConstraint
      (EndSup (endIndex edge s i.succ))} (q : StripModuli x y) :
    retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
        (upper := upper) (hUpper := hUpper) (hR := hR) (a := a) s (WB).incomingProfile f
        (incomingFullModuliHomeomorph hQ W p s he b i q).polygonClass =
      stripWeight f (incomingNativeTraceEndGauge hQ W p s he i y) *
        stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hSmall edge
          (Q.data p (endIndex edge s i.succ)) (endIndex edge s i.succ) q) *
        (stripWeight f (incomingNativeTraceEndGauge hQ W p s he i x))⁻¹ :=
  stripWeight_neg_of_gauge f
    ((exists_incoming_nativeTraceEnd_gauge hQ W p s he i).choose_spec b q)

include hQ W in
/-- Explicit incoming torus gauge vs original `stageExponent G φ s`, independent of `b`. -/
def incomingTorusGraphGauge (p : HilbertParameters) (s : Finset E) (he : edge ∉ s) :
    HamiltonianChord (Q.data p (s, false)) G.vertexConstraint (edgeStage s) → (E → ℤ) :=
  (exists_incoming_torus_graph_gauge hQ W p s he).choose

theorem incomingTorus_weight_eq_stageExponent {K : Type} [Field K]
    (p : HilbertParameters) (s : Finset E) (he : edge ∉ s) (b : HilbertParameters) (f : E → Kˣ)
    {x y : HamiltonianChord (Q.data p (s, false)) G.vertexConstraint (edgeStage s)}
    (q : StripModuli x y) :
    retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
        (upper := upper) (hUpper := hUpper) (hR := hR) (a := a) s (WB).incomingProfile f
        (incomingFullModuliHomeomorph hQ W p s he b 0 q).polygonClass =
      stripWeight f (incomingTorusGraphGauge hQ W p s he y) *
        stripWeight f (stageExponent G φ s q.polygonClass) *
        (stripWeight f (incomingTorusGraphGauge hQ W p s he x))⁻¹ :=
  stripWeight_neg_of_gauge f
    ((exists_incoming_torus_graph_gauge hQ W p s he).choose_spec b q)

include hQ W in
/-- Explicit incoming antidiagonal gauge vs original `stageExponent G φ (insert edge s)`,
independent of `b`. -/
def incomingAntiGraphGauge (p : HilbertParameters) (s : Finset E) (he : edge ∉ s) :
    HamiltonianChord (Q.data p (insert edge s, false)) G.vertexConstraint
      (edgeStage (insert edge s)) → (E → ℤ) :=
  (exists_incoming_anti_graph_gauge hQ W p s he).choose

theorem incomingAnti_weight_eq_stageExponent {K : Type} [Field K]
    (p : HilbertParameters) (s : Finset E) (he : edge ∉ s) (b : HilbertParameters) (f : E → Kˣ)
    {x y : HamiltonianChord (Q.data p (insert edge s, false)) G.vertexConstraint
      (edgeStage (insert edge s))}
    (q : StripModuli x y) :
    retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
        (upper := upper) (hUpper := hUpper) (hR := hR) (a := a) s (WB).incomingProfile f
        (incomingFullModuliHomeomorph hQ W p s he b 1 q).polygonClass =
      stripWeight f (incomingAntiGraphGauge hQ W p s he y) *
        stripWeight f (stageExponent G φ (insert edge s) q.polygonClass) *
        (stripWeight f (incomingAntiGraphGauge hQ W p s he x))⁻¹ :=
  stripWeight_neg_of_gauge f
    ((exists_incoming_anti_graph_gauge hQ W p s he).choose_spec b q)

end RetainedGauges

end JainFirst.Unconditional.CylindricalEndBlocks
