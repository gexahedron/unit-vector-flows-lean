module

public import JainFirst.StripRelativeClassSquare
public import JainFirst.PolygonArea
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Smooth labelled squares and their area

A map of the plane that is smooth near the closed unit square gives two smooth singular
triangles, obtained by composing it with linear maps of the full two-simplex onto the two halves
of the square. Their difference is a smooth two-chain whose underlying singular chain is the
ambient chain of the corresponding labelled square. The integral of a two-form over it is the
integral over the unit square of the form evaluated on the two coordinate derivatives: the two
linear maps are measure preserving and have determinants of opposite signs, and the diagonal is
a null set.

With smooth bottom and top edges on the labels, this computes the area evaluation of the class of
a smooth labelled square as an integral over the unit square.
-/

public noncomputable section

open CategoryTheory Convexity MeasureTheory Opposite Set TauCeti
open scoped ContDiff Manifold Simplicial

namespace JainFirst

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "𝔼" => EuclideanSpace ℝ (Fin 2)
local notation "Cₘ" K:max X:max => SSet.chainComplex (smoothSingularSubcomplex K X : SSet) Zₘ

section Affine

/-- The closed unit square in the plane. -/
def unitSquare : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- The linear map of the full two-simplex onto the lower half `t ≤ s` of the unit square. -/
def lowerSquareMap : 𝔼 →L[ℝ] ℝ × ℝ :=
  ContinuousLinearMap.prod (EuclideanSpace.proj 0 + EuclideanSpace.proj 1 : 𝔼 →L[ℝ] ℝ)
    (EuclideanSpace.proj 1)

/-- The linear map of the full two-simplex onto the upper half `s ≤ t` of the unit square. -/
def upperSquareMap : 𝔼 →L[ℝ] ℝ × ℝ :=
  ContinuousLinearMap.prod (EuclideanSpace.proj 1 : 𝔼 →L[ℝ] ℝ)
    (EuclideanSpace.proj 0 + EuclideanSpace.proj 1)

theorem lowerSquareMap_apply (x : 𝔼) : lowerSquareMap x = (x 0 + x 1, x 1) := by
  simp [lowerSquareMap]

theorem upperSquareMap_apply (x : 𝔼) : upperSquareMap x = (x 1, x 0 + x 1) := by
  simp [upperSquareMap]

theorem mapsTo_lowerSquareMap : MapsTo lowerSquareMap (fullSimplex 2) unitSquare := by
  intro x hx
  rw [mem_fullSimplex_iff, Fin.sum_univ_two] at hx
  obtain ⟨h, hs⟩ := hx
  have h0 := h 0
  have h1 := h 1
  rw [lowerSquareMap_apply]
  exact ⟨⟨by linarith, hs⟩, ⟨h1, by linarith⟩⟩

theorem mapsTo_upperSquareMap : MapsTo upperSquareMap (fullSimplex 2) unitSquare := by
  intro x hx
  rw [mem_fullSimplex_iff, Fin.sum_univ_two] at hx
  obtain ⟨h, hs⟩ := hx
  have h0 := h 0
  have h1 := h 1
  rw [upperSquareMap_apply]
  exact ⟨⟨h1, by linarith⟩, ⟨by linarith, hs⟩⟩

end Affine

section Simplices

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A map of the plane, smooth on an open set containing the unit square, composed with a linear
map of the full two-simplex into the square, is a smooth singular triangle. -/
def squareTriangle {W : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hsq : unitSquare ⊆ U)
    (hW : ContMDiffOn P I ∞ W U) (A : 𝔼 →L[ℝ] ℝ × ℝ)
    (hA : MapsTo A (fullSimplex 2) unitSquare) : SmoothSimplex I M 2 :=
  SmoothSimplex.ofContMDiffOn (U := A ⁻¹' U) (g := W ∘ A)
    (hW.comp A.contMDiff.contMDiffOn (mapsTo_preimage _ _))
    ((hU.preimage A.continuous).mem_nhdsSet.mpr fun _ hx ↦ hsq (hA hx))

/-- The smooth two-chain of a square: the lower triangle minus the upper triangle. -/
def squareSmoothChain {W : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hsq : unitSquare ⊆ U)
    (hW : ContMDiffOn P I ∞ W U) : (Cₘ I M).X 2 :=
  ((smoothSingularSubcomplex I M : SSet).ιChainComplex (R := Zₘ)
      (squareTriangle hU hsq hW lowerSquareMap mapsTo_lowerSquareMap)).hom 1 -
    ((smoothSingularSubcomplex I M : SSet).ιChainComplex (R := Zₘ)
      (squareTriangle hU hsq hW upperSquareMap mapsTo_upperSquareMap)).hom 1

private theorem inclusion_ιChainComplex {p : ℕ} (σ : SmoothSimplex I M p) :
    (PolygonClass.smoothChainInclusion (N := M) I).f p
        (((smoothSingularSubcomplex I M : SSet).ιChainComplex (R := Zₘ) σ).hom 1) =
      squareSimplexChain (X := TopCat.of M)
        (((TopCat.of M).toSSetObjEquiv (op ⦋p⦌)) σ.1) := by
  rw [squareSimplexChain_eq, Equiv.symm_apply_apply, ← ModuleCat.comp_apply,
    SSet.ι_chainComplexMap_f]
  rfl

/-- The underlying singular chain of the smooth chain of a square is the ambient chain of the
square restricted to the unit square. -/
theorem smoothChainInclusion_squareSmoothChain {W : ℝ × ℝ → M} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hsq : unitSquare ⊆ U) (hW : ContMDiffOn P I ∞ W U)
    (g : C(unitInterval × unitInterval, M))
    (hg : ∀ p : unitInterval × unitInterval, g p = W (p.1, p.2)) :
    (PolygonClass.smoothChainInclusion (N := M) I).f 2 (squareSmoothChain hU hsq hW) =
      squareSimplexChain (X := TopCat.of M) (g.comp squareLowerTriangle) -
        squareSimplexChain (X := TopCat.of M) (g.comp squareUpperTriangle) := by
  rw [squareSmoothChain, map_sub, inclusion_ιChainComplex, inclusion_ιChainComplex]
  have hz (z : StdSimplex ℝ (Fin 3)) :
      ((fullSimplexEquivStdSimplex 2).symm z : 𝔼) 0 = z.weights 1 ∧
        ((fullSimplexEquivStdSimplex 2).symm z : 𝔼) 1 = z.weights 2 :=
    ⟨fullSimplexEquivStdSimplex_symm_apply z 0, fullSimplexEquivStdSimplex_symm_apply z 1⟩
  have htot (z : StdSimplex ℝ (Fin 3)) : z.weights 1 + z.weights 2 = 1 - z.weights 0 := by
    have := z.total_of_fintype
    rw [Fin.sum_univ_three] at this
    linarith
  have hread (A : 𝔼 →L[ℝ] ℝ × ℝ) (hA : MapsTo A (fullSimplex 2) unitSquare)
      (z : StdSimplex ℝ (Fin 3)) :
      (TopCat.of M).toSSetObjEquiv (op ⦋2⦌) (squareTriangle hU hsq hW A hA).1 z =
        W (A ((fullSimplexEquivStdSimplex 2).symm z)) := by
    have h := SmoothSimplex.toContinuousMap_apply (squareTriangle hU hsq hW A hA)
      ((fullSimplexEquivStdSimplex 2).symm z)
    rw [Homeomorph.apply_symm_apply] at h
    rw [← h, squareTriangle, SmoothSimplex.toContinuousMap_ofContMDiffOn_apply]
    rfl
  congr 2
  · ext z
    rw [hread, ContinuousMap.comp_apply, hg, lowerSquareMap_apply, (hz z).1, (hz z).2, htot,
      (coe_squareLowerTriangle z).1, (coe_squareLowerTriangle z).2]
  · ext z
    rw [hread, ContinuousMap.comp_apply, hg, upperSquareMap_apply, (hz z).1, (hz z).2, htot,
      (coe_squareUpperTriangle z).1, (coe_squareUpperTriangle z).2]

end Simplices

section ChangeOfVariables

/-- The closed lower half `t ≤ s` of the unit square. -/
def lowerSquareHalf : Set (ℝ × ℝ) := {z | 0 ≤ z.2 ∧ z.2 ≤ z.1 ∧ z.1 ≤ 1}

/-- The closed upper half `s ≤ t` of the unit square. -/
def upperSquareHalf : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 1}

private def toPlane : 𝔼 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private theorem measurePreserving_toPlane : MeasurePreserving toPlane volume volume :=
  (measurePreserving_finTwoArrow volume).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private def lowerPlaneEquiv : 𝔼 ≃ᵐ ℝ × ℝ :=
  ((toPlane.trans MeasurableEquiv.prodComm).trans (MeasurableEquiv.shearAddRight ℝ)).trans
    MeasurableEquiv.prodComm

private def upperPlaneEquiv : 𝔼 ≃ᵐ ℝ × ℝ :=
  (toPlane.trans MeasurableEquiv.prodComm).trans (MeasurableEquiv.shearAddRight ℝ)

private theorem measurePreserving_upperPlaneEquiv :
    MeasurePreserving upperPlaneEquiv volume volume := by
  have h₁ : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)
      volume volume :=
    Measure.measurePreserving_swap
  have h₂ : MeasurePreserving (MeasurableEquiv.shearAddRight ℝ) volume volume :=
    measurePreserving_prod_add volume volume
  exact h₂.comp (h₁.comp measurePreserving_toPlane)

private theorem measurePreserving_lowerPlaneEquiv :
    MeasurePreserving lowerPlaneEquiv volume volume := by
  have h₁ : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)
      volume volume :=
    Measure.measurePreserving_swap
  exact h₁.comp measurePreserving_upperPlaneEquiv

private theorem lowerPlaneEquiv_apply (x : 𝔼) : lowerPlaneEquiv x = lowerSquareMap x := by
  rw [show lowerPlaneEquiv x = (x 1 + x 0, x 1) from rfl, lowerSquareMap_apply, add_comm]

private theorem upperPlaneEquiv_apply (x : 𝔼) : upperPlaneEquiv x = upperSquareMap x := by
  rw [show upperPlaneEquiv x = (x 1, x 1 + x 0) from rfl, upperSquareMap_apply, add_comm]

/-- Integrating over the full two-simplex after the lower map is integrating over the lower
half of the unit square. -/
theorem setIntegral_fullSimplex_lowerSquareMap (f : ℝ × ℝ → ℝ) :
    ∫ x in fullSimplex 2, f (lowerSquareMap x) = ∫ z in lowerSquareHalf, f z := by
  have hpre : fullSimplex 2 = lowerPlaneEquiv ⁻¹' lowerSquareHalf := by
    ext x
    simp only [mem_preimage, lowerPlaneEquiv_apply, lowerSquareMap_apply, lowerSquareHalf,
      mem_ofPred_eq, mem_fullSimplex_iff, Fin.sum_univ_two, Fin.forall_fin_two]
    constructor
    · rintro ⟨⟨h0, h1⟩, hs⟩
      exact ⟨h1, by linarith, hs⟩
    · rintro ⟨h1, h0, hs⟩
      exact ⟨⟨by linarith, h1⟩, hs⟩
  rw [hpre, ← measurePreserving_lowerPlaneEquiv.setIntegral_preimage_emb
    lowerPlaneEquiv.measurableEmbedding f lowerSquareHalf]
  simp only [lowerPlaneEquiv_apply]

/-- Integrating over the full two-simplex after the upper map is integrating over the upper
half of the unit square. -/
theorem setIntegral_fullSimplex_upperSquareMap (f : ℝ × ℝ → ℝ) :
    ∫ x in fullSimplex 2, f (upperSquareMap x) = ∫ z in upperSquareHalf, f z := by
  have hpre : fullSimplex 2 = upperPlaneEquiv ⁻¹' upperSquareHalf := by
    ext x
    simp only [mem_preimage, upperPlaneEquiv_apply, upperSquareMap_apply, upperSquareHalf,
      mem_ofPred_eq, mem_fullSimplex_iff, Fin.sum_univ_two, Fin.forall_fin_two]
    constructor
    · rintro ⟨⟨h0, h1⟩, hs⟩
      exact ⟨h1, by linarith, hs⟩
    · rintro ⟨h1, h0, hs⟩
      exact ⟨⟨by linarith, h1⟩, hs⟩
  rw [hpre, ← measurePreserving_upperPlaneEquiv.setIntegral_preimage_emb
    upperPlaneEquiv.measurableEmbedding f upperSquareHalf]
  simp only [upperPlaneEquiv_apply]

private def planeDiagonal : Set (ℝ × ℝ) := {z | z.1 = z.2}

private theorem volume_planeDiagonal : volume planeDiagonal = 0 := by
  have hm : MeasurableSet planeDiagonal :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have hs (x : ℝ) : Prod.mk x ⁻¹' planeDiagonal = {x} := by
    ext y
    simp [planeDiagonal, eq_comm]
  simp [hs]

/-- A function integrable on the unit square has its integral split into the two halves. -/
theorem setIntegral_unitSquare_eq_add {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f unitSquare) :
    ∫ z in unitSquare, f z = (∫ z in lowerSquareHalf, f z) + ∫ z in upperSquareHalf, f z := by
  have hlow : lowerSquareHalf ⊆ unitSquare := fun z hz ↦
    ⟨⟨by linarith [hz.1, hz.2.1], hz.2.2⟩, ⟨hz.1, by linarith [hz.2.1, hz.2.2]⟩⟩
  have hup : upperSquareHalf ⊆ unitSquare := fun z hz ↦
    ⟨⟨hz.1, by linarith [hz.2.1, hz.2.2]⟩, ⟨by linarith [hz.1, hz.2.1], hz.2.2⟩⟩
  have hunion : unitSquare = lowerSquareHalf ∪ upperSquareHalf := by
    refine Subset.antisymm (fun z hz ↦ ?_) (union_subset hlow hup)
    rcases le_total z.2 z.1 with h | h
    · exact Or.inl ⟨hz.2.1, h, hz.1.2⟩
    · exact Or.inr ⟨hz.1.1, h, hz.2.2⟩
  have hdisj : AEDisjoint volume lowerSquareHalf upperSquareHalf := by
    refine measure_mono_null (fun z hz ↦ ?_) volume_planeDiagonal
    exact le_antisymm hz.2.2.1 hz.1.2.1
  have hmeas : MeasurableSet upperSquareHalf :=
    ((isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_fst
      continuous_snd).inter (isClosed_le continuous_snd continuous_const))).measurableSet
  rw [hunion, setIntegral_union₀ hdisj hmeas.nullMeasurableSet (hf.mono_set hlow)
    (hf.mono_set hup)]

end ChangeOfVariables

section Integral

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The area density of a map of the plane: a two-form evaluated on the derivatives of the map
along the two coordinate directions. -/
def planeAreaDensity (φ : RoughForm I M ℝ 2) (W : ℝ × ℝ → M) (z : ℝ × ℝ) : ℝ :=
  φ (W z) ![mfderiv P I W z (1, 0), mfderiv P I W z (0, 1)]

private theorem alt_add_right {V G : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] (f : V [⋀^Fin 2]→L[ℝ] G) (X Y : V) :
    f ![X, X + Y] = f ![X, Y] := by
  have h : ![X, X + Y] = Function.update ![X, Y] 1 (X + Y) := by
    ext i
    fin_cases i <;> rfl
  rw [h, f.map_update_add]
  have h0 : f (Function.update ![X, Y] 1 X) = 0 :=
    f.map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) (by decide)
  rw [h0, zero_add]
  congr 1
  ext i
  fin_cases i <;> rfl

private theorem alt_swap_add {V G : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] (f : V [⋀^Fin 2]→L[ℝ] G) (X Y : V) :
    f ![Y, X + Y] = -f ![X, Y] := by
  have h : ![Y, X + Y] = Function.update ![Y, X] 1 (X + Y) := by
    ext i
    fin_cases i <;> rfl
  rw [h, f.map_update_add]
  have h0 : f (Function.update ![Y, X] 1 Y) = 0 :=
    f.map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) (by decide)
  have hs : Function.update ![Y, X] 1 X = ![X, Y] ∘ Equiv.swap 0 1 := by
    ext i
    fin_cases i <;> rfl
  have hsw := f.toAlternatingMap.map_swap (v := ![X, Y]) (i := 0) (j := 1) (by decide)
  rw [h0, add_zero, hs]
  simpa using hsw

/-- The integral of a two-form over a triangle of a square. -/
theorem integral_squareTriangle [IsManifold I ∞ M] {W : ℝ × ℝ → M} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hsq : unitSquare ⊆ U) (hW : ContMDiffOn P I ∞ W U)
    (φ : RoughForm I M ℝ 2) (A : 𝔼 →L[ℝ] ℝ × ℝ)
    (hA : MapsTo A (fullSimplex 2) unitSquare) :
    (squareTriangle hU hsq hW A hA).integral φ = ∫ x in fullSimplex 2,
      φ (W (A x)) ![mfderiv P I W (A x) (A (EuclideanSpace.single 0 1)),
        mfderiv P I W (A x) (A (EuclideanSpace.single 1 1))] := by
  have hd (x : 𝔼) (hx : x ∈ fullSimplex 2) : MDifferentiableAt P I W (A x) :=
    (hW.contMDiffAt (hU.mem_nhds (hsq (hA hx)))).mdifferentiableAt (by simp)
  rw [SmoothSimplex.integral_eq_setIntegral_mpullback _ φ (g := W ∘ A)
    (fun x ↦ by rw [squareTriangle, SmoothSimplex.toContinuousMap_ofContMDiffOn_apply])
    (fun x hx ↦ (hd x hx).comp x A.mdifferentiableAt)]
  refine setIntegral_congr_fun (isClosed_fullSimplex 2).measurableSet fun x hx ↦ ?_
  refine (mpullback_apply (I := 𝓘(ℝ, 𝔼)) (W ∘ A) φ x
    (fun i ↦ EuclideanSpace.single i 1)).trans ?_
  rw [mfderiv_comp x (hd x hx) A.mdifferentiableAt, A.mfderiv_eq]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- The lower triangle integrates the area density over the lower half of the square. -/
theorem integral_lowerTriangle [IsManifold I ∞ M] {W : ℝ × ℝ → M} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hsq : unitSquare ⊆ U) (hW : ContMDiffOn P I ∞ W U)
    (φ : RoughForm I M ℝ 2) :
    (squareTriangle hU hsq hW lowerSquareMap mapsTo_lowerSquareMap).integral φ =
      ∫ z in lowerSquareHalf, planeAreaDensity φ W z := by
  rw [integral_squareTriangle, ← setIntegral_fullSimplex_lowerSquareMap]
  refine setIntegral_congr_fun (isClosed_fullSimplex 2).measurableSet fun x _ ↦ ?_
  have h0 : lowerSquareMap (EuclideanSpace.single 0 1) = (1, 0) := by
    simp [lowerSquareMap_apply]
  have h1 : lowerSquareMap (EuclideanSpace.single 1 1) = (1, 0) + (0, 1) := by
    simp [lowerSquareMap_apply]
  have h := alt_add_right (φ (W (lowerSquareMap x))) (mfderiv P I W (lowerSquareMap x) (1, 0))
    (mfderiv P I W (lowerSquareMap x) (0, 1))
  have hD : mfderiv P I W (lowerSquareMap x) (lowerSquareMap (EuclideanSpace.single 1 1)) =
      mfderiv P I W (lowerSquareMap x) (1, 0) + mfderiv P I W (lowerSquareMap x) (0, 1) := by
    rw [h1]
    exact (mfderiv P I W (lowerSquareMap x)).map_add _ _
  rw [hD, h0]
  exact h

/-- The upper triangle integrates minus the area density over the upper half of the square. -/
theorem integral_upperTriangle [IsManifold I ∞ M] {W : ℝ × ℝ → M} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hsq : unitSquare ⊆ U) (hW : ContMDiffOn P I ∞ W U)
    (φ : RoughForm I M ℝ 2) :
    (squareTriangle hU hsq hW upperSquareMap mapsTo_upperSquareMap).integral φ =
      -∫ z in upperSquareHalf, planeAreaDensity φ W z := by
  rw [integral_squareTriangle, ← setIntegral_fullSimplex_upperSquareMap, ← integral_neg]
  refine setIntegral_congr_fun (isClosed_fullSimplex 2).measurableSet fun x _ ↦ ?_
  have h0 : upperSquareMap (EuclideanSpace.single 0 1) = (0, 1) := by
    simp [upperSquareMap_apply]
  have h1 : upperSquareMap (EuclideanSpace.single 1 1) = (1, 0) + (0, 1) := by
    simp [upperSquareMap_apply]
  have h := alt_swap_add (φ (W (upperSquareMap x))) (mfderiv P I W (upperSquareMap x) (1, 0))
    (mfderiv P I W (upperSquareMap x) (0, 1))
  have hD : mfderiv P I W (upperSquareMap x) (upperSquareMap (EuclideanSpace.single 1 1)) =
      mfderiv P I W (upperSquareMap x) (1, 0) + mfderiv P I W (upperSquareMap x) (0, 1) := by
    rw [h1]
    exact (mfderiv P I W (upperSquareMap x)).map_add _ _
  rw [hD, h0]
  exact h

/-- **Rectangle-to-simplex comparison.** Integrating a smooth two-form over the smooth chain of a
square is integrating its area density over the unit square. -/
theorem integrationIntCochain_squareSmoothChain [IsManifold I ∞ M] {W : ℝ × ℝ → M}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsq : unitSquare ⊆ U) (hW : ContMDiffOn P I ∞ W U)
    (σ : SmoothForm I M ℝ 2) :
    (integrationIntCochain σ.val).hom (squareSmoothChain hU hsq hW) =
      ∫ z in unitSquare, planeAreaDensity σ.val W z := by
  have hcont : ContinuousOn (planeAreaDensity σ.val W) U :=
    (σ.isSmoothForm.of_le (by simp)).continuousOn_apply_mfderiv hU (hW.of_le (by simp))
      (1, 0) (0, 1)
  have hint : IntegrableOn (planeAreaDensity σ.val W) unitSquare :=
    (hcont.mono hsq).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [squareSmoothChain, map_sub, integrationIntCochain_ιChainComplex,
    integrationIntCochain_ιChainComplex, one_zsmul, one_zsmul, integral_lowerTriangle,
    integral_upperTriangle, sub_neg_eq_add, setIntegral_unitSquare_eq_add hint]

end Integral

section Edges

variable {F H' N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]

private theorem mapsTo_proj_fullSimplex_one :
    MapsTo (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (fullSimplex 1)
      (Icc 0 1) := by
  intro x hx
  rw [mem_fullSimplex_iff, Fin.sum_univ_one] at hx
  exact ⟨hx.1 0, hx.2⟩

/-- A curve that is smooth on an open set containing the unit interval is a smooth edge. -/
def intervalEdge {γ : ℝ → N} {V : Set ℝ} (hV : IsOpen V) (hsq : Icc 0 1 ⊆ V)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I' ∞ γ V) : SmoothSimplex I' N 1 :=
  let π : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  SmoothSimplex.ofContMDiffOn (U := π ⁻¹' V) (g := γ ∘ π)
    (hγ.comp π.contMDiff.contMDiffOn (mapsTo_preimage _ _))
    ((hV.preimage π.continuous).mem_nhdsSet.mpr fun _ hx ↦
      hsq (mapsTo_proj_fullSimplex_one hx))

/-- The underlying singular chain of the smooth edge of a curve is the chain of the curve read
on the second barycentric weight. -/
theorem smoothChainInclusion_intervalEdge {γ : ℝ → N} {V : Set ℝ} (hV : IsOpen V)
    (hsq : Icc 0 1 ⊆ V) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I' ∞ γ V)
    (g : C(StdSimplex ℝ (Fin 2), N)) (hg : ∀ z, g z = γ (z.weights 1)) :
    (PolygonClass.smoothChainInclusion (N := N) I').f 1
        (((smoothSingularSubcomplex I' N : SSet).ιChainComplex (R := Zₘ)
          (intervalEdge hV hsq hγ)).hom 1) =
      squareSimplexChain (X := TopCat.of N) g := by
  rw [inclusion_ιChainComplex]
  congr 1
  ext z
  have h := SmoothSimplex.toContinuousMap_apply (intervalEdge hV hsq hγ)
    ((fullSimplexEquivStdSimplex 1).symm z)
  rw [Homeomorph.apply_symm_apply] at h
  rw [← h, intervalEdge, SmoothSimplex.toContinuousMap_ofContMDiffOn_apply, hg]
  exact congrArg γ (fullSimplexEquivStdSimplex_symm_apply z 0)

end Edges

section Area

variable {E H M F H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {L : Fin 2 → Set M}
  [∀ j, ChartedSpace H' (L j)] [∀ j, SigmaCompactSpace (L j)] [∀ j, IsManifold I' ∞ (L j)]

/-- **Area of a smooth labelled square.** If a labelled square is the restriction of a map of the
plane that is smooth near the unit square, and its bottom and top edges are restrictions of
curves in the labels that are smooth near the unit interval, then the area evaluation of its
class is the integral of the area density over the unit square. -/
theorem areaEvaluation_polygonClass_eq_setIntegral (σ : SmoothTwoForm I M)
    (hclosed : mextDeriv σ.val = 0)
    (hSmooth : ∀ j, ContMDiff I' I ∞ (Subtype.val : L j → M))
    (hVan : ∀ j, mpullback I' I (Subtype.val : L j → M) σ.val = 0)
    {xm xp : M} (w : LabelledSquare L xm xp)
    {W : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsq : unitSquare ⊆ U)
    (hW : ContMDiffOn P I ∞ W U) (hWw : ∀ p, w.toContinuousMap p = W (p.1, p.2))
    {γ₀ : ℝ → L 0} {V₀ : Set ℝ} (hV₀ : IsOpen V₀) (hsq₀ : Icc 0 1 ⊆ V₀)
    (hγ₀ : ContMDiffOn 𝓘(ℝ, ℝ) I' ∞ γ₀ V₀)
    (hγ₀w : ∀ s : unitInterval, (γ₀ s : M) = w.toContinuousMap (s, 0))
    {γ₁ : ℝ → L 1} {V₁ : Set ℝ} (hV₁ : IsOpen V₁) (hsq₁ : Icc 0 1 ⊆ V₁)
    (hγ₁ : ContMDiffOn 𝓘(ℝ, ℝ) I' ∞ γ₁ V₁)
    (hγ₁w : ∀ s : unitInterval, (γ₁ s : M) = w.toContinuousMap (s, 1)) :
    PolygonClass.areaEvaluation L σ hclosed hSmooth hVan w.polygonClass =
      ∫ z in unitSquare, planeAreaDensity σ.val W z := by
  let e₀ := ((smoothSingularSubcomplex I' (L 0) : SSet).ιChainComplex (R := Zₘ)
    (intervalEdge hV₀ hsq₀ hγ₀)).hom 1
  let e₁ := ((smoothSingularSubcomplex I' (L 1) : SSet).ιChainComplex (R := Zₘ)
    (intervalEdge hV₁ hsq₁ hγ₁)).hom 1
  have hb := smoothChainInclusion_intervalEdge hV₀ hsq₀ hγ₀ w.bottomPath fun z ↦
    Subtype.ext (by rw [LabelledSquare.coe_bottomPath, ← hγ₀w, coe_simplexWeight])
  have ht := smoothChainInclusion_intervalEdge hV₁ hsq₁ hγ₁ w.topPath fun z ↦
    Subtype.ext (by rw [LabelledSquare.coe_topPath, ← hγ₁w, coe_simplexWeight])
  have hrep : w.polygonClass = PolygonClass.ofChains (X := TopCat.of M) L
      ((PolygonClass.smoothChainInclusion (N := M) I).f 2 (squareSmoothChain hU hsq hW))
      (PolygonClass.side (X := TopCat.of M) L 0 1
          ((PolygonClass.smoothChainInclusion (N := L 0) I').f 1 e₀) +
        PolygonClass.side (X := TopCat.of M) L 1 1
          ((PolygonClass.smoothChainInclusion (N := L 1) I').f 1 (-e₁))) := by
    rw [LabelledSquare.polygonClass_eq, smoothChainInclusion_squareSmoothChain hU hsq hW _ hWw,
      map_neg, map_neg, hb, ht, sub_eq_add_neg, sub_eq_add_neg]
  rw [hrep, ← integrationIntCochain_squareSmoothChain hU hsq hW σ]
  exact PolygonClass.areaEvaluation_of_twoSmoothSides σ hclosed hSmooth hVan _
    (Fin.cases e₀ (Fin.cases (-e₁) fun i ↦ i.elim0))

end Area

end JainFirst
