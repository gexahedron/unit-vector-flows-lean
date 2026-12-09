module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.CommDisc
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.IdTargets3
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.IdCross4
public import JainFirst.Unconditional.Polygon.Caps.ExcisionAlgebra
public import JainFirst.Unconditional.Polygon.Caps.CapReflection
public import JainFirst.DiscRiemannRoch
public import JainFirst.Unconditional.Polygon.Caps.Excision.BoundaryDensity

/-!
# The gluing formula GZ by excision (node `cap-degree`, package B)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, linear gluing (11.9), excision proof, for
the strip body `Z` capped at `+∞` by the input cap of `i₁` and at `−∞` by the output cap:

* `gzSourceMaps`, `gzTargetMaps`: the two `ExcisionMaps` structures (all sixteen identities proved for
  the literal maps);
* `gz_index`: with `D₁ = Z`, `D₂ = inCap × outCap`, `D₃ = ∂̄` on the glued disc with the glued loop
  (McDuff–Salamon Theorem C.1.10, `boundaryDbarAddL_isFredholm_index_maslov`), `D₄` the two constant strips
  (invertible), `index_add_of_excision` gives `Z` Fredholm and
  `ind Z + (ind inCap + ind outCap) = rk + μ(glued loop)`.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 512

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Excision JainFirst.DiscSobolev
open AffineEndRadiiCaps
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ### Fredholm algebra -/

section Fredholm

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']

theorem gz_index_eq_zero_of_isInvertible {T : E →L[ℝ] F} (h : T.IsInvertible) : T.index = 0 := by
  obtain ⟨e, rfl⟩ := h
  exact ContinuousLinearMap.index_eq_zero_of_bijective _ e.bijective

theorem gz_index_prodMap {T : E →L[ℝ] F} {S : E' →L[ℝ] F'} (hT : T.IsFredholm) (hS : S.IsFredholm) :
    (T.prodMap S).index = T.index + S.index := by
  have := hT.finite_ker
  have := hT.finite_coker
  have := hS.finite_ker
  have := hS.finite_coker
  exact ContinuousLinearMap.index_prodMap T S

end Fredholm

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

local notation "i₁" => AffineEndRadiiCaps.firstInput hn

section Assembly

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ci co : StripTransverseModel V}
  {γi : CapPath ci.form ci.complexStructure ci.lowerPlane ci.upperPlane}
  {γo : CapPath co.form co.complexStructure co.upperPlane co.lowerPlane}
  {P : Bool → ℝ → Submodule ℝ V} {L L' δ : ℝ} {rk : ℕ} {A : V ≃L[ℝ] (Fin rk → ℂ)}
  (h : GZHyp R ci co P L L' δ A) {Fam : ℂ → Submodule ℝ V} (hF : GZFam R ci co γi γo P L L' A Fam)
  {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {form : SmoothTwoForm IM M} (K₀in : Perturbation (form := form) (inputCapDomain d))
  (K₀out : Perturbation (form := form) (outputCapDomain d hn))

/-- **The excision maps on the sources** `X₁ = StripW1p δ P 4`, `X₂` the two caps, `X₃` the glued disc,
`X₄` the two constant strips. -/
@[expose] def gzSourceMaps :
    ExcisionMaps (StripW1p δ P 4) (gzX₂ R γi γo L L' δ) (gzX₃ R hF) (gzX₄ ci co δ) where
  a₁₃ := gzA₁₃ R h hF K₀in
  a₁₄ := gzA₁₄ R h
  a₂₃ := gzA₂₃ R h hF
  a₂₄ := gzA₂₄ R γi γo h K₀in K₀out
  b₃₁ := gzB₃₁ R h hF K₀in
  b₄₁ := gzB₄₁ R h
  b₃₂ := gzB₃₂ R h hF
  b₄₂ := gzB₄₂ R γi γo h K₀in K₀out
  one₁ := gzOne₁ R h hF K₀in
  one₂ := gzOne₂ R h hF K₀in K₀out
  cross₁ := gzCross₁ R h hF K₀in K₀out
  cross₂ := gzCross₂ R h hF K₀in K₀out
  one₃ := gzOne₃ R h hF K₀in
  one₄ := gzOne₄ R γi γo h K₀in K₀out
  cross₃ := gzCross₃ R h hF K₀in K₀out
  cross₄ := gzCross₄ R h hF K₀in K₀out

/-- **The excision maps on the targets**. -/
@[expose] def gzTargetMaps :
    ExcisionMaps (StripLp (E := V) 4) (gzY₂ R V L L' δ) (gzY₃ rk) (gzY₄ V) where
  a₁₃ := gzA₁₃Y R h K₀in
  a₁₄ := gzA₁₄Y R h
  a₂₃ := gzA₂₃Y R h
  a₂₄ := gzA₂₄Y R h K₀in K₀out
  b₃₁ := gzB₃₁Y R h K₀in
  b₄₁ := gzB₄₁Y R h
  b₃₂ := gzB₃₂Y R h
  b₄₂ := gzB₄₂Y R h K₀in K₀out
  one₁ := gzOne₁Y R h K₀in
  one₂ := gzOne₂Y R h K₀in K₀out
  cross₁ := gzCross₁Y R h K₀in K₀out
  cross₂ := gzCross₂Y R h K₀in K₀out
  one₃ := gzOne₃Y R h K₀in
  one₄ := gzOne₄Y R h K₀in K₀out
  cross₃ := gzCross₃Y R h K₀in K₀out
  cross₄ := gzCross₄Y R h K₀in K₀out

include h hF K₀in K₀out in
/-- **GZ (Seidel (11.9)), generic form.** For the strip body `Z = ∂_s + J ∂_t` on `P` capped by the input
cap of `i₁` and the output cap, when the two constant strip operators of the end models are invertible:
`Z` is Fredholm and `ind Z + (ind inCap + ind outCap) = rk + μ(glued loop)`. -/
theorem gz_index
    (hInvI : (stripConstantPrincipal (ci.principal 0) δ ci.planes 4).IsInvertible)
    (hInvO : (stripConstantPrincipal (co.principal 0) δ co.planes 4).IsInvertible) :
    (stripConstantPrincipal (ci.principal 0) δ P 4).IsFredholm ∧
      (stripConstantPrincipal (ci.principal 0) δ P 4).index +
          ((capOperator (inputCapSobolevData R i₁ L δ) (inputCapDomain d) (inputCapPlanes R γi i₁ L)
              (ci.principal 0)).index +
            (capOperator (outputCapSobolevData R L' δ) (outputCapDomain d hn) (outputCapPlanes R γo L')
              (co.principal 0)).index) =
        (rk : ℤ) + (gzLoopF R hF).maslovIndex := by
  have : CompleteSpace (StripW1p δ P 4) := Submodule.topologicalClosure.completeSpace _
  have : CompleteSpace (inputCapW R γi i₁ L δ) := Submodule.topologicalClosure.completeSpace _
  have : CompleteSpace (outputCapW R γo L' δ) := Submodule.topologicalClosure.completeSpace _
  obtain ⟨hD₃F, hD₃i⟩ := boundaryDbarAddL_isFredholm_index_maslov two_lt_four (gzLoopF R hF)
    (gzΛ_smooth R hF).isC1TotallyRealBoundary 0
  have hD₄F : (gzD₄ ci co δ).IsFredholm := hInvI.isFredholm.prodMap hInvO.isFredholm
  have hD₄i : (gzD₄ ci co δ).index = 0 := by
    rw [gz_index_prodMap hInvI.isFredholm hInvO.isFredholm, gz_index_eq_zero_of_isInvertible hInvI,
      gz_index_eq_zero_of_isInvertible hInvO, add_zero]
  obtain ⟨h₁, -, hi⟩ := index_add_of_excision (gzSourceMaps R h hF K₀in K₀out)
    (gzTargetMaps R h K₀in K₀out) (gzD₁ ci δ P) (gzD₂ R γi γo L L' δ) (gzD₃ R hF) (gzD₄ ci co δ)
    hD₃F hD₄F (gzCommutator₁₃_isCompact R h hF K₀in) (gzCommutator₂₃_isCompact R h hF)
    (gzCommutator₁₄_isCompact R h) (gzCommutator₂₄_isCompact R γi γo h K₀in K₀out)
  have hCi := inputCapOperator_isFredholm R K₀in ci γi i₁ (by linarith [h.hL]) h.hδ hInvI
  have hCo := outputCapOperator_isFredholm R K₀out co γo (by linarith [h.hL']) h.hδ
    (isInvertible_swapModel co hInvO)
  refine ⟨h₁, ?_⟩
  have e : (gzD₂ R γi γo L L' δ).index =
      (capOperator (inputCapSobolevData R i₁ L δ) (inputCapDomain d) (inputCapPlanes R γi i₁ L)
          (ci.principal 0)).index +
        (capOperator (outputCapSobolevData R L' δ) (outputCapDomain d hn) (outputCapPlanes R γo L')
          (co.principal 0)).index :=
    gz_index_prodMap hCi hCo
  rw [← e]
  change (gzD₁ ci δ P).index + (gzD₂ R γi γo L L' δ).index = _
  rw [hi, hD₃i, hD₄i, add_zero]

end Assembly

end JainFirst.Unconditional.Polygon.Caps.Degree
