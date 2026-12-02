module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Transport.ChangeOfVariables
public import JainFirst.Unconditional.Polygon.Caps.OutputCapPlanes

/-!
# Fibre conjugation of the cap operators (package A, A3 and T-J)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g, proof of Lemma 11.11 (the doubling of
the base cap, where the second copy is the first one conjugated by `J`): a complex-linear
isomorphism `A : (V, J) ≃ (V', J')` of the fibre carries the cap operator with boundary planes `F`
to the cap operator with boundary planes `A F`, exactly.

* `fibreW1p A`: `x ↦ (A × A × A) ∘ x` maps `PolygonW1p S d F 4` to `PolygonW1p S d F' 4` when
  `F' = A F` (on smooth fields `ξ ↦ A ∘ ξ`); `fibreLp A`: `y ↦ A ∘ y`;
  `capOperator_comp_fibreW1p`: `capOperator J' ∘ fibreW1p A = fibreLp A ∘ capOperator J` when
  `A J = J' A`.
* **`capOperator_fibre_isFredholm_iff`**, **`capOperator_fibre_index_eq`**: same Fredholm status and
  index.
* **T-J** (`inputCap_fibre_transport`, `outputCap_fibre_transport`): for a fibre isomorphism `A`
  with `A ∘ K = K' ∘ A` and cap paths with `γ'.plane x = A (γ.plane x)`, the literal input (resp.
  output) cap operators have the same Fredholm status and index (`A = J` for the base model).
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.Polygon.Caps
open AffineEndRadiiCaps

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V']

/-- The raw-jet map of a fibre isomorphism, `(a, b, c) ↦ (A a, A b, A c)`. -/
@[expose] def jetFibre (A : V →L[ℝ] V') : (V × V × V) →L[ℝ] (V' × V' × V') :=
  A.prodMap (A.prodMap A)

theorem jetFibre_apply (A : V →L[ℝ] V') (q : V × V × V) : jetFibre A q = (A q.1, A q.2.1, A q.2.2) :=
  rfl

theorem capSymbol_jetFibre {A : V →L[ℝ] V'} {J : V →L[ℝ] V} {J' : V' →L[ℝ] V'}
    (hA : ∀ v, A (J v) = J' (A v)) (q : V × V × V) :
    capSymbol J' (jetFibre A q) = A (capSymbol J q) := by
  rw [capSymbol_apply, capSymbol_apply, jetFibre_apply, map_add, hA]

variable {n : ℕ} {S : SobolevData} {d : Domain n}
  {F : Fin (n + 1) → ℂ → Submodule ℝ V} {F' : Fin (n + 1) → ℂ → Submodule ℝ V'}

/-- **The weighted jet of `A ∘ ξ`** at every point of the open disc. -/
theorem weightedJet_fibre (A : V →L[ℝ] V') {ξ : ℂ → V} (hξ : ContDiffOn ℝ ∞ ξ d.surface) {z : ℂ}
    (hz : z ∈ openDisc) : weightedJet S d (fun w ↦ A (ξ w)) z = jetFibre A (weightedJet S d ξ z) := by
  have hξd : DifferentiableAt ℝ ξ z :=
    ((hξ z (DiscBoundaryExpansion.openDisc_subset_surface d hz)).contDiffAt
      (surface_mem_nhds_of_mem_openDisc d hz)).differentiableAt (by simp)
  have hD : fderiv ℝ (fun w ↦ A (ξ w)) z = A.comp (fderiv ℝ ξ z) :=
    (A.hasFDerivAt.comp z hξd.hasFDerivAt).fderiv
  simp only [weightedJet, fderivWithin_of_mem_nhds (surface_mem_nhds_of_mem_openDisc d hz), hD,
    ContinuousLinearMap.coe_comp, Function.comp_apply, jetFibre_apply, map_smul]

/-- **Smooth fields go to smooth fields** under a fibre map carrying `F` into `F'`. -/
theorem fibre_mapsTo_core (A : V →L[ℝ] V') (hF : ∀ i z, (F i z).map (A : V →ₗ[ℝ] V') ≤ F' i z) :
    MapsTo ((jetFibre A).compLpL 4 S.measure) (polygonCore S d F 4) (polygonCore S d F' 4) := by
  rintro x ⟨ξ, hξ, ⟨K, hK, hKs, hsupp⟩, hFξ, hx⟩
  refine ⟨fun w ↦ A (ξ w), A.contDiff.comp_contDiffOn hξ, ⟨K, hK, hKs, ?_⟩, ?_, ?_⟩
  · exact (tsupport_comp_subset (map_zero A) ξ).trans hsupp
  · intro i z hz
    exact hF i z (Submodule.mem_map_of_mem (hFξ i z hz))
  · filter_upwards [(jetFibre A).coeFn_compLpL (p := 4) x, hx, ae_mem_polygonOpenDisc S]
      with z h1 h2 hz
    rw [h1, h2, weightedJet_fibre A hξ hz]

/-- **The fibre map of completions.** -/
@[expose] def fibreW1p (A : V →L[ℝ] V') (hF : ∀ i z, (F i z).map (A : V →ₗ[ℝ] V') ≤ F' i z) :
    PolygonW1p S d F 4 →L[ℝ] PolygonW1p S d F' 4 :=
  (((jetFibre A).compLpL 4 S.measure).comp (PolygonW1p S d F 4).subtypeL).codRestrict
    (PolygonW1p S d F' 4)
    (fun x ↦ PolygonBodyLocalization.mapsTo_closedSpan_of_mapsTo_core _ (fibre_mapsTo_core A hF)
      x.property)

theorem fibreW1p_ae (A : V →L[ℝ] V') (hF : ∀ i z, (F i z).map (A : V →ₗ[ℝ] V') ≤ F' i z)
    (x : PolygonW1p S d F 4) :
    ((fibreW1p A hF x).val : ℂ → V' × V' × V') =ᵐ[S.measure] fun z ↦ jetFibre A (x.val z) :=
  (jetFibre A).coeFn_compLpL (p := 4) x.val

/-- **The fibre map of targets** `y ↦ A ∘ y`. -/
@[expose] def fibreLp (A : V →L[ℝ] V') : PolygonLp (V := V) S 4 →L[ℝ] PolygonLp (V := V') S 4 :=
  A.compLpL 4 S.measure

theorem capOperator_comp_fibreW1p {A : V →L[ℝ] V'} (hF : ∀ i z, (F i z).map (A : V →ₗ[ℝ] V') ≤ F' i z)
    {J : V →L[ℝ] V} {J' : V' →L[ℝ] V'} (hA : ∀ v, A (J v) = J' (A v)) :
    (capOperator S d F' J').comp (fibreW1p A hF) = (fibreLp A).comp (capOperator S d F J) := by
  ext1 x
  apply Lp.ext
  change (capOperator S d F' J' (fibreW1p A hF x) : ℂ → V') =ᵐ[S.measure]
    (A.compLpL 4 S.measure (capOperator S d F J x) : ℂ → V')
  filter_upwards [capOperator_ae J' (fibreW1p A hF x), fibreW1p_ae A hF x,
    A.coeFn_compLpL (p := 4) (capOperator S d F J x), capOperator_ae J x] with z h1 h2 h3 h4
  rw [h1, h3, h4, h2]
  have h := capSymbol_jetFibre hA (x.val z)
  rw [capSymbol_apply, capSymbol_apply] at h
  exact h

variable (A : V ≃L[ℝ] V') (hF : ∀ i z, F' i z = (F i z).map (A : V →ₗ[ℝ] V'))

include hF in
theorem fibre_planes_le : ∀ i z, (F i z).map ((A : V →L[ℝ] V') : V →ₗ[ℝ] V') ≤ F' i z :=
  fun i z ↦ (hF i z).symm.le

include hF in
theorem fibre_planes_le_symm :
    ∀ i z, (F' i z).map ((A.symm : V' →L[ℝ] V) : V' →ₗ[ℝ] V) ≤ F i z := by
  intro i z
  rw [hF i z]
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hv
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hw
  simpa using hu

/-- **The equivalence of completions** induced by a fibre isomorphism. -/
@[expose] def fibreEquivW1p : PolygonW1p S d F 4 ≃L[ℝ] PolygonW1p S d F' 4 :=
  ContinuousLinearEquiv.equivOfInverse (fibreW1p (A : V →L[ℝ] V') (fibre_planes_le A hF))
    (fibreW1p (A.symm : V' →L[ℝ] V) (fibre_planes_le_symm A hF))
    (fun x ↦ by
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [fibreW1p_ae (A.symm : V' →L[ℝ] V) (fibre_planes_le_symm A hF)
          (fibreW1p (A : V →L[ℝ] V') (fibre_planes_le A hF) x),
        fibreW1p_ae (A : V →L[ℝ] V') (fibre_planes_le A hF) x] with z h1 h2
      rw [h1, h2]
      simp [jetFibre_apply])
    (fun x ↦ by
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [fibreW1p_ae (A : V →L[ℝ] V') (fibre_planes_le A hF)
          (fibreW1p (A.symm : V' →L[ℝ] V) (fibre_planes_le_symm A hF) x),
        fibreW1p_ae (A.symm : V' →L[ℝ] V) (fibre_planes_le_symm A hF) x] with z h1 h2
      rw [h1, h2]
      simp [jetFibre_apply])

/-- **The equivalence of targets** induced by a fibre isomorphism. -/
@[expose] def fibreEquivLp : PolygonLp (V := V) S 4 ≃L[ℝ] PolygonLp (V := V') S 4 :=
  ContinuousLinearEquiv.equivOfInverse (fibreLp (S := S) (A : V →L[ℝ] V'))
    (fibreLp (S := S) (A.symm : V' →L[ℝ] V))
    (fun y ↦ by
      apply Lp.ext
      filter_upwards [(A.symm : V' →L[ℝ] V).coeFn_compLpL (p := 4)
          ((A : V →L[ℝ] V').compLpL 4 S.measure y), (A : V →L[ℝ] V').coeFn_compLpL (p := 4) y]
        with z h1 h2
      change ((A.symm : V' →L[ℝ] V).compLpL 4 S.measure
        ((A : V →L[ℝ] V').compLpL 4 S.measure y) : ℂ → V) z = y z
      rw [h1, h2]
      simp)
    (fun y ↦ by
      apply Lp.ext
      filter_upwards [(A : V →L[ℝ] V').coeFn_compLpL (p := 4)
          ((A.symm : V' →L[ℝ] V).compLpL 4 S.measure y), (A.symm : V' →L[ℝ] V).coeFn_compLpL (p := 4) y]
        with z h1 h2
      change ((A : V →L[ℝ] V').compLpL 4 S.measure
        ((A.symm : V' →L[ℝ] V).compLpL 4 S.measure y) : ℂ → V') z = y z
      rw [h1, h2]
      simp)

variable {J : V →L[ℝ] V} {J' : V' →L[ℝ] V'} (hA : ∀ v, A (J v) = J' (A v))

include hF hA in
theorem capOperator_fibre_conj :
    ((fibreEquivLp (S := S) A : PolygonLp (V := V) S 4 →L[ℝ] PolygonLp (V := V') S 4)).comp
        (capOperator S d F J) =
      (capOperator S d F' J').comp
        (fibreEquivW1p (S := S) (d := d) A hF : PolygonW1p S d F 4 →L[ℝ] PolygonW1p S d F' 4) :=
  (capOperator_comp_fibreW1p (fibre_planes_le A hF) hA).symm

include hF hA in
/-- **A3: fibre conjugation preserves the Fredholm status of the literal cap operator.** -/
theorem capOperator_fibre_isFredholm_iff :
    (capOperator S d F J).IsFredholm ↔ (capOperator S d F' J').IsFredholm :=
  ContinuousLinearMap.isFredholm_iff_of_comp_eq (fibreEquivW1p (S := S) (d := d) A hF)
    (fibreEquivLp A) (capOperator_fibre_conj A hF hA)

include hF hA in
/-- **A3: fibre conjugation preserves the index of the literal cap operator.** -/
theorem capOperator_fibre_index_eq :
    (capOperator S d F J).index = (capOperator S d F' J').index := by
  have h : capOperator S d F' J' = (((fibreEquivLp (S := S) A : PolygonLp (V := V) S 4 →L[ℝ]
      PolygonLp (V := V') S 4)).comp (capOperator S d F J)).comp
      ((fibreEquivW1p (S := S) (d := d) A hF).symm : PolygonW1p S d F' 4 →L[ℝ]
        PolygonW1p S d F 4) := by
    rw [capOperator_fibre_conj A hF hA]
    ext1 x
    simp
  rw [h, ContinuousLinearMap.index_comp_equiv, ContinuousLinearMap.index_equiv_comp]

section Caps

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
  {Ω : SymplecticForm V} {J₁ : AlmostComplexStructure V} {Λs Λe : Submodule ℝ V}
  {Ω' : SymplecticForm V'} {J₁' : AlmostComplexStructure V'} {Λs' Λe' : Submodule ℝ V'}

/-- **T-J for input caps.** A fibre isomorphism `A` with `A ∘ K = K' ∘ A`, carrying the planes of the
cap path `γ` to those of `γ'`, preserves the Fredholm status and the index of the literal input cap
operator, at every end, depth and weight. -/
theorem inputCap_fibre_transport (γ : CapPath Ω J₁ Λs Λe) (γ' : CapPath Ω' J₁' Λs' Λe')
    (A : V ≃L[ℝ] V') {K : V →L[ℝ] V} {K' : V' →L[ℝ] V'} (hA : ∀ v, A (K v) = K' (A v))
    (hγ : ∀ x, γ'.plane x = (γ.plane x).map (A : V →ₗ[ℝ] V')) (i : Fin (n + 1)) (L δ : ℝ) :
    ((capOperator (inputCapSobolevData R i L δ) (inputCapDomain d) (inputCapPlanes R γ i L)
        K).IsFredholm ↔
      (capOperator (inputCapSobolevData R i L δ) (inputCapDomain d) (inputCapPlanes R γ' i L)
        K').IsFredholm) ∧
    (capOperator (inputCapSobolevData R i L δ) (inputCapDomain d) (inputCapPlanes R γ i L) K).index =
      (capOperator (inputCapSobolevData R i L δ) (inputCapDomain d) (inputCapPlanes R γ' i L)
        K').index := by
  have hF : ∀ k z, inputCapPlanes R γ' i L k z =
      (inputCapPlanes R γ i L k z).map (A : V →ₗ[ℝ] V') := fun _ z ↦ hγ _
  exact ⟨capOperator_fibre_isFredholm_iff A hF hA, capOperator_fibre_index_eq A hF hA⟩

/-- **T-J for the output cap.** -/
theorem outputCap_fibre_transport (γ : CapPath Ω J₁ Λs Λe) (γ' : CapPath Ω' J₁' Λs' Λe')
    (A : V ≃L[ℝ] V') {K : V →L[ℝ] V} {K' : V' →L[ℝ] V'} (hA : ∀ v, A (K v) = K' (A v))
    (hγ : ∀ x, γ'.plane x = (γ.plane x).map (A : V →ₗ[ℝ] V')) (L δ : ℝ) :
    ((capOperator (outputCapSobolevData R L δ) (outputCapDomain d hn) (outputCapPlanes R γ L)
        K).IsFredholm ↔
      (capOperator (outputCapSobolevData R L δ) (outputCapDomain d hn) (outputCapPlanes R γ' L)
        K').IsFredholm) ∧
    (capOperator (outputCapSobolevData R L δ) (outputCapDomain d hn) (outputCapPlanes R γ L) K).index =
      (capOperator (outputCapSobolevData R L δ) (outputCapDomain d hn) (outputCapPlanes R γ' L)
        K').index := by
  have hF : ∀ k z, outputCapPlanes R γ' L k z =
      (outputCapPlanes R γ L k z).map (A : V →ₗ[ℝ] V') := fun _ z ↦ hγ _
  exact ⟨capOperator_fibre_isFredholm_iff A hF hA, capOperator_fibre_index_eq A hF hA⟩

end Caps

end JainFirst.Unconditional.Polygon.Caps.Degree
