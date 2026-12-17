module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Extension
public import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# Anti-invariant extension in a compatible Cayley chart

An invariant scalar cutoff preserves anti-invariance of the compatible Cayley
interpolation. Thus a prescribed anti-invariant structure near a closed set
extends relative to an anti-invariant background without a metric square root.
-/

@[expose] public noncomputable section

open Bundle Function Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

/-- Simultaneous negation of the endpoints negates the Cayley interpolation. -/
theorem cayleyPathFormula_neg {R : Type*} [Ring R] [Algebra ℝ R]
    (b : ℝ) (A B : R) :
    cayleyPathFormula b (-A) (-B) = -cayleyPathFormula b A B := by
  simp only [cayleyPathFormula_def, cayleyFormula_def, neg_mul, mul_neg, neg_neg]

/-- An anti-intertwiner of both endpoints is an anti-intertwiner of their
entire Cayley segment. -/
theorem cayleyPathFormula_anti {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃L[ℝ] W) (b : ℝ) {A B : V →L[ℝ] V} {A' B' : W →L[ℝ] W}
    (hA : ∀ v, A' (e v) = -e (A v)) (hB : ∀ v, B' (e v) = -e (B v))
    (v : V) :
    cayleyPathFormula b A' B' (e v) = -e (cayleyPathFormula b A B v) := by
  have h := e.apply_cayleyPathFormula_apply b
    (A := A) (B := B) (A' := -A') (B' := -B')
    (fun w ↦ by simp only [neg_apply, hA, neg_neg])
    (fun w ↦ by simp only [neg_apply, hB, neg_neg]) v
  rw [cayleyPathFormula_neg, neg_apply] at h
  simpa only [neg_neg] using (congrArg Neg.neg h).symm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Averaging a scalar cutoff with its involutive pullback preserves its
range and support, and makes it invariant. -/
theorem exists_invariant_smooth_cutoff [T2Space M] [SigmaCompactSpace M]
    (ρ : M ≃ₘ⟮I, I⟯ M) (hρ : Involutive ρ)
    {K U : Set M} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hKρ : ∀ x, ρ x ∈ K ↔ x ∈ K) (hUρ : ∀ x, ρ x ∈ U ↔ x ∈ U) :
    ∃ b : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ b ∧ (∀ x, b x ∈ Icc 0 1) ∧
      tsupport b ⊆ U ∧ (∀ x ∈ K, b x = 1) ∧ (∀ x, b (ρ x) = b x) := by
  obtain ⟨f, hf, hrange, hsupp, hone⟩ :=
    hK.exists_contMDiff_tsupport_subset_eq_one_iff (I := I) hU hKU
  let b : M → ℝ := fun x ↦ (f x + f (ρ x)) / 2
  have hbs : support b ⊆ tsupport f ∪ ρ ⁻¹' tsupport f := by
    intro x hx
    by_contra hn
    have h₀ : f x = 0 := image_eq_zero_of_notMem_tsupport (not_or.mp hn).1
    have h₁ : f (ρ x) = 0 := image_eq_zero_of_notMem_tsupport (not_or.mp hn).2
    exact hx (by simp [b, h₀, h₁])
  have hbt : tsupport b ⊆ tsupport f ∪ ρ ⁻¹' tsupport f :=
    closure_minimal hbs ((isClosed_tsupport f).union
      ((isClosed_tsupport f).preimage ρ.continuous))
  refine ⟨b, ?_, ?_, ?_, ?_, ?_⟩
  · have hh : ContDiff ℝ ∞ (fun r : ℝ ↦ r / 2) := contDiff_id.div_const 2
    exact hh.contMDiff.comp (hf.add (hf.comp ρ.contMDiff))
  · intro x
    have h₀ := hrange x
    have h₁ := hrange (ρ x)
    change 0 ≤ (f x + f (ρ x)) / 2 ∧ (f x + f (ρ x)) / 2 ≤ 1
    constructor <;> linarith [h₀.1, h₀.2, h₁.1, h₁.2]
  · intro x hx
    rcases hbt hx with hx | hx
    · exact hsupp hx
    · exact (hUρ x).mp (hsupp hx)
  · intro x hx
    simp only [b, (hone x).mp hx, (hone (ρ x)).mp ((hKρ x).mpr hx)]
    norm_num
  · intro x
    simp only [b, hρ x, add_comm]

variable {σ : SmoothTwoForm I M} {J₀ J₁ : SmoothAlmostComplexStructure I M}

private theorem structureField_smooth (J : SmoothAlmostComplexStructure I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        x (LinearMap.toContinuousLinearMap (J.almostComplexStructureAt x).toLinearMap)) := by
  refine J.toEndomorphism.contMDiff.congr fun x ↦ ?_
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
  congr 1

/-- The pointwise compatible Cayley interpolation is a smooth global structure
for any smooth weight in the unit interval. Its explicit formula is retained. -/
theorem exists_smooth_compatible_cayley (h₀ : σ.Compatible J₀) (h₁ : σ.Compatible J₁)
    (b : M → ℝ) (hb : ∀ x, b x ∈ Icc 0 1) (hs : ContMDiff I 𝓘(ℝ) ∞ b) :
    ∃ J : SmoothAlmostComplexStructure I M, σ.Compatible J ∧
      (∀ x, b x = 0 → J.toEndomorphism x = J₀.toEndomorphism x) ∧
      (∀ x, b x = 1 → J.toEndomorphism x = J₁.toEndomorphism x) ∧
      (∀ x, J.toEndomorphism x =
        cayleyPathFormula (b x) (J₀.toEndomorphism x) (J₁.toEndomorphism x)) := by
  let hlocal := fun x (_ : x ∈ (univ : Set M)) ↦ h₁.compatibleAt x
  let L := h₀.isNondegenerate.cutoffInterp (f := id) h₀.compatibleAt hlocal b hb
  let J : SmoothAlmostComplexStructure I M :=
    { toEndomorphism := ⟨fun x ↦ LinearMap.toContinuousLinearMap (L x).toLinearMap,
        h₀.isNondegenerate.contMDiff_cutoffInterp (f := id) h₀.compatibleAt hlocal b hb
          contMDiff_id isOpen_univ (structureField_smooth J₀)
          (structureField_smooth J₁).contMDiffOn hs (subset_univ _)⟩
      square_neg := fun x ↦ by
        ext v
        exact (L x).apply_apply v }
  have hJ (x : M) : J.almostComplexStructureAt x = L x := by
    apply AlmostComplexStructure.toLinearMap_injective
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
    exact LinearMap.coe_toContinuousLinearMap _
  have hJe (x : M) : J.toEndomorphism x =
      LinearMap.toContinuousLinearMap (L x).toLinearMap := rfl
  refine ⟨J, h₀.isNondegenerate.compatible_iff.mpr (fun x ↦ ?_), ?_, ?_, ?_⟩
  · rw [hJ]
    exact h₀.isNondegenerate.compatible_cutoffInterp (f := id) h₀.compatibleAt hlocal b hb x
  · intro x hx
    rw [hJe]
    change LinearMap.toContinuousLinearMap
      (h₀.isNondegenerate.cutoffInterp (f := id) h₀.compatibleAt hlocal b hb x).toLinearMap = _
    rw [h₀.isNondegenerate.cutoffInterp_of_eq_zero
      (f := id) h₀.compatibleAt hlocal b hb hx]
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
    rfl
  · intro x hx
    rw [hJe]
    change LinearMap.toContinuousLinearMap
      (h₀.isNondegenerate.cutoffInterp (f := id) h₀.compatibleAt hlocal b hb x).toLinearMap = _
    rw [h₀.isNondegenerate.cutoffInterp_of_eq_one
      (f := id) h₀.compatibleAt hlocal b hb (mem_univ x) hx]
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
    rfl
  · intro x
    have h := h₀.isNondegenerate.toContinuousLinearMap_cutoffInterp
      (f := id) h₀.compatibleAt hlocal b hb (mem_univ x)
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
      SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap] at h
    exact h

/-- A locally anti-invariant compatible structure extends across a closed
invariant set by an invariant scalar cutoff in the background Cayley chart.
Only the prescribed structure on the support of the cutoff must be
anti-invariant. -/
theorem exists_compatible_anti_extension [T2Space M] [SigmaCompactSpace M]
    (h₀ : σ.Compatible J₀) (h₁ : σ.Compatible J₁)
    (ρ : M ≃ₘ⟮I, I⟯ M) (hρ : Involutive ρ)
    {K U : Set M} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hKρ : ∀ x, ρ x ∈ K ↔ x ∈ K) (hUρ : ∀ x, ρ x ∈ U ↔ x ∈ U)
    (hA₀ : ∀ (x : M) (v : TangentSpace I x),
      J₀ (ρ x) (mfderiv I I ρ x v) = -mfderiv I I ρ x (J₀ x v))
    (hA₁ : ∀ x ∈ U, ∀ v : TangentSpace I x,
      J₁ (ρ x) (mfderiv I I ρ x v) = -mfderiv I I ρ x (J₁ x v)) :
    ∃ J : SmoothAlmostComplexStructure I M, σ.Compatible J ∧
      (∀ x ∈ K, J.toEndomorphism x = J₁.toEndomorphism x) ∧
      (∀ x ∉ U, J.toEndomorphism x = J₀.toEndomorphism x) ∧
      (∀ (x : M) (v : TangentSpace I x),
        J (ρ x) (mfderiv I I ρ x v) = -mfderiv I I ρ x (J x v)) := by
  obtain ⟨b, hs, hb, hsupp, hone, hinv⟩ :=
    exists_invariant_smooth_cutoff ρ hρ hK hU hKU hKρ hUρ
  obtain ⟨J, hJ, hzero, honeJ, hformula⟩ := exists_smooth_compatible_cayley h₀ h₁ b hb hs
  have hoff : ∀ x ∉ U, b x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsupp h))
  refine ⟨J, hJ, fun x hx ↦ honeJ x (hone x hx),
    fun x hx ↦ hzero x (hoff x hx), ?_⟩
  intro x v
  change J.toEndomorphism (ρ x) (mfderiv I I ρ x v) =
    -mfderiv I I ρ x (J.toEndomorphism x v)
  by_cases hx : x ∈ U
  · rw [hformula, hformula, hinv]
    have heq : (show E →L[ℝ] E from mfderiv I I ρ x).IsInvertible :=
      ρ.isInvertible_mfderiv (x := x) (by simp)
    obtain ⟨e, he⟩ := heq
    have hea (w : E) : e w = mfderiv I I ρ x w :=
      congrArg (fun L : E →L[ℝ] E ↦ L w) he
    have ha : ∀ w : E, (J₀.toEndomorphism (ρ x) : E →L[ℝ] E) (e w) =
        -e ((J₀.toEndomorphism x : E →L[ℝ] E) w) := by
      intro w
      calc
        _ = J₀ (ρ x) (mfderiv I I ρ x w) := congrArg (fun z : E ↦ J₀ (ρ x) z) (hea w)
        _ = -mfderiv I I ρ x (J₀ x w) := hA₀ x w
        _ = _ := congrArg Neg.neg (hea (J₀ x w)).symm
    have hb' : ∀ w : E, (J₁.toEndomorphism (ρ x) : E →L[ℝ] E) (e w) =
        -e ((J₁.toEndomorphism x : E →L[ℝ] E) w) := by
      intro w
      calc
        _ = J₁ (ρ x) (mfderiv I I ρ x w) := congrArg (fun z : E ↦ J₁ (ρ x) z) (hea w)
        _ = -mfderiv I I ρ x (J₁ x w) := hA₁ x hx w
        _ = _ := congrArg Neg.neg (hea (J₁ x w)).symm
    let P : E →L[ℝ] E := cayleyPathFormula (b x)
      (J₀.toEndomorphism x) (J₁.toEndomorphism x)
    let Q : E →L[ℝ] E := cayleyPathFormula (b x)
      (J₀.toEndomorphism (ρ x)) (J₁.toEndomorphism (ρ x))
    change Q (mfderiv I I ρ x v) = -mfderiv I I ρ x (P v)
    have hc : Q (e v) = -e (P v) := cayleyPathFormula_anti e (b x) ha hb' v
    exact (congrArg Q (hea v).symm).trans
      (hc.trans (congrArg (fun w : E ↦ -w) (hea (P v))))
  · rw [hzero x (hoff x hx), hzero (ρ x) (by rw [hinv]; exact hoff x hx)]
    exact hA₀ x v

end JainFirst.Floer
