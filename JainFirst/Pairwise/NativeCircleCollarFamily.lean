module

public import JainFirst.Pairwise.NativeCircleEdgeCollar
public import JainFirst.Pairwise.NativeCollarOverlap

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

/-- The nonpolar band in the actual complex chart. -/
def complexLiftDomain : Opens (ℂ × ℂ) :=
  ⟨{z | |z.2.im| < 2}, isOpen_lt ((Complex.continuous_im.comp continuous_snd).abs)
    continuous_const⟩

/-- The latitude read from the actual imaginary coordinate. -/
def complexLiftHeight (z : complexLiftDomain) : heightDomain :=
  ⟨(z : ℂ × ℂ).2.im / 2, by
    have hz : |(z : ℂ × ℂ).2.im| < 2 := z.property
    have h := abs_lt.mp hz
    constructor <;> linarith⟩

theorem contMDiff_complexLiftHeight : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ complexLiftHeight := by
  apply (_root_.ContMDiff.subtypeVal_comp_iff heightDomain _).mp
  exact ((Complex.imCLM.contDiff.comp contDiff_snd).div_const 2).contMDiff.comp
    contMDiff_subtype_val

/-- The actual smooth circle-fibre lift on the whole nonpolar complex chart.
The reduced longitude is allowed to be periodic; this map is not claimed to be injective. -/
def complexCircleLift (p : complexLiftDomain × Circle) : ℂ × (UnitSphere × UnitSphere) :=
  ((p.1 : ℂ × ℂ).1,
    (lift (complexLiftHeight p.1, Circle.exp (Real.pi + 2 * (p.1 : ℂ × ℂ).2.re)) p.2).val)

theorem contMDiff_complexCircleLift :
    ContMDiff (𝓘(ℝ, ℂ × ℂ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2))) ∞
      complexCircleLift := by
  have hz : ContMDiff (𝓘(ℝ, ℂ × ℂ).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun p : complexLiftDomain × Circle => (p.1 : ℂ × ℂ)) :=
    contMDiff_subtype_val.comp contMDiff_fst
  have hh : ContMDiff (𝓘(ℝ, ℂ × ℂ).prod (𝓡 1)) 𝓘(ℝ) ∞
      (fun p : complexLiftDomain × Circle => complexLiftHeight p.1) :=
    contMDiff_complexLiftHeight.comp contMDiff_fst
  have hr : ContMDiff (𝓘(ℝ, ℂ × ℂ).prod (𝓡 1)) 𝓘(ℝ) ∞
      (fun p : complexLiftDomain × Circle => Real.pi + 2 * (p.1 : ℂ × ℂ).2.re) :=
    contMDiff_const.add (contMDiff_const.mul
      ((Complex.reCLM.contDiff.comp contDiff_snd).contMDiff.comp hz))
  have hn : ContMDiff (M' := heightDomain) (𝓘(ℝ, ℂ × ℂ).prod (𝓡 1)) 𝓘(ℝ) ∞
      (fun p : complexLiftDomain × Circle => (negHeight (complexLiftHeight p.1) : heightDomain)) := by
    apply (_root_.ContMDiff.subtypeVal_comp_iff heightDomain _).mp
    change ContMDiff (𝓘(ℝ, ℂ × ℂ).prod (𝓡 1)) 𝓘(ℝ) ∞
      (fun p : complexLiftDomain × Circle => -(complexLiftHeight p.1 : ℝ))
    have hv : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Subtype.val : heightDomain → ℝ) :=
      contMDiff_subtype_val
    exact (hv.comp hh).neg
  exact (contDiff_fst.contMDiff.comp hz).prodMk
    ((contMDiff_circlePoint.comp (hh.prodMk ((contMDiff_circleExp.comp hr).mul contMDiff_snd))).prodMk
      (contMDiff_circlePoint.comp (hn.prodMk contMDiff_snd)))

/-- A direct substitution of the displayed complex coordinates gives the same
native collar as the previously proved circle-fibre embedding. -/
theorem nativeCircleCollar_eq_complexCircleLift {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) (ν : ℂ) (p : circleCollarDomain hR σ v ν × Circle) :
    nativeCircleCollar hR σ v ν p =
      complexCircleLift (⟨complexFlattenedGraph R σ v ν p.1, p.1.property.2.1⟩, p.2) := rfl

/-- The actual open source of the nonpolar circle-fibre deformation. -/
def circleCollarFamilyDomain {R : ℝ} (hR : 0 < R) (σ : ℝ) (ν : ℂ) :
    Opens (ℝ × graphCollarDomain R) :=
  ⟨{p | |(nativeFlattenedCollar R σ p.1 ν p.2).2.im| < 2},
    isOpen_lt ((Complex.continuous_im.comp
      (contMDiff_nativeFlattenedCollar_family hR σ ν).continuous.snd).abs) continuous_const⟩

/-- The family takes values in the actual open complex band. -/
def circleCollarFamilyGraph {R : ℝ} (hR : 0 < R) (σ : ℝ) (ν : ℂ)
    (p : circleCollarFamilyDomain hR σ ν) : complexLiftDomain :=
  ⟨nativeFlattenedCollar R σ (p : ℝ × graphCollarDomain R).1 ν p.val.2, p.property⟩

theorem contMDiff_circleCollarFamilyGraph {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (ν : ℂ) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, TraceBase)) 𝓘(ℝ, ℂ × ℂ) ∞
      (circleCollarFamilyGraph hR σ ν) := by
  apply (_root_.ContMDiff.subtypeVal_comp_iff complexLiftDomain _).mp
  have h := (contMDiff_nativeFlattenedCollar_family hR σ ν).comp
    (contMDiff_subtype_val (U := circleCollarFamilyDomain hR σ ν))
  exact h.fst.prodMk_space h.snd

/-- The actual circle-fibre deformation into the native ambient manifold. -/
def nativeCircleCollarFamily {R : ℝ} (hR : 0 < R) (σ : ℝ) (ν : ℂ)
    (p : circleCollarFamilyDomain hR σ ν × Circle) : ℂ × (UnitSphere × UnitSphere) :=
  complexCircleLift (circleCollarFamilyGraph hR σ ν p.1, p.2)

/-- Joint native smoothness of the entire nonpolar circle-fibre deformation,
including the deformation parameter and the actual circular fibre. -/
theorem contMDiff_nativeCircleCollarFamily {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (ν : ℂ) :
    ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ, TraceBase)).prod (𝓡 1))
      (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2))) ∞ (nativeCircleCollarFamily hR σ ν) :=
  contMDiff_complexCircleLift.comp
    (((contMDiff_circleCollarFamilyGraph hR σ ν).comp contMDiff_fst).prodMk contMDiff_snd)

/-- The embedding's source is the corresponding slice of the actual smooth family. -/
def circleCollarFamilySlice {R : ℝ} (hR : 0 < R) (σ v : ℝ) (ν : ℂ)
    (p : circleCollarDomain hR σ v ν × Circle) : circleCollarFamilyDomain hR σ ν × Circle :=
  (⟨(v, circleCollarInclusion hR σ v ν p.1), p.1.property.2.1⟩, p.2)

/-- Literal equality between the family slice and the native Lagrangian embedding. -/
theorem nativeCircleCollarFamily_slice {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) (ν : ℂ) :
    nativeCircleCollarFamily hR σ ν ∘ circleCollarFamilySlice hR σ v ν =
      nativeCircleCollar hR σ v ν := rfl

/-- The actual rounded trace point, in the nonpolar complex band. -/
def circleCollarOriginalGraph {R : ℝ} (hR : 0 < R) (σ : ℝ) (hσ : σ ^ 2 = 1)
    (ν : ℂ) (p : circleCollarDomain hR σ 0 ν) : complexLiftDomain :=
  ⟨roundedComplexTraceCollar R σ ν (graphR (RoundedAbsoluteValue.scaled R) σ p)
    (graphTau (RoundedAbsoluteValue.scaled R) σ p), by
    have he := nativeFlattenedCollar_at_start hR σ hσ ν (circleCollarInclusion hR σ 0 ν p)
    dsimp only [circleCollarInclusion] at he
    change |(roundedComplexTraceCollar R σ ν _ _).2.im| < 2
    rw [← he]
    exact p.property.2.1⟩

/-- The actual time-zero lift is exactly the original rounded sphere trace. -/
theorem nativeCircleCollar_at_start {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (ν : ℂ) (p : circleCollarDomain hR σ 0 ν × Circle) :
    nativeCircleCollar hR σ 0 ν p =
      complexCircleLift (circleCollarOriginalGraph hR σ hσ ν p.1, p.2) := by
  rw [nativeCircleCollar_eq_complexCircleLift]
  apply congrArg complexCircleLift
  apply Prod.ext
  · apply Subtype.ext
    exact nativeFlattenedCollar_at_start hR σ hσ ν (circleCollarInclusion hR σ 0 ν p.1)
  · rfl

/-- The product end point is the literal product formula in the complex chart. -/
def circleCollarProductGraph {R : ℝ} (hR : 0 < R) (σ : ℝ) (ν : ℂ)
    (p : circleCollarDomain hR σ 1 ν) (hp : |(p : TraceBase).1| < R / 16) : complexLiftDomain :=
  ⟨(ν * ((p : TraceBase).1 : ℂ),
      ν * (((σ * RoundedAbsoluteValue.scaled R (p : TraceBase).2 : ℝ) : ℂ) -
        Complex.I * ((p : TraceBase).2 : ℂ))), by
    have he := nativeFlattenedCollar_product hR σ ν (circleCollarInclusion hR σ 1 ν p) hp
    change |(ν * (((σ * RoundedAbsoluteValue.scaled R (p : TraceBase).2 : ℝ) : ℂ) -
      Complex.I * ((p : TraceBase).2 : ℂ))).im| < 2
    have hi := congrArg (fun z : ℂ × ℂ => z.2.im) he
    dsimp only [circleCollarInclusion] at hi
    rw [← hi]
    exact p.property.2.1⟩

/-- Exact agreement with the lifted product end on the inner collar. -/
theorem nativeCircleCollar_product {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (ν : ℂ) (p : circleCollarDomain hR σ 1 ν × Circle)
    (hp : |(p.1 : TraceBase).1| < R / 16) :
    nativeCircleCollar hR σ 1 ν p =
      complexCircleLift (circleCollarProductGraph hR σ ν p.1 hp, p.2) := by
  rw [nativeCircleCollar_eq_complexCircleLift]
  apply congrArg complexCircleLift
  apply Prod.ext
  · apply Subtype.ext
    exact nativeFlattenedCollar_product hR σ ν (circleCollarInclusion hR σ 1 ν p.1) hp
  · rfl

/-- On the outer collar overlap the two actual complex maps agree. -/
theorem circleCollar_overlap_eq_start {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (v : ℝ) (ν : ℂ)
    (p : circleCollarDomain hR σ v ν) (hp : R / 8 < |(p : TraceBase).1|) :
    complexFlattenedGraph R σ v ν p = complexFlattenedGraph R σ 0 ν p :=
  (nativeFlattenedCollar_rounded_overlap hR σ hσ v ν
    (circleCollarInclusion hR σ v ν p) hp).trans
      (nativeFlattenedCollar_at_start hR σ hσ ν
        (circleCollarInclusion hR σ v ν p)).symm

/-- The unchanged overlap point belongs to the actual time-zero source. -/
def circleCollarOverlapAtStart {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (v : ℝ) (ν : ℂ)
    (p : circleCollarDomain hR σ v ν) (hp : R / 8 < |(p : TraceBase).1|) :
    circleCollarDomain hR σ 0 ν :=
  ⟨p, by
    refine ⟨p.property.1, ?_⟩
    change |(complexFlattenedGraph R σ 0 ν p).2.im| < 2 ∧
      |(complexFlattenedGraph R σ 0 ν p).2.re| < Real.pi / 2
    rw [← circleCollar_overlap_eq_start hR σ hσ v ν p hp]
    exact p.property.2⟩

/-- The deformation fixes the actual lifted trace on the outer overlap, for
every circle fibre point. This is the literal equality used in smooth gluing. -/
theorem nativeCircleCollar_overlap {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (v : ℝ) (ν : ℂ)
    (p : circleCollarDomain hR σ v ν × Circle) (hp : R / 8 < |(p.1 : TraceBase).1|) :
    nativeCircleCollar hR σ v ν p = nativeCircleCollar hR σ 0 ν
      (circleCollarOverlapAtStart hR σ hσ v ν p.1 hp, p.2) := by
  rw [nativeCircleCollar_eq_complexCircleLift, nativeCircleCollar_eq_complexCircleLift]
  apply congrArg complexCircleLift
  apply Prod.ext
  · apply Subtype.ext
    exact circleCollar_overlap_eq_start hR σ hσ v ν p.1 hp
  · rfl

end JainFirst.Pairwise.GraphTrace
