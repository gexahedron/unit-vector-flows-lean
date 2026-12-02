module

public import JainFirst.Pairwise.NativeTraceHandle
public import JainFirst.Pairwise.NativeSurgeryHandle

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped unitInterval ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

open NativeSurgeryHandle RoundedAbsoluteValue DoubleMappingCylinder

set_option backward.isDefEq.respectTransparency false

/-- Interior points of the rectangle have strictly smaller retained planar
coordinate than the two attaching sections. -/
theorem traceHandleRectangle_base_lt {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) (p : I × I)
    (hp0 : 0 < (p.1 : ℝ)) (hp1 : (p.1 : ℝ) < 1) :
    (stretchedHandleBase R (traceHandleRectangle hR ν q hq p)).1 < q := by
  let d := collarCoordinate p.2 / (2 * ν.im)
  let ρ := incomingRadius (q,-d)
  let τ := (2 * (p.1 : ℝ) - 1) * ρ
  have hρ : 0 < ρ := incomingRadius_pos (q,-d) (by linarith)
  have hρq : q ≤ ρ := incomingRadius_fst_le (q,-d)
  have hτ : |τ| < ρ := by
    have hu : |2 * (p.1 : ℝ) - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    dsimp only [τ]
    rw [abs_mul, abs_of_pos hρ]
    nlinarith
  have hF : scaled R τ < ρ := by
    by_cases h : R ≤ |τ|
    · rw [scaled_eq_abs_of_radius_le hR h]
      exact hτ
    · have hu := roundedRadius_upper_bound hR τ
      have ht := lt_of_not_ge h
      linarith
  have hr := traceHandleRectangle_re_gt_half hR hν hunit q hq hq1 p
  rw [stretchedHandleBase_unchanged R _ (by linarith)]
  change (q / incomingRadius (q, -1 * collarCoordinate p.2 / (2 * ν.im))) *
    scaled R ((2 * (p.1 : ℝ) - 1) *
      (1 * incomingRadius (q, -1 * collarCoordinate p.2 / (2 * ν.im)))) < q
  simp only [one_mul, neg_one_mul, neg_div]
  change (q / ρ) * scaled R τ < q
  calc
    (q / ρ) * scaled R τ < (q / ρ) * ρ :=
      mul_lt_mul_of_pos_left hF (div_pos (by linarith) hρ)
    _ = q := div_mul_cancel₀ _ hρ.ne'

theorem incomingFacePlanar_base {R : ℝ} (hR : 0 < R)
    (κ : ℝ) (hκ : κ ^ 2 = 1) {ν : ℂ} (hν : ν.re = -ν.im) (hn : ν ≠ 0)
    (q : ℝ) (hq : 5 * R < q) :
    (ν⁻¹ * incomingFacePlanar R κ ν q).re = q := by
  let p := incomingTraceCoordinates hR κ hκ (⟨(q,0),hq⟩ : incomingEndDomain R)
  have he := congrArg Prod.fst (handleAmbientBase_completedHandle R hn p.val)
  change (handleAmbientBase ν (completedLocalTrace R ν p)).1 =
    (stretchedHandleBase R p).1 at he
  dsimp only [p] at he
  rw [completedLocalTrace_incoming_coordinates hR κ hκ hν,
    incomingTraceCoordinates_base] at he
  exact he

theorem nativeTraceHandle_retained_base {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) (p : I × Annulus) :
    (ν⁻¹ * (nativeTraceHandle hR hν hunit q hq hq1 p).1).re =
      (stretchedHandleBase R (traceHandleRectangle hR ν q hq (p.1,p.2.2))).1 := by
  have hn : ν ≠ 0 := by intro h; simp [h] at hunit
  exact congrArg Prod.fst (handleAmbientBase_completedHandle R hn
    (traceHandleRectangle hR ν q hq (p.1,p.2.2)).val)

/-- The two whole end surfaces occupy different planar levels. -/
theorem incomingFacePlanar_ne {R : ℝ} (hR : 0 < R) {ν : ℂ} (hνi : ν.im ≠ 0)
    (q : ℝ) : incomingFacePlanar R (-1) ν q ≠ incomingFacePlanar R 1 ν q := by
  intro he
  have hi := congrArg Complex.im he
  have hb : (8 : ℝ) * R * ν.im ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hR.ne') hνi
  apply hb
  dsimp [incomingFacePlanar] at hi
  nlinarith

/-- The complete torus at its actual incoming planar level. -/
def nativeTraceTorusEnd (R : ℝ) (ν : ℂ) (q : ℝ) : C(Torus, ℂ × (UnitSphere × UnitSphere)) :=
  ⟨fun x => (incomingFacePlanar R (-1) ν q, torusAmbient x),
    continuous_const.prodMk torusAmbient.continuous⟩

/-- The complete sphere, including both poles, at the other incoming level. -/
def nativeTraceSphereEnd (R : ℝ) (ν : ℂ) (q : ℝ) : C(UnitSphere, ℂ × (UnitSphere × UnitSphere)) :=
  ⟨fun x => (incomingFacePlanar R 1 ν q, sphereAmbient x),
    continuous_const.prodMk sphereAmbient.continuous⟩

theorem nativeTraceTorusEnd_injective (R : ℝ) (ν : ℂ) (q : ℝ) :
    Function.Injective (nativeTraceTorusEnd R ν q) :=
  fun _ _ he => torusAmbient_injective (congrArg Prod.snd he)

theorem nativeTraceSphereEnd_injective (R : ℝ) (ν : ℂ) (q : ℝ) :
    Function.Injective (nativeTraceSphereEnd R ν q) :=
  fun _ _ he => sphereAmbient_injective (congrArg Prod.snd he)

/-- The concrete compact connecting map, as a continuous map for quotient descent. -/
def nativeTraceHandleMap {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) :
    C(I × Annulus, ℂ × (UnitSphere × UnitSphere)) :=
  ⟨nativeTraceHandle hR hν hunit q hq hq1,
    continuous_nativeTraceHandle hR hν hunit q hq hq1⟩

/-- The actual native maps descend to the already constructed shortened core.
No comparison map or compatibility witness is supplied as a hypothesis. -/
def nativeTraceCoreMap {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) :
    C(Core, ℂ × (UnitSphere × UnitSphere)) :=
  DoubleMappingCylinder.lift (nativeTraceTorusEnd R ν q)
    (nativeTraceHandleMap hR hν hunit q hq hq1) (nativeTraceSphereEnd R ν q)
    (nativeTraceHandle_zero hR hν hunit q hq hq1)
    (nativeTraceHandle_one hR hν hunit q hq hq1)

end JainFirst.Pairwise.GraphTrace
