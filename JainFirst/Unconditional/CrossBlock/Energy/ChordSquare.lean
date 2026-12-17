module

public import JainFirst.Pairwise.MixedStageCobordismRelativeTracePlanes
public import JainFirst.Pairwise.TrineSpatialChordDeterminantSection
public import JainFirst.Pairwise.TrineSpatialCappedPhaseClass
public import JainFirst.LabelledSquareDenseMaslovEvaluation
public import JainFirst.Native.StripAnalysis.StripComplexModelChange
public import JainFirst.SquareBoundaryExtension
public import JainFirst.Unconditional.CrossBlock.Energy.PrescribedEndIndex
import all JainFirst.DiscBoundaryWinding
import all JainFirst.SquareBoundaryWinding
import all JainFirst.FramedSquareThomWinding
import all JainFirst.SquareRelativeClass
import all JainFirst.SquareDeterminantSection
import all JainFirst.DeterminantSquareFrame
import all JainFirst.DeterminantSquareBundle
import all JainFirst.Native.SliceStationaryStrips

/-!
# Determinant squares of the fixed cylinder with fixed chord faces

For every point `x` of the fixed cylindrical ambient choose once a nonzero scalar path from the actual
lower determinant section value to the actual upper one (meaningful at chord points, where both are
nonzero). Every compactified square with its lower side on the lower label, its upper side on the upper
label and constant end faces then has a map to the Thom pair of the actual squared tangent determinant
line, with the actual sections `C.value` on the horizontal sides and exactly these fixed paths on the
two vertical faces (`exists_chordSquare`).

Read in the squared determinant frame of a continuous complex tangent frame `Φ` that is constant on the
end faces, its winding is the horizontal angle plus the difference of the two fixed chord-path angles
(`chordSquare_winding`). If boundary frames `E` of Euclidean planes are carried by `Φ` onto the actual
tangent planes, the horizontal angle is the boundary angle of `E` (`chordSquare_horizontalAngle`).
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Function Manifold Set TauCeti
open scoped unitInterval ContDiff Manifold

namespace JainFirst.Unconditional.CrossBlock

open JainFirst.Floer JainFirst.Native.StripAnalysis JainFirst.Pairwise
open JainFirst.Pairwise.TrineThomChain JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

local notation "Fₘ" D:max => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "Core" D:max => mixedStageCobordismRelativeComplexCore D
local notation "DetCore" D:max => mixedStageCobordismRelativeDeterminantCore D
local notation "Ref" D:max => mixedStageCobordismRelativeReference D
local notation "Q" => squareBoundaryPair

attribute [local instance] complexEuclideanRealInnerProduct

/-! ### Directions of nonzero complex numbers -/

theorem coe_puncturedComplexDirection (z : ↥({(0 : ℂ)}ᶜ : Set ℂ)) :
    (puncturedComplexDirection z : ℂ) = ((‖(z : ℂ)‖⁻¹ : ℝ) : ℂ) * (z : ℂ) := by
  change (complSingletonHomotopyEquivSphere (0 : ℂ) z : ℂ) = _
  rw [coe_complSingletonHomotopyEquivSphere_apply, sub_zero, Complex.real_smul]

/-- The direction of a quotient is the quotient of the directions. -/
theorem puncturedComplexDirection_div (w z c : ↥({(0 : ℂ)}ᶜ : Set ℂ))
    (h : (w : ℂ) = (z : ℂ) / (c : ℂ)) :
    puncturedComplexDirection w = puncturedComplexDirection z * (puncturedComplexDirection c)⁻¹ := by
  have hz : (z : ℂ) ≠ 0 := z.2
  have hc : (c : ℂ) ≠ 0 := c.2
  apply Circle.ext
  rw [Circle.coe_mul, Circle.coe_inv, coe_puncturedComplexDirection, coe_puncturedComplexDirection,
    coe_puncturedComplexDirection, h, norm_div]
  have hz' : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  have hc' : (‖(c : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hc
  push_cast
  field_simp

/-- A nonzero continuous complex path read on the unit circle. -/
def nonzeroDirection (a : C(I, ℂ)) (ha : ∀ t, a t ≠ 0) : C(I, Circle) :=
  ⟨fun t ↦ puncturedComplexDirection (⟨a t, ha t⟩ : ↥({(0 : ℂ)}ᶜ : Set ℂ)),
    puncturedComplexDirection.continuous.comp (a.continuous.subtype_mk _)⟩

/-- Multiplying a circle path by a constant does not change its swept angle. -/
theorem circlePathAngle_mul_const (f : C(I, Circle)) (c : Circle) (g : C(I, Circle))
    (h : ∀ t, g t = f t * c) : circlePathAngle g = circlePathAngle f := by
  have hg : g = f * ContinuousMap.const I c := ContinuousMap.ext h
  rw [hg, circlePathAngle_mul, circlePathAngle_const, add_zero]

/-! ### The fixed chord paths -/

variable {D : Type} [Fintype D] {L : Bool → Set (Xₘ D)} (C : MixedStageCobordismRelativeSections D L)

theorem exists_chordScalarPath (x : Xₘ D) :
    ∃ p : C(I, ℂ), (∀ t, p t ≠ 0) ∧
      (C.value false x ≠ 0 → C.value true x ≠ 0 → p 0 = C.value false x ∧ p 1 = C.value true x) := by
  by_cases h : C.value false x ≠ 0 ∧ C.value true x ≠ 0
  · obtain ⟨p, h0, h1, hp⟩ := exists_nonzeroComplexPath _ _ h.1 h.2
    exact ⟨p, hp, fun _ _ ↦ ⟨h0, h1⟩⟩
  · exact ⟨ContinuousMap.const I 1, fun _ ↦ one_ne_zero, fun h₀ h₁ ↦ (h ⟨h₀, h₁⟩).elim⟩

/-- The fixed nonzero scalar path at a point, from the lower to the upper section value. -/
def chordScalarPath (x : Xₘ D) : C(I, ℂ) := Classical.choose (exists_chordScalarPath C x)

theorem chordScalarPath_ne_zero (x : Xₘ D) (t : I) : chordScalarPath C x t ≠ 0 :=
  (Classical.choose_spec (exists_chordScalarPath C x)).1 t

theorem chordScalarPath_ends {x : Xₘ D} (h₀ : C.value false x ≠ 0) (h₁ : C.value true x ≠ 0) :
    chordScalarPath C x 0 = C.value false x ∧ chordScalarPath C x 1 = C.value true x :=
  (Classical.choose_spec (exists_chordScalarPath C x)).2 h₀ h₁

/-- The fixed chord path in the actual squared determinant line over the point. -/
def chordPath (x : Xₘ D) : C(I, (DetCore D).TotalSpace) :=
  scaledLineFrame (DetCore D) (chordScalarPath C x) (ContinuousMap.const I ⟨x, (1 : ℂ)⟩)

theorem chordPath_apply (x : Xₘ D) (t : I) :
    chordPath C x t = (⟨x, chordScalarPath C x t⟩ : (DetCore D).TotalSpace) := by
  change (⟨x, chordScalarPath C x t • (1 : ℂ)⟩ : (DetCore D).TotalSpace) = _
  rw [smul_eq_mul, mul_one]

/-- The swept angle of the fixed chord path. -/
def chordAngle (x : Xₘ D) : ℝ :=
  circlePathAngle (nonzeroDirection (chordScalarPath C x) (chordScalarPath_ne_zero C x))

/-! ### The square of an actual compactified map -/

variable (u : C(I × I, Xₘ D)) (Φ : I × I → (Fₘ D) ≃L[ℂ] (Fₘ D))
  (hΦ : Continuous fun z : (I × I) × (Fₘ D) ↦ (⟨u z.1, Φ z.1 z.2⟩ : (Core D).TotalSpace))

include hΦ in
/-- **Square with the actual sections and the fixed chord paths.** -/
theorem exists_chordSquare (hu₀ : ∀ s, u (s, 0) ∈ L false) (hu₁ : ∀ s, u (s, 1) ∈ L true)
    (x₀ x₁ : Xₘ D) (hx₀ : ∀ t, u (0, t) = x₀) (hx₁ : ∀ t, u (1, t) = x₁) :
    ∃ f : Q ⟶ thomPair ℂ (DetCore D).Fiber,
      (∀ q, (TopPair.Hom.fst f q).proj = u q) ∧
      (∀ s, TopPair.Hom.fst f (s, 0) =
        (⟨u (s, 0), C.value false (u (s, 0))⟩ : (DetCore D).TotalSpace)) ∧
      (∀ s, TopPair.Hom.fst f (s, 1) =
        (⟨u (s, 1), C.value true (u (s, 1))⟩ : (DetCore D).TotalSpace)) ∧
      (∀ t, TopPair.Hom.fst f (0, t) = chordPath C x₀ t) ∧
      (∀ t, TopPair.Hom.fst f (1, t) = chordPath C x₁ t) := by
  let v := squaredDeterminantFrame (Core D) u Φ hΦ
  have hv (q : I × I) : (v q).2 ≠ 0 := squaredDeterminantFrameVector_ne_zero (Core D) u Φ q
  let side (j : Bool) (t : I) : C(I, (DetCore D).TotalSpace) :=
    ⟨fun s ↦ ⟨u (s, t), C.value j (u (s, t))⟩,
      (C.continuous_value j).comp (u.continuous.comp (continuous_id.prodMk continuous_const))⟩
  have hmem₀ : x₀ ∈ L false := (hx₀ 0) ▸ hu₀ 0
  have hmem₀' : x₀ ∈ L true := (hx₀ 1) ▸ hu₁ 0
  have hmem₁ : x₁ ∈ L false := (hx₁ 0) ▸ hu₀ 1
  have hmem₁' : x₁ ∈ L true := (hx₁ 1) ▸ hu₁ 1
  obtain ⟨he₀, he₀'⟩ := chordScalarPath_ends C (C.ne_zero false ⟨x₀, hmem₀⟩) (C.ne_zero true ⟨x₀, hmem₀'⟩)
  obtain ⟨he₁, he₁'⟩ := chordScalarPath_ends C (C.ne_zero false ⟨x₁, hmem₁⟩) (C.ne_zero true ⟨x₁, hmem₁'⟩)
  have hbl : side false 0 0 = chordPath C x₀ 0 := by
    rw [chordPath_apply, he₀]
    change (⟨u (0, 0), C.value false (u (0, 0))⟩ : (DetCore D).TotalSpace) = _
    rw [hx₀ 0]
  have htl : side true 1 0 = chordPath C x₀ 1 := by
    rw [chordPath_apply, he₀']
    change (⟨u (0, 1), C.value true (u (0, 1))⟩ : (DetCore D).TotalSpace) = _
    rw [hx₀ 1]
  have hbr : side false 0 1 = chordPath C x₁ 0 := by
    rw [chordPath_apply, he₁]
    change (⟨u (1, 0), C.value false (u (1, 0))⟩ : (DetCore D).TotalSpace) = _
    rw [hx₁ 0]
  have htr : side true 1 1 = chordPath C x₁ 1 := by
    rw [chordPath_apply, he₁']
    change (⟨u (1, 1), C.value true (u (1, 1))⟩ : (DetCore D).TotalSpace) = _
    rw [hx₁ 1]
  obtain ⟨g, hpg, hgb, hgt, hgl, hgr, hg⟩ :=
    exists_trinePrescribedFaceLineSection (DetCore D) v hv (side false 0) (side true 1)
      (chordPath C x₀) (chordPath C x₁)
      (fun s ↦ C.ne_zero false ⟨u (s, 0), hu₀ s⟩) (fun s ↦ C.ne_zero true ⟨u (s, 1), hu₁ s⟩)
      (fun t ↦ by rw [chordPath_apply]; exact chordScalarPath_ne_zero C x₀ t)
      (fun t ↦ by rw [chordPath_apply]; exact chordScalarPath_ne_zero C x₁ t)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun t ↦ by rw [chordPath_apply]; exact (hx₀ t).symm)
      (fun t ↦ by rw [chordPath_apply]; exact (hx₁ t).symm) hbl htl hbr htr
  have hPair (q : I × I) :
      TopPair.Hom.fst (lineSquarePairMap (X := TopCat.of (Xₘ D)) (DetCore D) g hg) q = g q :=
    lineSquarePairMap_fst_apply (X := TopCat.of (Xₘ D)) (DetCore D) g hg q
  exact ⟨lineSquarePairMap (X := TopCat.of (Xₘ D)) (DetCore D) g hg,
    fun q ↦ (congrArg (fun z : (DetCore D).TotalSpace ↦ z.proj) (hPair q)).trans (hpg q),
    fun s ↦ (hPair (s, 0)).trans (hgb s), fun s ↦ (hPair (s, 1)).trans (hgt s),
    fun t ↦ (hPair (0, t)).trans (hgl t), fun t ↦ (hPair (1, t)).trans (hgr t)⟩

variable (f : Q ⟶ thomPair ℂ (DetCore D).Fiber)
  (hpf : ∀ q, (TopPair.Hom.fst f q).proj = (squaredDeterminantFrame (Core D) u Φ hΦ q).proj)

/-- On a vertical face with constant frame the coefficient phase sweeps the fixed chord-path angle. -/
theorem chordSquare_endAngle (d : Bool) (x : Xₘ D)
    (hΦc : ∀ t, Φ (if d then 1 else 0, t) = Φ (if d then 1 else 0, 0))
    (hf : ∀ t, TopPair.Hom.fst f (if d then 1 else 0, t) = chordPath C x t) :
    circlePathAngle (framedSquareEndPhase (X := TopCat.of (Xₘ D)) (DetCore D) f (squaredDeterminantFrame (Core D) u Φ hΦ)
      (squaredDeterminantFrameVector_ne_zero (Core D) u Φ) hpf d) = chordAngle C x := by
  let s₀ : I := if d then 1 else 0
  let k : ℂ := LinearMap.det ((Φ (s₀, 0)).toLinearEquiv : (Fₘ D) →ₗ[ℂ] (Fₘ D)) ^ 2
  have hk : k ≠ 0 := squaredDeterminantFrameVector_ne_zero (Core D) u Φ (s₀, 0)
  apply circlePathAngle_mul_const _ (puncturedComplexDirection (⟨k, hk⟩ : ↥({(0 : ℂ)}ᶜ : Set ℂ)))⁻¹
  intro t
  apply puncturedComplexDirection_div
  change @Div.div ℂ inferInstance (TopPair.Hom.fst f (s₀, t)).2
    (squaredDeterminantFrame (Core D) u Φ hΦ (s₀, t)).2 = chordScalarPath C x t / k
  rw [hf t, chordPath_apply]
  change chordScalarPath C x t /
    LinearMap.det ((Φ (s₀, t)).toLinearEquiv : (Fₘ D) →ₗ[ℂ] (Fₘ D)) ^ 2 = _
  rw [hΦc t]

/-- **Winding of a chord square**: the horizontal angle plus the two fixed chord-path angles. -/
theorem chordSquare_winding (x₀ x₁ : Xₘ D)
    (hΦ₀ : ∀ t, Φ (0, t) = Φ (0, 0)) (hΦ₁ : ∀ t, Φ (1, t) = Φ (1, 0))
    (hf₀ : ∀ t, TopPair.Hom.fst f (0, t) = chordPath C x₀ t)
    (hf₁ : ∀ t, TopPair.Hom.fst f (1, t) = chordPath C x₁ t) :
    (complexLineSectionWinding f orientedSquareRelativeClass : ℝ) * (2 * Real.pi) =
      framedSquareHorizontalAngle (X := TopCat.of (Xₘ D)) (DetCore D) f (squaredDeterminantFrame (Core D) u Φ hΦ)
        (squaredDeterminantFrameVector_ne_zero (Core D) u Φ) hpf +
        (chordAngle C x₁ - chordAngle C x₀) := by
  rw [complexLineSectionWinding_framedSquare_angles (X := TopCat.of (Xₘ D)) (DetCore D) f
    (squaredDeterminantFrame (Core D) u Φ hΦ) (squaredDeterminantFrameVector_ne_zero (Core D) u Φ) hpf,
    chordSquare_endAngle C u Φ hΦ f hpf true x₁ hΦ₁ hf₁,
    chordSquare_endAngle C u Φ hΦ f hpf false x₀ hΦ₀ hf₀]

/-- On one horizontal side the coefficient phase is the squared phase of any Euclidean boundary frame
carried by `Φ` onto the actual tangent planes, up to one constant. -/
theorem chordSquare_horizontalPhase {n : ℕ} (a : H (n + 1) ≃L[ℂ] (Fₘ D))
    (E : I → H (n + 1) ≃L[ℂ] H (n + 1)) (hE : Continuous fun t ↦ (E t : H (n + 1) →L[ℂ] H (n + 1)))
    (Pm : ℝ → Submodule ℝ (H (n + 1))) (b : Bool) (t₀ : I) (ht₀ : t₀ = 0 ∨ t₀ = 1)
    (hside : ∀ s, u (s, t₀) ∈ L b)
    (hsection : ∀ s, TopPair.Hom.fst f (s, t₀) =
      (⟨u (s, t₀), C.value b (u (s, t₀))⟩ : (DetCore D).TotalSpace))
    (hEP : ∀ s, (realSubspace (Fin (n + 1))).map
      ((E (stripParameter s)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = Pm s)
    (hPlane : ∀ s, ((Pm s).map (a.toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((Φ (stripParameter s, t₀)).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        C.plane b ⟨u (stripParameter s, t₀), hside _⟩) :
    ∃ c : Circle, (scalarSquareBoundaryPhase
      (lineFrameCoefficientPairMap (X := TopCat.of (Xₘ D)) (DetCore D) f (squaredDeterminantFrame (Core D) u Φ hΦ)
        (squaredDeterminantFrameVector_ne_zero (Core D) u Φ) hpf)).comp (squareBoundaryHorizontal t₀ ht₀) =
      (⟨fun t ↦ complexFrameSquaredPhase (E t), hE.normalizedDet.pow 2⟩ : C(I, Circle)) *
        ContinuousMap.const I c := by
  have hRef := mixedStageCobordismRelativeReference_isRealForm D
  obtain ⟨R₀, hR₀⟩ := hRef.exists_linearEquiv_map_eq
    (isComplexRealForm_map_modelEquiv a isMaximalTotallyReal_realSubspace)
  let ca := R₀.toContinuousLinearEquiv
  have hca : (Ref D).map (ca.toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      (realSubspace (Fin (n + 1))).map (a.toLinearEquiv.toLinearMap.restrictScalars ℝ) := hR₀
  refine ⟨complexFrameSquaredPhase ca, ?_⟩
  have hDense : ∀ s : ℝ, scalarSquareBoundaryPhase
      (lineFrameCoefficientPairMap (X := TopCat.of (Xₘ D)) (DetCore D) f (squaredDeterminantFrame (Core D) u Φ hΦ)
        (squaredDeterminantFrameVector_ne_zero (Core D) u Φ) hpf)
        (squareBoundaryHorizontal t₀ ht₀ (stripParameter s)) =
      complexFrameSquaredPhase (E (stripParameter s)) * complexFrameSquaredPhase ca := by
    intro s
    let A := ca.trans (complexFrameConjugate a (E (stripParameter s)))
    have hA : ((Ref D).map (A.toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
        ((Φ (stripParameter s, t₀)).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
          C.plane b ⟨u (stripParameter s, t₀), hside _⟩ := by
      rw [complexFramePlane_trans, hca, complexFrameConjugate_plane, hEP]
      exact hPlane s
    have h := horizontalDeterminantCoefficientPhaseAt (X := TopCat.of (Xₘ D)) (Core D) L C.value
      C.plane C.realForm hRef C.ray u Φ hΦ f hpf b t₀ ht₀ hside hsection A (stripParameter s) hA
    rw [h, complexFrameSquaredPhase_trans, complexFrameSquaredPhase_conjugate, mul_comm]
  have hEq := (JainFirst.Native.Slice.Block.denseRange_stripParameter).equalizer
    ((scalarSquareBoundaryPhase
      (lineFrameCoefficientPairMap (X := TopCat.of (Xₘ D)) (DetCore D) f (squaredDeterminantFrame (Core D) u Φ hΦ)
        (squaredDeterminantFrameVector_ne_zero (Core D) u Φ) hpf)).comp
          (squareBoundaryHorizontal t₀ ht₀)).continuous
    (((hE.normalizedDet.pow 2)).mul continuous_const) (funext hDense)
  exact ContinuousMap.ext fun t ↦ congrFun hEq t

/-- **The horizontal angle of a chord square is the boundary angle of the carried Euclidean frames.** -/
theorem chordSquare_horizontalAngle {n : ℕ} (a : H (n + 1) ≃L[ℂ] (Fₘ D))
    (E : Bool → I → H (n + 1) ≃L[ℂ] H (n + 1))
    (hE : ∀ b, Continuous fun t ↦ (E b t : H (n + 1) →L[ℂ] H (n + 1)))
    (Pm : Bool → ℝ → Submodule ℝ (H (n + 1)))
    (hu₀ : ∀ s, u (s, 0) ∈ L false) (hu₁ : ∀ s, u (s, 1) ∈ L true)
    (hs₀ : ∀ s, TopPair.Hom.fst f (s, 0) =
      (⟨u (s, 0), C.value false (u (s, 0))⟩ : (DetCore D).TotalSpace))
    (hs₁ : ∀ s, TopPair.Hom.fst f (s, 1) =
      (⟨u (s, 1), C.value true (u (s, 1))⟩ : (DetCore D).TotalSpace))
    (hEP : ∀ b s, (realSubspace (Fin (n + 1))).map
      ((E b (stripParameter s)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = Pm b s)
    (hPlane₀ : ∀ s, ((Pm false s).map (a.toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((Φ (stripParameter s, 0)).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        C.plane false ⟨u (stripParameter s, 0), hu₀ _⟩)
    (hPlane₁ : ∀ s, ((Pm true s).map (a.toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((Φ (stripParameter s, 1)).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        C.plane true ⟨u (stripParameter s, 1), hu₁ _⟩) :
    framedSquareHorizontalAngle (X := TopCat.of (Xₘ D)) (DetCore D) f (squaredDeterminantFrame (Core D) u Φ hΦ)
      (squaredDeterminantFrameVector_ne_zero (Core D) u Φ) hpf = complexBoundaryAngle E hE := by
  obtain ⟨c₀, hc₀⟩ := chordSquare_horizontalPhase C u Φ hΦ f hpf a (E false) (hE false) (Pm false)
    false 0 (Or.inl rfl) hu₀ hs₀ (hEP false) hPlane₀
  obtain ⟨c₁, hc₁⟩ := chordSquare_horizontalPhase C u Φ hΦ f hpf a (E true) (hE true) (Pm true)
    true 1 (Or.inr rfl) hu₁ hs₁ (hEP true) hPlane₁
  rw [complexBoundaryAngle_eq_circlePathAngle]
  unfold framedSquareHorizontalAngle
  rw [hc₀, hc₁, circlePathAngle_mul, circlePathAngle_mul, circlePathAngle_const, circlePathAngle_const,
    add_zero, add_zero]

end JainFirst.Unconditional.CrossBlock
