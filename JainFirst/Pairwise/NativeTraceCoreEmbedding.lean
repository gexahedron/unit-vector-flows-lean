module

public import JainFirst.Pairwise.NativeTraceCore
public import JainFirst.Pairwise.HorizontalPlanarCaps

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped unitInterval ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

open NativeSurgeryHandle DoubleMappingCylinder

set_option backward.isDefEq.respectTransparency false

/-- A handle point can lie at an incoming planar level only on one of its
two actual boundary faces. -/
theorem nativeTraceHandle_at_end_level {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) (p : I × Annulus)
    (κ : ℝ) (hκ : κ ^ 2 = 1)
    (he : (nativeTraceHandle hR hν hunit q hq hq1 p).1 = incomingFacePlanar R κ ν q) :
    p.1 = 0 ∨ p.1 = 1 := by
  by_contra hb
  obtain ⟨h0,h1⟩ := not_or.mp hb
  have hp0 : 0 < (p.1 : ℝ) := unitInterval.pos_iff_ne_zero.mpr h0
  have hp1 : (p.1 : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.mpr h1
  have hlt := traceHandleRectangle_base_lt hR hν hunit q hq hq1 (p.1,p.2.2) hp0 hp1
  have hh := congrArg (fun z : ℂ => (ν⁻¹ * z).re) he
  have hn : ν ≠ 0 := by intro h; simp [h] at hunit
  rw [nativeTraceHandle_retained_base, incomingFacePlanar_base hR κ hκ hν hn q hq] at hh
  linarith

/-- Exact intersection of the actual handle with the complete torus end. -/
theorem nativeTraceHandle_eq_torusEnd_iff {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) (p : I × Annulus) (x : Torus) :
    nativeTraceHandle hR hν hunit q hq hq1 p = nativeTraceTorusEnd R ν q x ↔
      p.1 = 0 ∧ torusAttach p.2 = x := by
  rcases p with ⟨u,a⟩
  constructor
  · intro he
    have hb := nativeTraceHandle_at_end_level hR hν hunit q hq hq1 (u,a)
      (-1) (by norm_num) (congrArg Prod.fst he)
    rcases hb with hu | hu
    · dsimp only at hu
      subst u
      rw [nativeTraceHandle_zero] at he
      exact ⟨rfl, torusAmbient_injective (congrArg Prod.snd he)⟩
    · dsimp only at hu
      subst u
      rw [nativeTraceHandle_one] at he
      exact False.elim (incomingFacePlanar_ne hR (unitDiagonal_im_ne_zero hν hunit) q
        (congrArg Prod.fst he).symm)
  · rintro ⟨rfl,rfl⟩
    exact nativeTraceHandle_zero hR hν hunit q hq hq1 a

/-- Exact intersection of the actual handle with the complete sphere end. -/
theorem nativeTraceHandle_eq_sphereEnd_iff {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) (p : I × Annulus) (x : UnitSphere) :
    nativeTraceHandle hR hν hunit q hq hq1 p = nativeTraceSphereEnd R ν q x ↔
      p.1 = 1 ∧ sphereAttach p.2 = x := by
  rcases p with ⟨u,a⟩
  constructor
  · intro he
    have hb := nativeTraceHandle_at_end_level hR hν hunit q hq hq1 (u,a)
      1 (by norm_num) (congrArg Prod.fst he)
    rcases hb with hu | hu
    · dsimp only at hu
      subst u
      rw [nativeTraceHandle_zero] at he
      exact False.elim (incomingFacePlanar_ne hR (unitDiagonal_im_ne_zero hν hunit) q
        (congrArg Prod.fst he))
    · dsimp only at hu
      subst u
      rw [nativeTraceHandle_one] at he
      exact ⟨rfl, sphereAmbient_injective (congrArg Prod.snd he)⟩
  · rintro ⟨rfl,rfl⟩
    exact nativeTraceHandle_one hR hν hunit q hq hq1 a

/-- The native quotient map has exactly the prescribed identifications.
All three piece maps and all their intersections have been computed. -/
theorem nativeTraceCoreMap_injective {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) :
    Function.Injective (nativeTraceCoreMap hR hν hunit q hq hq1) := by
  intro x y he
  have hne := incomingFacePlanar_ne hR (unitDiagonal_im_ne_zero hν hunit) q
  induction x using DoubleMappingCylinder.ind with
  | hl x =>
    induction y using DoubleMappingCylinder.ind with
    | hl y =>
      exact congrArg (left torusAttach sphereAttach) (nativeTraceTorusEnd_injective R ν q he)
    | hh p =>
      rcases p with ⟨u,a⟩
      obtain ⟨hu,ha⟩ := (nativeTraceHandle_eq_torusEnd_iff hR hν hunit q hq hq1 (u,a) x).mp he.symm
      dsimp only at hu
      subst u
      rw [handle_zero, ha]
    | hr y => exact False.elim (hne (congrArg Prod.fst he))
  | hh p =>
    induction y using DoubleMappingCylinder.ind with
    | hl y =>
      rcases p with ⟨u,a⟩
      obtain ⟨hu,ha⟩ := (nativeTraceHandle_eq_torusEnd_iff hR hν hunit q hq hq1 (u,a) y).mp he
      dsimp only at hu
      subst u
      rw [handle_zero, ha]
    | hh p' =>
      exact congrArg (handle torusAttach sphereAttach)
        (nativeTraceHandle_injective hR hν hunit q hq hq1 he)
    | hr y =>
      rcases p with ⟨u,a⟩
      obtain ⟨hu,ha⟩ := (nativeTraceHandle_eq_sphereEnd_iff hR hν hunit q hq hq1 (u,a) y).mp he
      dsimp only at hu
      subst u
      rw [handle_one, ha]
  | hr x =>
    induction y using DoubleMappingCylinder.ind with
    | hl y => exact False.elim (hne (congrArg Prod.fst he).symm)
    | hh p =>
      rcases p with ⟨u,a⟩
      obtain ⟨hu,ha⟩ := (nativeTraceHandle_eq_sphereEnd_iff hR hν hunit q hq hq1 (u,a) x).mp he.symm
      dsimp only at hu
      subst u
      rw [handle_one, ha]
    | hr y =>
      exact congrArg (right torusAttach sphereAttach) (nativeTraceSphereEnd_injective R ν q he)

/-- The native geometric shortened core is a closed embedded copy of the
previously constructed topological core. -/
theorem nativeTraceCoreMap_isClosedEmbedding {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) :
    IsClosedEmbedding (nativeTraceCoreMap hR hν hunit q hq hq1) := by
  let : CompactSpace Core := by
    unfold Core DoubleMappingCylinder
    infer_instance
  exact (nativeTraceCoreMap hR hν hunit q hq hq1).continuous.isClosedEmbedding
    (nativeTraceCoreMap_injective hR hν hunit q hq hq1)

/-- A concrete homeomorphism identifies the actual native core image with
the topological core used in the homology calculation. -/
def nativeTraceCoreHomeomorph {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) :
    Core ≃ₜ Set.range (nativeTraceCoreMap hR hν hunit q hq hq1) :=
  (nativeTraceCoreMap_isClosedEmbedding hR hν hunit q hq hq1).isEmbedding.toHomeomorph

@[simp] theorem nativeTraceCoreMap_left {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) (x : Torus) :
    nativeTraceCoreMap hR hν hunit q hq hq1 (left torusAttach sphereAttach x) =
      nativeTraceTorusEnd R ν q x := rfl

@[simp] theorem nativeTraceCoreMap_handle {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) (p : I × Annulus) :
    nativeTraceCoreMap hR hν hunit q hq hq1 (handle torusAttach sphereAttach p) =
      nativeTraceHandle hR hν hunit q hq hq1 p := rfl

@[simp] theorem nativeTraceCoreMap_right {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) (x : UnitSphere) :
    nativeTraceCoreMap hR hν hunit q hq hq1 (right torusAttach sphereAttach x) =
      nativeTraceSphereEnd R ν q x := rfl

/-- The native core image consists exactly of the complete two end surfaces
and the constructed compact handle, with no additional component. -/
theorem nativeTraceCoreMap_range {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) :
    Set.range (nativeTraceCoreMap hR hν hunit q hq hq1) =
      Set.range (nativeTraceTorusEnd R ν q) ∪
        (Set.range (nativeTraceHandle hR hν hunit q hq hq1) ∪
          Set.range (nativeTraceSphereEnd R ν q)) := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    induction p using DoubleMappingCylinder.ind with
    | hl x => exact Or.inl ⟨x,rfl⟩
    | hh p => exact Or.inr (Or.inl ⟨p,rfl⟩)
    | hr x => exact Or.inr (Or.inr ⟨x,rfl⟩)
  · rintro (⟨x,rfl⟩ | (⟨p,rfl⟩ | ⟨x,rfl⟩))
    · exact ⟨left torusAttach sphereAttach x,rfl⟩
    · exact ⟨handle torusAttach sphereAttach p,rfl⟩
    · exact ⟨right torusAttach sphereAttach x,rfl⟩

/-- A fixed unit rotation and the explicit section q=6R+1 discharge every
auxiliary geometric choice in the native shortened-core map. -/
def canonicalNativeTraceCoreMap {R : ℝ} (hR : 0 < R) :
    C(Core, ℂ × (UnitSphere × UnitSphere)) :=
  nativeTraceCoreMap hR horizontalTraceRotation_re horizontalTraceRotation_normSq
    (6 * R + 1) (by linarith) (by linarith)

theorem canonicalNativeTraceCoreMap_isClosedEmbedding {R : ℝ} (hR : 0 < R) :
    IsClosedEmbedding (canonicalNativeTraceCoreMap hR) :=
  nativeTraceCoreMap_isClosedEmbedding hR horizontalTraceRotation_re
    horizontalTraceRotation_normSq (6 * R + 1) (by linarith) (by linarith)

def canonicalNativeTraceCoreHomeomorph {R : ℝ} (hR : 0 < R) :
    Core ≃ₜ Set.range (canonicalNativeTraceCoreMap hR) :=
  (canonicalNativeTraceCoreMap_isClosedEmbedding hR).isEmbedding.toHomeomorph

end JainFirst.Pairwise.GraphTrace
