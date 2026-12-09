module

public import JainFirst.Pairwise.NativeTraceCollaredMap

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped unitInterval ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

open NativeSurgeryHandle DoubleMappingCylinder

set_option backward.isDefEq.respectTransparency false

/-- The complete native handle remains on the inner side of its two
attaching planar sections. -/
theorem canonicalNativeTraceHandle_base_le {R : ℝ} (hR : 0 < R) (p : I × Annulus) :
    (horizontalTraceRotation⁻¹ * (canonicalNativeTraceHandleMap hR p).1).re ≤ 6 * R + 1 := by
  rcases p with ⟨u,a⟩
  by_cases h0 : u = 0
  · subst u
    rw [canonicalNativeTraceHandleMap_zero]
    change (horizontalTraceRotation⁻¹ * incomingFacePlanar R (-1) horizontalTraceRotation
      (traceCollarCoordinate R 1)).re ≤ _
    rw [traceCollarCoordinate_one,
      incomingFacePlanar_base hR (-1) (by norm_num) horizontalTraceRotation_re
        horizontalTraceRotation_ne_zero _ (by linarith)]
  by_cases h1 : u = 1
  · subst u
    rw [canonicalNativeTraceHandleMap_one]
    change (horizontalTraceRotation⁻¹ * incomingFacePlanar R 1 horizontalTraceRotation
      (traceCollarCoordinate R 1)).re ≤ _
    rw [traceCollarCoordinate_one,
      incomingFacePlanar_base hR 1 (by norm_num) horizontalTraceRotation_re
        horizontalTraceRotation_ne_zero _ (by linarith)]
  change (horizontalTraceRotation⁻¹ *
    (nativeTraceHandle hR horizontalTraceRotation_re horizontalTraceRotation_normSq
      (6 * R + 1) (by linarith) (by linarith) (u,a)).1).re ≤ _
  rw [nativeTraceHandle_retained_base]
  exact (traceHandleRectangle_base_lt hR horizontalTraceRotation_re horizontalTraceRotation_normSq
    (6 * R + 1) (by linarith) (by linarith) (u,a.2)
    (unitInterval.pos_iff_ne_zero.mpr h0) (unitInterval.lt_one_iff_ne_one.mpr h1)).le

/-- The actual handle meets the full torus collar precisely at its attaching face. -/
theorem canonicalNativeTraceHandle_eq_torusCollar_iff {R : ℝ} (hR : 0 < R)
    (p : I × Annulus) (x : Torus × I) :
    canonicalNativeTraceHandleMap hR p = nativeTraceTorusCollar R x ↔
      p.1 = 0 ∧ collarAttach torusAttach p.2 = x := by
  constructor
  · intro he
    have hb := canonicalNativeTraceHandle_base_le hR p
    rw [he] at hb
    change (horizontalTraceRotation⁻¹ * incomingFacePlanar R (-1) horizontalTraceRotation
      (traceCollarCoordinate R x.2)).re ≤ _ at hb
    rw [incomingFacePlanar_base hR (-1) (by norm_num) horizontalTraceRotation_re
      horizontalTraceRotation_ne_zero _ (traceCollarCoordinate_gt hR _)] at hb
    have hs : x.2 = 1 := (traceCollarCoordinate_eq_iff R x.2).mp
      (le_antisymm hb (traceCollarCoordinate_ge R x.2))
    have he' : nativeTraceHandle hR horizontalTraceRotation_re horizontalTraceRotation_normSq
        (6 * R + 1) (by linarith) (by linarith) p =
        nativeTraceTorusEnd R horizontalTraceRotation (6 * R + 1) x.1 := by
      change canonicalNativeTraceHandleMap hR p = _
      rw [he]
      simp [nativeTraceTorusCollar, nativeTraceTorusEnd, hs]
    obtain ⟨hu,hx⟩ := (nativeTraceHandle_eq_torusEnd_iff hR horizontalTraceRotation_re
      horizontalTraceRotation_normSq (6 * R + 1) (by linarith) (by linarith) p x.1).mp he'
    exact ⟨hu, Prod.ext hx hs.symm⟩
  · rintro ⟨hu,hx⟩
    rcases p with ⟨u,a⟩
    dsimp only at hu
    subst u
    rw [canonicalNativeTraceHandleMap_zero, ← hx]
    rfl

/-- The sphere collar includes the poles; its only intersection with the
handle is nevertheless the computed annular face. -/
theorem canonicalNativeTraceHandle_eq_sphereCollar_iff {R : ℝ} (hR : 0 < R)
    (p : I × Annulus) (x : UnitSphere × I) :
    canonicalNativeTraceHandleMap hR p = nativeTraceSphereCollar R x ↔
      p.1 = 1 ∧ collarAttach sphereAttach p.2 = x := by
  constructor
  · intro he
    have hb := canonicalNativeTraceHandle_base_le hR p
    rw [he] at hb
    change (horizontalTraceRotation⁻¹ * incomingFacePlanar R 1 horizontalTraceRotation
      (traceCollarCoordinate R x.2)).re ≤ _ at hb
    rw [incomingFacePlanar_base hR 1 (by norm_num) horizontalTraceRotation_re
      horizontalTraceRotation_ne_zero _ (traceCollarCoordinate_gt hR _)] at hb
    have hs : x.2 = 1 := (traceCollarCoordinate_eq_iff R x.2).mp
      (le_antisymm hb (traceCollarCoordinate_ge R x.2))
    have he' : nativeTraceHandle hR horizontalTraceRotation_re horizontalTraceRotation_normSq
        (6 * R + 1) (by linarith) (by linarith) p =
        nativeTraceSphereEnd R horizontalTraceRotation (6 * R + 1) x.1 := by
      change canonicalNativeTraceHandleMap hR p = _
      rw [he]
      simp [nativeTraceSphereCollar, nativeTraceSphereEnd, hs]
    obtain ⟨hu,hx⟩ := (nativeTraceHandle_eq_sphereEnd_iff hR horizontalTraceRotation_re
      horizontalTraceRotation_normSq (6 * R + 1) (by linarith) (by linarith) p x.1).mp he'
    exact ⟨hu, Prod.ext hx hs.symm⟩
  · rintro ⟨hu,hx⟩
    rcases p with ⟨u,a⟩
    dsimp only at hu
    subst u
    rw [canonicalNativeTraceHandleMap_one, ← hx]
    rfl

/-- The explicitly constructed collared map has no additional identifications. -/
theorem nativeTraceCollaredMap_injective {R : ℝ} (hR : 0 < R) :
    Function.Injective (nativeTraceCollaredMap hR) := by
  intro x y he
  induction x using DoubleMappingCylinder.ind with
  | hl x =>
    induction y using DoubleMappingCylinder.ind with
    | hl y =>
      exact congrArg (left (collarAttach torusAttach) (collarAttach sphereAttach))
        (nativeTraceTorusCollar_injective hR he)
    | hh p =>
      rcases p with ⟨u,a⟩
      obtain ⟨hu,ha⟩ := (canonicalNativeTraceHandle_eq_torusCollar_iff hR (u,a) x).mp he.symm
      dsimp only at hu
      subst u
      rw [handle_zero, ha]
    | hr y => exact False.elim (nativeTraceCollars_ne hR x y he)
  | hh p =>
    induction y using DoubleMappingCylinder.ind with
    | hl y =>
      rcases p with ⟨u,a⟩
      obtain ⟨hu,ha⟩ := (canonicalNativeTraceHandle_eq_torusCollar_iff hR (u,a) y).mp he
      dsimp only at hu
      subst u
      rw [handle_zero, ha]
    | hh p' =>
      exact congrArg (handle (collarAttach torusAttach) (collarAttach sphereAttach))
        (nativeTraceHandle_injective hR horizontalTraceRotation_re horizontalTraceRotation_normSq
          (6 * R + 1) (by linarith) (by linarith) he)
    | hr y =>
      rcases p with ⟨u,a⟩
      obtain ⟨hu,ha⟩ := (canonicalNativeTraceHandle_eq_sphereCollar_iff hR (u,a) y).mp he
      dsimp only at hu
      subst u
      rw [handle_one, ha]
  | hr x =>
    induction y using DoubleMappingCylinder.ind with
    | hl y => exact False.elim (nativeTraceCollars_ne hR y x he.symm)
    | hh p =>
      rcases p with ⟨u,a⟩
      obtain ⟨hu,ha⟩ := (canonicalNativeTraceHandle_eq_sphereCollar_iff hR (u,a) x).mp he.symm
      dsimp only at hu
      subst u
      rw [handle_one, ha]
    | hr y =>
      exact congrArg (right (collarAttach torusAttach) (collarAttach sphereAttach))
        (nativeTraceSphereCollar_injective hR he)

theorem nativeTraceCollaredMap_isClosedEmbedding {R : ℝ} (hR : 0 < R) :
    IsClosedEmbedding (nativeTraceCollaredMap hR) := by
  let : CompactSpace NativeTraceCollaredDomain := by
    unfold NativeTraceCollaredDomain Collared DoubleMappingCylinder
    infer_instance
  exact (nativeTraceCollaredMap hR).continuous.isClosedEmbedding
    (nativeTraceCollaredMap_injective hR)

/-- The complete finite collared domain is realized in the native ambient manifold. -/
def nativeTraceCollaredHomeomorph {R : ℝ} (hR : 0 < R) :
    NativeTraceCollaredDomain ≃ₜ range (nativeTraceCollaredMap hR) :=
  (nativeTraceCollaredMap_isClosedEmbedding hR).isEmbedding.toHomeomorph

theorem nativeTraceCore_range_subset_collared {R : ℝ} (hR : 0 < R) :
    range (canonicalNativeTraceCoreMap hR) ⊆ range (nativeTraceCollaredMap hR) := by
  rintro _ ⟨p,rfl⟩
  exact ⟨collarSection torusAttach sphereAttach p, nativeTraceCollaredMap_section hR p⟩

theorem nativeTraceCollaredMap_range {R : ℝ} (hR : 0 < R) :
    range (nativeTraceCollaredMap hR) = range (nativeTraceTorusCollar R) ∪
      (range (canonicalNativeTraceHandleMap hR) ∪ range (nativeTraceSphereCollar R)) := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    induction p using DoubleMappingCylinder.ind with
    | hl x => exact Or.inl ⟨x,rfl⟩
    | hh p => exact Or.inr (Or.inl ⟨p,rfl⟩)
    | hr x => exact Or.inr (Or.inr ⟨x,rfl⟩)
  · rintro (⟨x,rfl⟩ | (⟨p,rfl⟩ | ⟨x,rfl⟩))
    · exact ⟨left (collarAttach torusAttach) (collarAttach sphereAttach) x,rfl⟩
    · exact ⟨handle (collarAttach torusAttach) (collarAttach sphereAttach) p,rfl⟩
    · exact ⟨right (collarAttach torusAttach) (collarAttach sphereAttach) x,rfl⟩

end JainFirst.Pairwise.GraphTrace
