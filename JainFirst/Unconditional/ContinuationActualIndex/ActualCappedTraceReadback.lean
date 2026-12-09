module

public import JainFirst.Unconditional.ContinuationActualIndex.PhysicalVerticalFrameFormMatrix
public import JainFirst.NativeInterface.V2.Data

/-! An actual given physical cap is pulled along the original chord-start
frame, with the output cap traversed backwards. The two reference caps
are not reselected, and these are the same full paths, not just their
endpoints. No assertion about the class of the filled strip is made here. -/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis GraphTrace NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2800000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D


local notation "face" d => ite (d = true) chordFinish chordStart
local notation "Y" n:max => EuclideanSpace ℂ (Fin n)
local notation "mid" => stripTransportMidpoint
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))

/-- The actual physical chord-start frame, measured in the existing
constant-principal coordinates. This is also the whole normalized
original stationary chord frame. -/
def retainedMovingMeasuredChordFrame
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
    (u : C(Square,Target))
    (F : CobordismFixedBoundaryAmbientFrame incl (planarGaugePullbackCenter W forward u))
    {n : ℕ} (e : Fibre ≃L[ℝ] Y n) (d : Bool) :
    Y n ≃L[ℝ] TangentSpace I (u (face d,chordStart)) :=
  e.symm.trans (retainedMovingPhysicalVerticalFrame W forward u F (face d,chordStart))

/-- Read the original given cap, in the existing measured model, point
for point. The positive/input cap is forward and the negative/output
cap is reversed, matching the original oriented boundary convention. -/
def retainedMovingMeasuredOrientedCap
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
    (u : C(Square,Target))
    (F : CobordismFixedBoundaryAmbientFrame incl (planarGaugePullbackCenter W forward u))
    {n : ℕ} (e : Fibre ≃L[ℝ] Y n)
    (Γ : ∀ d : Bool, ℝ → Submodule ℝ (TangentSpace I (u (face d,chordStart))))
    (d : Bool) (s : ℝ) : Submodule ℝ (Y n) :=
  (Γ d (if d then s else -s)).comap
    (retainedMovingMeasuredChordFrame W forward u F e d).toLinearMap

/-- Pure readback of the supplied actual chord cap. The normalized
end planes are matched in their two exact oriented orders, and the
entire path is symplectically transported by the chosen physical frame. -/
theorem retainedMovingMeasuredOrientedCap_isLagrangian_endpoints
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
    (u : C(Square,Target))
    (F : CobordismFixedBoundaryAmbientFrame incl (planarGaugePullbackCenter W forward u))
    (hω : (ωE).IsNondegenerate)
    {n : ℕ} (e : Fibre ≃L[ℝ] Y n) (Ω : SymplecticForm (Y n))
    (hΩ : ∀ a b, Ω (e a) (e b) =
      hω.symplecticFormAt (planarGaugePullbackCenter W forward u (mid,mid)) a b)
    (QE : Bool → Bool → Submodule ℝ (Y n))
    (B : Bool → Bool → BraneData I Target)
    (hRead : ∀ d b y, y ∈ QE d b ↔
      (B d b).TangentAt (u (face d,chordStart)) (retainedMovingMeasuredChordFrame W forward u F e d y))
    (Γ : ∀ d : Bool, ℝ → Submodule ℝ (TangentSpace I (u (face d,chordStart))))
    (hΓ : ∀ d s, (hω.symplecticFormAt (u (face d,chordStart))).IsLagrangian (Γ d s))
    (hΓlo : ∀ d s, s ≤ (-1 : ℝ) → ∀ w, w ∈ Γ d s ↔
      (B d false).TangentAt (u (face d,chordStart)) w)
    (hΓhi : ∀ d s, (1 : ℝ) ≤ s → ∀ w, w ∈ Γ d s ↔
      (B d true).TangentAt (u (face d,chordStart)) w) :
    let v := planarGaugePullbackCenter W forward u
    let c : C(Square,ℂ) := ⟨fun q ↦ (v q).1.1,v.continuous.fst.fst⟩
    let v₀ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.1,v.continuous.fst.snd.fst⟩
    let v₁ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.2,v.continuous.fst.snd.snd⟩
    let vD : C(Square,D → UnitSphere) := ⟨fun q ↦ (v q).2,v.continuous.snd⟩
    ∀ (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (Td : StripProductTransport vD),
    (∀ a, F.matrix a =
      (mixedStageCobordismRelativeProductRotationFrame D c v₀ v₁ vD T₀ T₁ Td).matrix a) →
    let ΓE := retainedMovingMeasuredOrientedCap W forward u F e Γ
    (∀ d, (hω.symplecticFormAt (u (face d,chordStart))).transport
      (retainedMovingMeasuredChordFrame W forward u F e d).symm.toLinearEquiv = Ω) ∧
    (∀ d s, Ω.IsLagrangian (ΓE d s)) ∧
    (∀ d s, s ≤ (-1 : ℝ) → ΓE d s = QE d (!d)) ∧
    (∀ d s, (1 : ℝ) ≤ s → ΓE d s = QE d d) ∧
    (∀ d s y, y ∈ ΓE d s ↔
      retainedMovingMeasuredChordFrame W forward u F e d y ∈ Γ d (if d then s else -s)) := by
  dsimp only
  intro T₀ T₁ Td hMat
  let ΓE := retainedMovingMeasuredOrientedCap W forward u F e Γ
  have hSymp (d : Bool) : (hω.symplecticFormAt (u (face d,chordStart))).transport
      (retainedMovingMeasuredChordFrame W forward u F e d).symm.toLinearEquiv = Ω := by
    let q : Square := (face d,chordStart)
    let Ψ := retainedMovingPhysicalVerticalFrame W forward u F q
    have hFrame :
        (hω.symplecticFormAt (u q)).transport Ψ.symm.toLinearEquiv =
        hω.symplecticFormAt (planarGaugePullbackCenter W forward u (mid,mid)) :=
      retainedMovingPhysicalVerticalFrame_form_of_exactMatrix W forward u F hω q T₀ T₁ Td hMat
    have hE : (hω.symplecticFormAt (planarGaugePullbackCenter W forward u (mid,mid))).transport
        e.toLinearEquiv = Ω :=
      (SymplecticForm.isSymplectomorphism_iff_transport_eq (e := e.toLinearEquiv)).mp
        (SymplecticForm.isSymplectomorphism_iff.mpr hΩ)
    change (hω.symplecticFormAt (u q)).transport
      (Ψ.symm.toLinearEquiv.trans e.toLinearEquiv) = Ω
    rw [← SymplecticForm.transport_trans,hFrame,hE]
  refine ⟨hSymp, ?_, ?_, ?_, fun _ _ _ ↦ Iff.rfl⟩
  · intro d s
    let E := retainedMovingMeasuredChordFrame W forward u F e d
    let L := Γ d (if d then s else -s)
    have hEq : ΓE d s = L.map E.symm.toLinearMap := by
      apply Submodule.ext
      intro y
      change E y ∈ L ↔ y ∈ L.map E.symm.toLinearMap
      constructor
      · intro hy
        exact ⟨E y,hy,E.symm_apply_apply y⟩
      · rintro ⟨x,hx,he⟩
        change E.symm x = y at he
        rw [← he,E.apply_symm_apply]
        exact hx
    have h := (hΓ d (if d then s else -s)).map_transport (e := E.symm.toLinearEquiv)
    rw [show (hω.symplecticFormAt (u (face d,chordStart))).transport
      E.symm.toLinearEquiv = Ω from hSymp d] at h
    change Ω.IsLagrangian (ΓE d s)
    rw [hEq]
    exact h
  · intro d s hs
    apply Submodule.ext
    intro y
    cases d
    · exact (hΓhi false (-s) (by linarith) _).trans (hRead false true y).symm
    · exact (hΓlo true s hs _).trans (hRead true false y).symm
  · intro d s hs
    apply Submodule.ext
    intro y
    cases d
    · exact (hΓlo false (-s) (by linarith) _).trans (hRead false false y).symm
    · exact (hΓhi true s hs _).trans (hRead true true y).symm

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingMeasuredChordFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingMeasuredChordFrame

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingMeasuredOrientedCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingMeasuredOrientedCap

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingMeasuredOrientedCap_isLagrangian_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingMeasuredOrientedCap_isLagrangian_endpoints
