module
public import JainFirst.Unconditional.ContinuationActualIndex.ActualMovingFrozenVerticalReadback
public import JainFirst.Unconditional.ContinuationActualIndex.PhysicalFrozenVerticalFrameMatrix
import all JainFirst.Floer.StripDomain

/-! Apply the original compensating shear in the actual frozen feature; the physical frame then stays constant along the same chord. -/

@[expose] public noncomputable section

open Filter Function Set Manifold TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" d:max => ite (d = true) chordFinish chordStart

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "E" => ((ℂ × (R² × R²)) × (D → R²))
local notation "X" => (Point × (ℝ × CobordismFixedBoundaryFeatures E A))
local notation "i" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "mid" => stripTransportMidpoint

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

/-- In the literal frozen feature the exact time-dependent raw
vertical frame composed with the actual compensating shear is the
same physical frame for the whole transverse chord. -/
theorem retainedMovingFrozenVerticalFrame_comp_nativeShear
    {R : ℝ} (hR : 0 < R) (W : NativeCylindricalTestWindow hR) (forward d : Bool)
    (u : C(Square,Target)) (x : Target) (hFace : ∀ t, u (face d,t) = x)
    {j₀ : SmoothEmbedding I₀ I ∞ N₀ Target} {j₁ : SmoothEmbedding I₁ I ∞ N₁ Target}
    (F : CobordismFixedBoundaryAmbientFrame i (planarGaugePullbackCenter W forward u))
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ (planarGaugePullbackCenter W forward u) F.matrix)
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength 1 s)
    (hM : ∀ t, F.matrix (face d,t) = F.matrix (face d,mid)) :
    let v := planarGaugePullbackCenter W forward u
    let vₚ : C(Square,ℂ) := ⟨fun q ↦ (v q).1.1,v.continuous.fst.fst⟩
    let v₀ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.1,v.continuous.fst.snd.fst⟩
    let v₁ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.2,v.continuous.fst.snd.snd⟩
    let vD : C(Square,D → UnitSphere) := ⟨fun q ↦ (v q).2,v.continuous.snd⟩
    ∀ (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (Td : StripProductTransport vD),
    (∀ j, SphereStripCertifiedTails (stripSphereCoordinate vD j) (Td.coords j).matrix) →
    (∀ a, F.matrix a = (mixedStageCobordismRelativeProductRotationFrame D vₚ v₀ v₁ vD T₀ T₁ Td).matrix a) →
    let q := continuationPhysicalReadout W T.smoothReadout
    let κ := movingBoundaryClock forward (face d)
    let gain := κ * selectedPlanarProfileDerivative W (planarGaugeMotion W (-κ) x).1.1
    let b (t : ℝ) : X := ((if d then 2 else -2,t),
      ((1-t)*κ,(t,(i (v (face d,chordParameter t)),F.matrix (face d,mid)))))
    let e₀ := retainedMovingPhysicalVerticalFrame W forward u F (face d,chordStart)
    ∀ t ∈ Width, ∀ w : E,
      vertical q (b t,0) (continuationIndexFibreShear (D := D) (t*gain) w) =
        mfderiv I 𝓘(ℝ,A) i x (e₀ w) := by
  dsimp only
  intro T₀ T₁ Td hCert hMat t ht w
  let v := planarGaugePullbackCenter W forward u
  let q := continuationPhysicalReadout W T.smoothReadout
  let κ := movingBoundaryClock forward (face d)
  let gain := κ * selectedPlanarProfileDerivative W (planarGaugeMotion W (-κ) x).1.1
  let b (t : ℝ) : X := ((if d then 2 else -2,t),
    ((1-t)*κ,(t,(i (v (face d,chordParameter t)),F.matrix (face d,mid)))))
  let e₀ := retainedMovingPhysicalVerticalFrame W forward u F (face d,chordStart)
  let Em (m : ChordInterval) := retainedMovingPhysicalVerticalFrame W forward u F (face d,m)
  let p := chordParameter t
  have ht' : (p : ℝ) = t := congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  obtain ⟨_,_,hV⟩ := retainedMovingFrozenVerticalFrame_readback hR W forward d u x hFace F T c hc hM t ht
  have he : Em p (continuationIndexFibreShear (D := D) ((p : ℝ)*gain) w) = e₀ w :=
    retainedMovingPhysicalVerticalFrame_comp_shear_of_exactMatrix W forward d u F x hFace p w
      T₀ T₁ Td hCert hMat
  rw [ht'] at he
  exact (hV (continuationIndexFibreShear (D := D) (t*gain) w)).trans
    (congrArg (mfderiv I 𝓘(ℝ,A) i x) he)

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingFrozenVerticalFrame_comp_nativeShear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedMovingFrozenVerticalFrame_comp_nativeShear

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
