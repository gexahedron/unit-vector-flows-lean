module

public import JainFirst.Native.BlockF2Branes
public import JainFirst.StripBubble4Blowup
import all JainFirst.TiltedTorusTransverse
import all JainFirst.Native.SliceBlockGeometry
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripClass
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic

/-!
# Actual bubble extraction from derivative blow-up in the block

The standard inclusion of the sphere product into its ambient Euclidean product
is a smooth embedding with injective differential. Together with SLF2's actual
Lagrangian presentations this discharges the geometric inputs of the integrated
boundary blow-up theorem. Its disc branch retains shrinking native footprints
whose areas converge to the entire actual disc area.

This is a local extraction theorem. A common maximal tree, uniform intervening
neck control, and the integral class sum of all components remain separate.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus JainFirst.StripCompactness
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The literal ambient Euclidean inclusion of the three round sphere factors. -/
def blockAmbient (p : Fin 3 → UnitSphere) : Fin 3 → Vec3 := fun i ↦ (p i : Vec3)

/-- The actual ambient inclusion is a topological embedding. -/
theorem blockAmbient_isEmbedding : IsEmbedding blockAmbient :=
  Topology.IsEmbedding.piMap (fun _ : Fin 3 ↦ Topology.IsEmbedding.subtypeVal)

/-- The actual ambient inclusion is smooth in the existing sphere-product atlas. -/
theorem blockAmbient_smooth :
    ContMDiff vertexModel 𝓘(ℝ, Fin 3 → Vec3) ∞ blockAmbient :=
  contMDiff_pi_module_iff.mpr fun _ ↦
    (contMDiff_coe_sphere (n := 2) (m := ∞)).comp contMDiff_apply

private theorem blockAmbient_derivative (p : Fin 3 → UnitSphere)
    (v : TangentSpace vertexModel p) (i : Fin 3) :
    mfderiv vertexModel 𝓘(ℝ, Fin 3 → Vec3) blockAmbient p v i =
      ambientTangent p v i := by
  let e : (Fin 3 → Vec3) →L[ℝ] Vec3 := ContinuousLinearMap.proj i
  have h := e.mvfderiv_comp_apply (blockAmbient_smooth.mdifferentiable (by simp) p) v
  exact h.symm.trans (sphereRead_derivative p v i)

/-- The ambient inclusion has the actual injective manifold derivative, hence is an immersion. -/
theorem blockAmbient_isImmersion : IsImmersion vertexModel 𝓘(ℝ, Fin 3 → Vec3) ∞ blockAmbient := by
  apply blockAmbient_smooth.isImmersion_of_injective_mfderiv (by simp)
  intro p v w he
  apply ambientTangent_injective p
  funext i
  exact (blockAmbient_derivative p v i).symm.trans
    ((congrFun he i).trans (blockAmbient_derivative p w i))

/-- Every frozen structure in the block is literally the fixed product structure. -/
theorem block_freezeSmooth (s : ℝ) :
    stripData.complexStructure.freezeSmooth s = potentialProductStructure (Fin 3) := by
  ext p v
  rfl

/-- Boundary derivative blow-up in actual native block strips produces a genuine sphere or
disc, with the full shrinking-footprint conclusion in the disc branch. -/
theorem exists_block_bubble_of_boundary_blowup {t : ℝ} {input output : Chord t}
    (upper : Bool) (u : ℕ → NativeInterface.Strip input output)
    {z : ℕ → ℂ} {z₀ : ℂ} (hz : ∀ n, z n ∈ complexStrip)
    (hz₀ : z₀.im = if upper then 1 else 0) (hlim : Tendsto z atTop (𝓝 z₀))
    (hblow : Tendsto (fun n ↦
      ‖fderivWithin ℝ (blockAmbient ∘ (u n).complexMap) complexStrip (z n)‖) atTop atTop)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) :
    (∃ s : HolomorphicSphere (potentialProductStructure (Fin 3)),
      (∃ x y, s.val x ≠ s.val y) ∧ s.area (sphereProductForm (Fin 3)) ≤ A) ∨
    (∃ d : HolomorphicDisc (sphereProductModel (Fin 3))
      (stripLabels (vertexTorus t) trine upper) (potentialProductStructure (Fin 3)),
      d.val.Nonconstant ∧ d.val.area (sphereProductForm (Fin 3)) ≤ A ∧
      ∃ (c : ℕ → ℂ) (ε : ℕ → ℝ) (σ : ℕ → ℕ),
        StrictMono σ ∧ (∀ n, 0 < ε n) ∧ Tendsto c atTop (𝓝 z₀) ∧
        Tendsto ε atTop (𝓝 0) ∧
        Tendsto (fun m ↦ |ε (σ m)| * ((m : ℝ) + 1)) atTop (𝓝 0) ∧
        Tendsto (fun m ↦ ∫ q in boundaryAffine upper (c (σ m)).re (ε (σ m)) ''
          (boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 1)), (u (σ m)).complexDensity q)
          atTop (𝓝 (d.val.area (sphereProductForm (Fin 3)))) ∧
        ∀ m, IsCompact (boundaryAffine upper (c (σ m)).re (ε (σ m)) ''
          (boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 1)))) := by
  cases upper
  · have h := exists_bubble_of_native_boundary_derivative_blowup
        (sphereProductForm_isSymplectic (Fin 3)) blockAmbient_isEmbedding
        blockAmbient_isImmersion (lowerParam_lagrangian t) false
        (by simpa using (range_lowerParam t).symm)
        (block_freezeSmooth 0) u stripData_hamiltonian hz hz₀ hlim hblow hA
    rw [range_lowerParam] at h
    simpa only [stripLabels] using h
  · have h := exists_bubble_of_native_boundary_derivative_blowup
        (sphereProductForm_isSymplectic (Fin 3)) blockAmbient_isEmbedding
        blockAmbient_isImmersion upperParam_lagrangian true
        (by simpa using range_upperParam.symm)
        (block_freezeSmooth 1) u stripData_hamiltonian hz hz₀ hlim hblow hA
    rw [range_upperParam] at h
    simpa only [stripLabels] using h

/-- Interior derivative blow-up produces an actual nonconstant product-complex sphere. -/
theorem exists_block_sphere_of_interior_blowup {t : ℝ} {input output : Chord t}
    (u : ℕ → NativeInterface.Strip input output)
    {z : ℕ → ℂ} {z₀ : ℂ} (hz : ∀ n, z n ∈ complexStrip)
    (hz₀ : z₀.im ∈ Ioo (0 : ℝ) 1) (hlim : Tendsto z atTop (𝓝 z₀))
    (hblow : Tendsto (fun n ↦
      ‖fderivWithin ℝ (blockAmbient ∘ (u n).complexMap) complexStrip (z n)‖) atTop atTop)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) :
    ∃ s : HolomorphicSphere (potentialProductStructure (Fin 3)),
      (∃ x y, s.val x ≠ s.val y) ∧ s.area (sphereProductForm (Fin 3)) ≤ A := by
  have h := exists_sphere_of_native_interior_derivative_blowup
    (sphereProductForm_isSymplectic (Fin 3)) blockAmbient_isEmbedding blockAmbient_isImmersion
    u stripData_hamiltonian hz hz₀ hlim hblow hA
  rwa [block_freezeSmooth] at h

end JainFirst.Native.Slice.Block
