module

public import JainFirst.Native.BlockCEnergy
public import JainFirst.StripPrismNative
import all JainFirst.Floer.StripClass
import all JainFirst.StripPrismNative
import all JainFirst.StripPrismSubdivision
import all JainFirst.Native.SliceCornerChords
import all JainFirst.RelativeEvaluation

/-!
# Integral classes of stationary block strips

The unique stationary strip has zero in the actual integral labelled cone,
not merely zero area or weight. The proof uses the existing geometric cut
prism, retaining the two boundary labels throughout. Constant stabilizers can
therefore be deleted from a component class sum without an extra assumption.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti JainFirst.Floer
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem rectangleClass_self_zero
    {M : Type} [TopologicalSpace M] (L : Bool → Set M)
    (f : C(ℝ × ℝ, M)) (g : ∀ j, C(ℝ, L j))
    (hbot : ∀ s, f (s, 0) = (g false s : M))
    (htop : ∀ s, f (s, 1) = (g true s : M)) (a : ℝ) :
    StripPrism.rectangleClass L f g a a = 0 := by
  have h := StripPrism.rectangleClass_cut L f g hbot htop a a a
  have hs := congrArg (fun x ↦ x - StripPrism.rectangleClass L f g a a) h
  simpa only [sub_self, add_sub_cancel_right] using hs.symm

private theorem affineChain_eq_of_constant
    {V M : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]
    (f : C(V, M)) (p : M) (hf : ∀ x, f x = p) {n : ℕ}
    (v w : Fin (n + 1) → V) : StripPrism.affineChain f v = StripPrism.affineChain f w := by
  unfold StripPrism.affineChain
  congr 1
  apply ContinuousMap.ext
  intro x
  exact (hf _).trans (hf _).symm

/-- The stationary block strip has zero integral labelled class, including its two sides. -/
@[simp] theorem constantStrip_polygonClass_zero {t : ℝ} (p : Corner t) :
    (constantStrip p).polygonClass = 0 := by
  let u := constantStrip p
  have hr : StripPrism.rectangleClass (stripLabels (TiltedTorus.vertexTorus t) trine)
      u.prismMap u.prismSides 0 1 =
    StripPrism.rectangleClass (stripLabels (TiltedTorus.vertexTorus t) trine)
      u.prismMap u.prismSides 0 0 := by
    unfold StripPrism.rectangleClass
    apply congrArg₂ (PolygonClass.ofChains _)
    · unfold StripPrism.rectangleChain
      apply congrArg₂ (· - ·) <;>
        exact affineChain_eq_of_constant u.prismMap p.val (fun _ ↦ rfl) _ _
    · unfold StripPrism.rectangleSides
      apply congrArg₂ (· - ·)
      · apply congrArg (PolygonClass.side _ false 1)
        exact affineChain_eq_of_constant (u.prismSides false) ⟨p.val, p.property.1⟩
          (fun _ ↦ rfl) _ _
      · apply congrArg (PolygonClass.side _ true 1)
        exact affineChain_eq_of_constant (u.prismSides true) ⟨p.val, p.property.2⟩
          (fun _ ↦ rfl) _ _
  rw [u.polygonClass_eq_rectangleClass, hr]
  exact rectangleClass_self_zero _ _ _ u.prismMap_bottom u.prismMap_top 0

/-- Every actual stationary block strip contributes zero to the integral class sum. -/
theorem stationary_strip_polygonClass_zero {t : ℝ} {input output : Chord t}
    (u : NativeInterface.Strip input output) (hu : ¬u.Nonstationary) :
    u.polygonClass = 0 := by
  let p := (cornerChordEquiv t).symm output
  have hm : u.map = (constantStrip p).map := stationary_strip_map u hu
  have hc : u.polygonClass = (constantStrip p).polygonClass := by
    have hlo : lowerSide u = lowerSide (constantStrip p) := by
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun f ↦ f (coordinate 1 x, chordStart)) hm
    have hhi : upperSide u = upperSide (constantStrip p) := by
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun f ↦ f (coordinate 1 x, chordFinish)) hm
    simp only [Strip.polygonClass, hlo, hhi, hm]
  exact hc.trans (constantStrip_polygonClass_zero p)

/-- Zero-energy block components also vanish in the integral labelled cone. -/
theorem zeroEnergy_strip_polygonClass_zero {t : ℝ} {input output : Chord t}
    (u : NativeInterface.Strip input output) (hu : u.energy = 0) :
    u.polygonClass = 0 :=
  stationary_strip_polygonClass_zero u
    (u.not_nonstationary_of_energy_zero stripData_hamiltonian hu)

end JainFirst.Native.Slice.Block
