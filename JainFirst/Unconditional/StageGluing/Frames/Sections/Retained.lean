module

public import JainFirst.Unconditional.StageGluing.Frames.Sections.Main
public import JainFirst.Unconditional.StageGluing.Frames.Interfaces

/-!
# Package N0c in the retained form of `Frames/Interfaces.lean`

`RetainedFramedCoefficientSections` (`Frames/Interfaces.lean`, written by the frames lane) is the
frozen `UniformFramedCoefficientSections` with the restored preglue's transport retained. The sharper
lemma `exists_uniformFramedRestoredPreglue` builds the restored preglue on the given certificate, the
given axes and the given transport `T` itself, so the transport matrices agree by definition. Kept
in its own module because it imports the frames lane's statement file; the axiom check is enforced
below.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageGluing.Frames.Sections

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

/-- **N0c, retained form**, with no further hypothesis: the restored preglue is built on the given
transport, so its transport matrices are those of `T`. -/
theorem retainedFramedCoefficientSections {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    RetainedFramedCoefficientSections G φ := by
  intro axes ε F aL P δ hw s a Λ hH
  obtain ⟨r₀, hr₀, hB⟩ := exists_uniformFramedRestoredPreglue G φ P hw s a Λ hH
  refine ⟨r₀, hr₀, fun input middle output u v R m h T hT ↦ ?_⟩
  obtain ⟨C, offset, hOffset, -, -, hFramed⟩ := hB input middle output u v R m h T hT
  exact ⟨⟨m, h, a, T, C, offset, hOffset⟩, rfl, fun _ _ ↦ rfl, hFramed⟩

end JainFirst.Unconditional.StageGluing.Frames.Sections

end

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Sections.retainedFramedCoefficientSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Sections.retainedFramedCoefficientSections
