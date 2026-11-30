module

public import JainFirst.Native.StripAnalysis.FrameAtlas

/-! Restrict an actual geometric strip end frame to a smaller open region. -/

public noncomputable section

open Function Set

namespace JainFirst.Native.StripAnalysis

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : Bool → ℝ → Submodule ℝ V} {J : ℝ × ℝ → V →L[ℝ] V} {κ : ℝ}

/-- Restriction retains the literal reference model, fibre maps and all
quantitative bounds. It allows a geometric end frame to be used entirely
inside a region where the physical structure is frozen. -/
@[expose] def StripTransverseLocalFrame.restrict
    (F : StripTransverseLocalFrame P J κ) (U : Set (ℝ × ℝ))
    (hU : IsOpen U) (hUF : U ⊆ F.region) : StripTransverseLocalFrame P J κ where
  model := F.model
  region := U
  regionOpen := hU
  intoModel := F.intoModel
  outOfModel := F.outOfModel
  intoSmooth := F.intoSmooth.mono (fun _ hz ↦ ⟨hUF hz.1, hz.2⟩)
  outSmooth := F.outSmooth.mono (fun _ hz ↦ ⟨hUF hz.1, hz.2⟩)
  inverse z hz := F.inverse z ⟨hUF hz.1, hz.2⟩
  principal z hz v := F.principal z ⟨hUF hz.1, hz.2⟩ v
  intoPlanes s := ⟨fun hs ↦ (F.intoPlanes s).1 (hUF hs),
    fun hs ↦ (F.intoPlanes s).2 (hUF hs)⟩
  outPlanes s := ⟨fun hs ↦ (F.outPlanes s).1 (hUF hs),
    fun hs ↦ (F.outPlanes s).2 (hUF hs)⟩
  bounded := by
    obtain ⟨B, hB, h⟩ := F.bounded
    exact ⟨B, hB, fun z hz ↦ h z ⟨hUF hz.1, hz.2⟩⟩
  jetDecay := by
    obtain ⟨C, hC, h⟩ := F.jetDecay
    exact ⟨C, hC, fun z hz ↦ h z ⟨hUF hz.1, hz.2⟩⟩

end JainFirst.Native.StripAnalysis
