module

public import JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceFrame
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic

/-!
# Smooth compact physical covectors in the original reference frame

These are intrinsic cotangent-bundle statements. The ambient left
inverse proves smoothness of the exact supplied spatial frame reading.
A scalar cutoff supported in the physical reference window extends this
covector smoothly over the whole closed strip and preserves compact support.
-/

@[expose] public noncomputable section

open Bundle Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (S : SpatialStripTube I (M := M) δ planes)
  (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)

private theorem contMDiff_referenceAmbientCotangentPair :
    ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, A →L[ℝ] ℝ))
      (𝓘(ℝ, A).prod 𝓘(ℝ, A →L[ℝ] ℝ)) ∞
      (fun p : A × (A →L[ℝ] ℝ) ↦ (⟨p.1, p.2⟩ : CotangentBundle 𝓘(ℝ, A) A)) := by
  intro p
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_fst, ?_⟩
  have hInv (x : A) :
      (trivializationAt A (TangentSpace 𝓘(ℝ, A)) p.1).symmL ℝ x =
        ContinuousLinearMap.id ℝ A :=
    (TangentBundle.symmL_model_space (𝕜 := ℝ) p.1 x).trans ContinuousLinearMap.one_def
  simpa only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp, hInv,
    ContinuousLinearMap.comp_id] using
      (contMDiffAt_snd :
        ContMDiffAt (𝓘(ℝ, A).prod 𝓘(ℝ, A →L[ℝ] ℝ)) 𝓘(ℝ, A →L[ℝ] ℝ) ∞
          (Prod.snd : A × (A →L[ℝ] ℝ) → A →L[ℝ] ℝ) p)

private theorem contMDiff_referencePullbackCotangent :
    ContMDiff (I.prod 𝓘(ℝ, A →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun p : M × (A →L[ℝ] ℝ) ↦
        (⟨p.1, p.2.comp (mfderiv I 𝓘(ℝ, A) i p.1)⟩ : CotangentBundle I M)) := by
  let b (p : M × (A →L[ℝ] ℝ)) : CotangentBundle 𝓘(ℝ, A) A := ⟨i p.1, p.2⟩
  have hb : ContMDiff (I.prod 𝓘(ℝ, A →L[ℝ] ℝ))
      (𝓘(ℝ, A).prod 𝓘(ℝ, A →L[ℝ] ℝ)) ∞ b :=
    contMDiff_referenceAmbientCotangentPair.comp
      ((i.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  exact CotangentBundle.contMDiff_mk_comp_mfderiv
    (g := (Prod.fst : M × (A →L[ℝ] ℝ) → M)) (f := i)
    (fun _ ↦ rfl) hb contMDiff_fst i.contMDiff (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))

/-- The smooth ambient inverse recovers the exact original model frame
on every tangent vector at the same physical centre. -/
theorem referenceTubeAmbientLeftInverse_frame
    {z : Point} (hz : z ∈ openStrip) (v : E) :
    cobordismFixedBoundary_smoothLeftInverse (referenceTubeAmbientVertical S i z)
      (mfderiv I 𝓘(ℝ, A) i (S.tube (z, 0)) v) = S.frame 0 z v := by
  have hinv := cobordismFixedBoundary_smoothLeftInverse_left
    (referenceTubeAmbientVertical S i z) (referenceTubeAmbientVertical_injective S i hz)
    (S.frame 0 z v)
  have hread := referenceTubeAmbientVertical_apply S i hz (S.frame 0 z v)
  have hsymm : ((S.frame 0 z : E ≃L[ℝ] E).symm (S.frame 0 z v) : E) = v :=
    (S.frame 0 z : E ≃L[ℝ] E).symm_apply_apply v
  have h := hread.trans
    (congrArg (fun a : E ↦ mfderiv I 𝓘(ℝ, A) i (S.tube (z, 0)) a) hsymm)
  exact (congrArg
    (cobordismFixedBoundary_smoothLeftInverse (referenceTubeAmbientVertical S i z)) h).symm.trans hinv

/-- The same identity is read at the original physical strip point, using
the exact centre equality rather than an identification of unrelated fibres. -/
theorem referenceTubeAmbientLeftInverse_frame_of_centre
    {z : Point} (hz : z ∈ openStrip) {p : M}
    (hcentre : stripMap (S.map 0) z = p) (v : E) :
    cobordismFixedBoundary_smoothLeftInverse (referenceTubeAmbientVertical S i z)
      (mfderiv I 𝓘(ℝ, A) i p v) = S.frame 0 z v := by
  have hzero : stripMap (S.map 0) z = S.tube (z, 0) :=
    (S.map_zero (stripParameter z.1, chordParameter z.2)).trans (S.compactTube_pullback z 0)
  have hbase : S.tube (z, 0) = p := hzero.symm.trans hcentre
  have hpos := congrArg (fun a : M ↦ (mfderiv I 𝓘(ℝ, A) i a : E →L[ℝ] A) v) hbase
  exact (congrArg
    (cobordismFixedBoundary_smoothLeftInverse (referenceTubeAmbientVertical S i z)) hpos).symm.trans
      (referenceTubeAmbientLeftInverse_frame S i hz v)

variable {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

include i in
/-- Every smooth model covector gives a smooth intrinsic physical
covector through the exact supplied reference tube on its component window. -/
theorem contMDiffOn_reference_covector
    (u : Strip D input output) {U : Set Point} (hUi : U ⊆ openStrip)
    (q : Point → Point) (hq : ContDiffOn ℝ ∞ q U) (hqi : MapsTo q U openStrip)
    (hcentre : ∀ z ∈ U, stripMap (S.map 0) (q z) = stripMap u.map z)
    (η : Point → E →L[ℝ] ℝ) (hη : ContDiffOn ℝ ∞ η U) :
    ContMDiffOn IP (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun z ↦ (⟨stripMap u.map z,
        (η z).comp (S.frame 0 (q z)).toContinuousLinearMap⟩ : CotangentBundle I M)) U := by
  let R (z : Point) := cobordismFixedBoundary_smoothLeftInverse
    (referenceTubeAmbientVertical S i (q z))
  have hR : ContDiffOn ℝ ∞ R U :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp
      ((contDiffOn_referenceTubeAmbientVertical S i).comp hq hqi)
      (fun z hz ↦ referenceTubeAmbientVertical_injective S i (hqi hz))
  have hL : ContDiffOn ℝ ∞ (fun z ↦ (η z).comp (R z)) U := hη.clm_comp hR
  have hu : ContMDiffOn IP I ∞ (stripMap u.map) U :=
    u.smooth.mono (fun z hz ↦ Ioo_subset_Icc_self (hUi hz))
  refine ((contMDiff_referencePullbackCotangent i).comp_contMDiffOn
    (hu.prodMk hL.contMDiffOn)).congr ?_
  intro z hz
  apply CotangentBundle.ext (by rfl)
  intro v
  exact congrArg (η z)
    (referenceTubeAmbientLeftInverse_frame_of_centre S i (hqi hz) (hcentre z hz) v).symm

include i in
/-- Cutting off in the interior reference window gives a smooth physical
covector on the whole closed strip. Away from the cutoff support it is the
zero covector along the original strip, so no frame identification is
needed outside the retained component window. -/
theorem contMDiffOn_cutoff_reference_covector
    (u : Strip D input output) {U : Set Point} (hU : IsOpen U) (_hUi : U ⊆ openStrip)
    (q : Point → Point) (hq : ContDiffOn ℝ ∞ q U) (hqi : MapsTo q U openStrip)
    (hcentre : ∀ z ∈ U, stripMap (S.map 0) (q z) = stripMap u.map z)
    (η : Point → E →L[ℝ] ℝ) (hη : ContDiffOn ℝ ∞ η U)
    (β : Point → ℝ) (hβ : ContDiff ℝ ∞ β) (hβU : tsupport β ⊆ U) :
    ContMDiffOn IP (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun z ↦ (⟨stripMap u.map z,
        β z • (η z).comp (S.frame 0 (q z)).toContinuousLinearMap⟩ : CotangentBundle I M))
      closedStrip := by
  let R (z : Point) := cobordismFixedBoundary_smoothLeftInverse
    (referenceTubeAmbientVertical S i (q z))
  have hR : ContDiffOn ℝ ∞ R U :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp
      ((contDiffOn_referenceTubeAmbientVertical S i).comp hq hqi)
      (fun z hz ↦ referenceTubeAmbientVertical_injective S i (hqi hz))
  have hL : ContDiffOn ℝ ∞ (fun z ↦ (η z).comp (R z)) U := hη.clm_comp hR
  have hβL : ContDiff ℝ ∞ (fun z ↦ β z • (η z).comp (R z)) :=
    hL.contDiff_smul_of_tsupport_subset hU hβ.contDiffOn hβU
  have hu : ContMDiffOn IP I ∞ (stripMap u.map) closedStrip := u.smooth
  refine ((contMDiff_referencePullbackCotangent i).comp_contMDiffOn
    (hu.prodMk hβL.contDiffOn.contMDiffOn)).congr ?_
  intro z hz
  apply CotangentBundle.ext (by rfl)
  intro v
  by_cases hs : z ∈ tsupport β
  · have hzu := hβU hs
    have he := referenceTubeAmbientLeftInverse_frame_of_centre S i (hqi hzu) (hcentre z hzu) v
    exact congrArg (fun a : E ↦ β z * η z a) he.symm
  · have hzero : β z = 0 := image_eq_zero_of_notMem_tsupport hs
    change β z * η z (S.frame 0 (q z) v) =
      β z * η z (R z (mfderiv I 𝓘(ℝ, A) i (stripMap u.map z) v))
    simp only [hzero, zero_mul]

/-- Compact support is retained as fibrewise support of the exact
physical covector, independently of any tangent trivialization. -/
theorem hasCompactSupport_cutoff_reference_covector
    (q : Point → Point) (η : Point → E →L[ℝ] ℝ)
    (β : Point → ℝ) (hβ : HasCompactSupport β) :
    HasCompactSupport (show Point → E →L[ℝ] ℝ from fun z ↦
      β z • (η z).comp (S.frame 0 (q z)).toContinuousLinearMap) :=
  hβ.smul_right

end JainFirst.Unconditional.ContinuationPhysicalPhase

