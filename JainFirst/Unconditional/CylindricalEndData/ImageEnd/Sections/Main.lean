module

public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Interfaces
public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Sections.Frame
public import JainFirst.Unconditional.CylindricalEndData.Escape.Neighbourhood
public import JainFirst.Pairwise.HamiltonianImageContinuationData
import all JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion
import all JainFirst.Pairwise.HamiltonianImageStripData
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Package SA: uniform physical sections of the image ends (agent `isa`)

Closing theorem `imageUniformSections : ImageUniformSections G φ edge hR` (the frozen Prop of
`ImageEnd/Interfaces.lean:242`). Plan: `research/agents/cyl_end_data/image_end/survey/PLAN.md` §3 ("Weighted Fredholm
charts") and §4 (row SA). Route: the generic family theorem
`exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm`
(`Pairwise/CobordismFixedBoundaryFamilyUniformWeightFredholm.lean:53`), applied once per stage `s` to the family
`(Q, p) ↦ imageFinal Q s p` indexed by `EndFamily … × HilbertParameters` (so the rate `r` and the window `η` are chosen
before the end family, the parameter and the strip), with

* base datum the final frame of the seed, `chordFinalFrameData (P a (insert edge s, true))`; compatibility
  `stripData_freezeSmooth_compatible`; zero Hamiltonian by `rfl`;
* branes `imageLower a s` (moved vertex brane, `movedVertexEmbedding_isLagrangian`) and `imageUpperEmbedding s`
  (`imageUpperEmbedding_isLagrangian`);
* labels the seed end chords (finite by `hFinite s`), at the final points `chordFlow 0 1 (c chordStart) = c chordFinish`
  (`chord_eq_flow`); transversality from the endpoint hypothesis `hEnd s` through `nondegeneratePair_chordFlow` (the
  proof of `endPair_nondegenerate`, `Escape/Neighbourhood.lean:100`) and the chain rule for the moved brane (as in
  `nondegeneratePair_chordFinalFrame`, `ContinuationWeight/FinalFrameSpectral.lean:229`);
* cover: every final-frame chord of every member is the constant chord at the final point of a member end chord
  (`chordFinalFrameChordEquiv`), i.e. of a seed end chord (`chordEquivOfHamiltonian`);
* frozen set `imageFrozenSet a U` (closed; the label points avoid it at every time by `EndCollar`); off it every
  final-frame member equals the final-frame seed (`EndFamily.frozen` through `chordFinalFrameFamily_apply`);
* frames: `exists_sphereProductFrame_commonForm` (`Sections/Frame.lean`); matrix bound
  `exists_cobordismFixedBoundary_boundedMatrixDerivative`. Wiring as in
  `exists_mixedStageCobordismRelativeFamilyUniformLabelSections`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CylindricalEndData.ImageEnd

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
open JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
open JainFirst.Unconditional.CylindricalEndData.Escape

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "Λ" => HilbertParameters
local notation "ι" => cobordismFixedBoundary_sphereProductInclusion D
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint

local instance : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩

/-! ## Generic facts on the sphere product -/

/-- Relabel the two boundary sets of a chord along set equalities; the path is unchanged. -/
theorem exists_chord_of_sets_eq {A : StripData σ} {L₀ L₁ L₀' L₁' : Set Pt} (h₀ : L₀ = L₀')
    (h₁ : L₁ = L₁') (g : HamiltonianChord A L₀ L₁) :
    ∃ g' : HamiltonianChord A L₀' L₁', g'.val = g.val := by
  subst h₀ h₁
  exact ⟨g, rfl⟩

/-- **Final frames of data with one Hamiltonian.** The final-frame structures of two data with the same Hamiltonian
agree at `(t, x)` as soon as the two data agree at the physical point `(t, chordFlow 1 t x)` (the time-`t` copy of
`nativeCylindricalFinalFrame_common_lower`, `NativeCylindricalEndReferenceData.lean:126`). -/
theorem chordFinalFrameData_tangentEndomorphism_eq {A B : StripData σ}
    (hH : A.hamiltonian = B.hamiltonian) (t : ℝ) (x : Pt)
    (hJ : A.complexStructure.tangentEndomorphism (t, chordFlow B 1 t x) =
      B.complexStructure.tangentEndomorphism (t, chordFlow B 1 t x)) :
    (chordFinalFrameData A hσ).complexStructure.tangentEndomorphism (t, x) =
      (chordFinalFrameData B hσ).complexStructure.tangentEndomorphism (t, x) := by
  have hFlow : chordFlow A = chordFlow B := chordFlow_eq_of_hamiltonian hH
  -- Use the common model fibre when comparing maps over different flow expressions.
  let e (C : StripData σ) : Fibre ≃L[ℝ] Fibre := chordFinalFrameTransport C hω x t
  let J (C : StripData σ) (y : Pt) : Fibre →L[ℝ] Fibre :=
    C.complexStructure.tangentEndomorphism (t, y)
  have he : e A = e B := by
    apply ContinuousLinearEquiv.ext
    funext w
    have hd := congrArg (fun f : Pt → Pt ↦ (mfderiv Iₛ Iₛ f x w : Fibre))
      (congrFun (congrFun hFlow 1) t)
    exact Eq.trans (α := Fibre) (chordFinalFrameTransport_apply A hω x t w)
      (hd.trans (chordFinalFrameTransport_apply B hω x t w).symm)
  ext v
  change (chordFinalFrameFamily A hω).tangentEndomorphism (t, x) v =
    (chordFinalFrameFamily B hω).tangentEndomorphism (t, x) v
  rw [chordFinalFrameFamily_apply, chordFinalFrameFamily_apply]
  change (e A).symm (J A (chordFlow A 1 t x) (e A v)) =
    (e B).symm (J B (chordFlow B 1 t x) (e B v))
  change J A (chordFlow B 1 t x) = J B (chordFlow B 1 t x) at hJ
  rw [he, hFlow, hJ]

/-! ## The image ends at the manuscript structures -/

variable (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "hJ₀" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "P" => originalHeightData hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
local notation "IV" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

/-- All end seeds at one height have one chord flow (the height Hamiltonian). -/
theorem chordFlow_imageSeed (a : D → Vec3) (s : Finset E) :
    chordFlow (P a (imageIndex edge s)) = chordFlow (P a (∅, false)) :=
  chordFlow_eq_of_hamiltonian (by
    ext z
    exact Eq.refl (sphereProductHeight a z.2))

/-- The frozen set of the image-end final frames is closed. -/
theorem isClosed_imageFrozenSet (a : D → Vec3) (U : Set Pt) : IsClosed (imageFrozenSet edge hR a U) := by
  have hc : Continuous (fun q : ℝ × Pt ↦ (q.1, chordFlow (P a (∅, false)) 1 q.1 q.2)) :=
    continuous_fst.prodMk ((chordFlow_contMDiff (P a (∅, false)) hω).continuous.comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
  exact isClosed_closure.preimage hc

/-- The closure of the permitted region misses the moving interior of the collar. -/
theorem not_mem_interior_of_mem_closure_endFreeRegion {a : D → Vec3} {U : Set Pt} {t : ℝ} {y : Pt}
    (h : (t, y) ∈ closure (endFreeRegion hJ₀ Up hUp a U)) :
    chordFlow (P a (∅, false)) t 0 y ∉ interior U := by
  let f := fun q : ℝ × Pt ↦ chordFlow (P a (∅, false)) q.1 0 q.2
  have hc : Continuous f :=
    (chordFlow_contMDiff (P a (∅, false)) hω).continuous.comp
      ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  have hsub : endFreeRegion hJ₀ Up hUp a U ⊆ f ⁻¹' Uᶜ := fun q hq ↦ hq.2
  have h' := hc.closure_preimage_subset Uᶜ (closure_mono hsub h)
  rw [closure_compl] at h'
  exact h'

/-- The moved vertex brane at a preimage of the start of a seed end chord is the end of that chord. -/
theorem imageLower_apply_of_chord (a : D → Vec3) (s : Finset E)
    (c : EndChord G edge hR (P a (imageIndex edge s)) (imageIndex edge s)) {x : V → TrineLevel}
    (hx : vertexBraneParam G φ x = c.val chordStart) :
    imageLower G φ edge hR a s x = c.val chordFinish := by
  change (movedVertexEmbedding G φ (P a (imageIndex edge s))) x = _
  rw [coe_movedVertexEmbedding]
  change chordFlow (P a (imageIndex edge s)) 0 1 (vertexBraneParam G φ x) = _
  rw [hx]
  exact chord_eq_flow (P a (imageIndex edge s)) hω c chordFinish

/-- **Transversality at the final points** from the endpoint nondegeneracy of the image seed: at a common point of
the moved vertex brane and the image brane the two tangent ranges are complementary. -/
theorem imageEnd_transverse (a : D → Vec3) (s : Finset E)
    (hEnd : NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel (imageIndex edge s).1)
      (P a (imageIndex edge s)) (vertexBraneParam G φ)
      (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge (imageIndex edge s)))
    {x : V → TrineLevel} {y : NativeStageCarrier (imageIndex edge s).1}
    (hxy : imageLower G φ edge hR a s x = imageUpperEmbedding hR edge s y) :
    IsCompl (LinearMap.range (mfderiv (nativeVertexModel V) Iₛ (imageLower G φ edge hR a s) x).toLinearMap)
      (LinearMap.range
        (mfderiv (nativeStageModel (imageIndex edge s).1) Iₛ (imageUpperEmbedding hR edge s) y).toLinearMap) := by
  have hnd := nondegeneratePair_chordFlow (P a (imageIndex edge s)) hω (vertexBraneParam G φ)
    (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge (imageIndex edge s))
    (nativeVertexParam_isLagrangianEmbedding G φ)
    (nativeTraceEndStageParam_isLagrangianEmbedding hR (Fact.out (p := R < 1 / 8)) edge (imageIndex edge s))
    (JainFirst.Unconditional.OrdinaryStage.vertexStage_complementary_dimensions G φ (imageIndex edge s).1).symm
    hEnd
  have hcoe₀ : ⇑(imageLower G φ edge hR a s) =
      chordFlow (P a (imageIndex edge s)) 0 1 ∘ vertexBraneParam G φ :=
    coe_movedVertexEmbedding G φ _
  rw [hcoe₀, coe_imageUpperEmbedding] at hxy ⊢
  have hc := hnd.2.2.2 x y hxy
  have hflow_md : MDifferentiableAt Iₛ Iₛ (chordFlow (P a (imageIndex edge s)) 0 1)
      (vertexBraneParam G φ x) :=
    ((chordFlow_contMDiff (P a (imageIndex edge s)) hω).comp
      ((contMDiff_const (c := ((0 : ℝ), (1 : ℝ)))).prodMk contMDiff_id)).mdifferentiable (by simp) _
  have hlow_md : MDifferentiableAt (nativeVertexModel V) Iₛ (vertexBraneParam G φ) x :=
    hnd.1.isImmersion.contMDiff.mdifferentiable (by simp) x
  rw [mfderiv_comp x hflow_md hlow_md]
  convert hc using 1
  · rfl
  · ext w
    constructor
    · rintro ⟨w', rfl⟩
      exact ⟨_, ⟨w', rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w', rfl⟩, rfl⟩
      exact ⟨w', rfl⟩
  · ext w
    constructor
    · intro hw
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w', hw', rfl⟩
      exact hw'

/-- **The label points avoid the frozen set at every time** (`EndCollar`): the physical point of the final point of a
seed end chord at time `t` is the chord point at time `t`, whose backward flow is the chord start, in the interior of
the collar. -/
theorem imageLower_not_mem_frozenSet {a : D → Vec3} {U : Set Pt} (hU : EndCollar G edge hJ₀ Up hUp hR a U)
    (s : Finset E) (c : EndChord G edge hR (P a (imageIndex edge s)) (imageIndex edge s))
    {x : V → TrineLevel} (hx : vertexBraneParam G φ x = c.val chordStart) (t : ℝ) :
    (t, imageLower G φ edge hR a s x) ∉ imageFrozenSet edge hR a U := by
  intro h
  have h' := not_mem_interior_of_mem_closure_endFreeRegion edge hR
    (y := chordFlow (P a (∅, false)) 1 t (imageLower G φ edge hR a s x)) h
  have hc1 : chordFlow (P a (∅, false)) 0 1 (c.val chordStart) = c.val chordFinish := by
    rw [← chordFlow_imageSeed edge hR a s]
    exact chord_eq_flow (P a (imageIndex edge s)) hω c chordFinish
  rw [imageLower_apply_of_chord G φ edge hR a s c hx, chordFlow_trans (P a (∅, false)) hω, ← hc1,
    chordFlow_trans (P a (∅, false)) hω, chordFlow_self] at h'
  exact h' (hU.2 (imageIndex edge s) c)

/-- **Off the frozen set every final-frame member is the final-frame seed** (`EndFamily.frozen`). -/
theorem imageFinal_frozen {a : D → Vec3} {U : Set Pt} (Q : EndFamily hJ₀ Up hUp a U) (s : Finset E) (p : Λ)
    {z : ℝ × Pt} (hz : z ∉ imageFrozenSet edge hR a U) :
    (imageFinal edge hR Q s p).complexStructure.tangentEndomorphism z =
      (chordFinalFrameData (P a (imageIndex edge s)) hσ).complexStructure.tangentEndomorphism z := by
  obtain ⟨t, x⟩ := z
  have hfree : (t, chordFlow (P a (imageIndex edge s)) 1 t x) ∉ endFreeRegion hJ₀ Up hUp a U := by
    rw [chordFlow_imageSeed edge hR a s]
    exact fun h ↦ hz (subset_closure h)
  exact chordFinalFrameData_tangentEndomorphism_eq (Q.sameHamiltonian p (imageIndex edge s)) t x
    (Q.frozen p (imageIndex edge s) _ (Or.inr hfree))

/-- **Cover by the seed end chords.** Every final-frame chord of every member starts at the final point of a seed
end chord (`chordFinalFrameChordEquiv`, `chordEquivOfHamiltonian`). -/
theorem imageFinal_cover {a : D → Vec3} {U : Set Pt} (Q : EndFamily hJ₀ Up hUp a U) (s : Finset E) (p : Λ)
    (g : HamiltonianChord (imageFinal edge hR Q s p) (range (imageLower G φ edge hR a s))
      (range (imageUpperEmbedding hR edge s))) :
    ∃ c : EndChord G edge hR (P a (imageIndex edge s)) (imageIndex edge s),
      g.val chordStart = c.val chordFinish := by
  have hH := Q.sameHamiltonian p (imageIndex edge s)
  obtain ⟨g', hg'⟩ := exists_chord_of_sets_eq (A := chordFinalFrameData (Q.data p (imageIndex edge s)) hσ)
    (range_movedVertexEmbedding G φ hH) (range_imageUpperEmbedding hR edge s) g
  have hval : g'.val chordStart =
      ((chordFinalFrameChordEquiv (Q.data p (imageIndex edge s)) hσ).symm g').val chordFinish := by
    have h := chordFinalFrameChord_apply (Q.data p (imageIndex edge s)) hσ
      ((chordFinalFrameChordEquiv (Q.data p (imageIndex edge s)) hσ).symm g') chordStart
    rw [← chordFinalFrameChordEquiv_apply, Equiv.apply_symm_apply] at h
    exact h
  refine ⟨chordEquivOfHamiltonian hH _ _
    ((chordFinalFrameChordEquiv (Q.data p (imageIndex edge s)) hσ).symm g'), ?_⟩
  rw [chordEquivOfHamiltonian_val, ← hg']
  exact hval

/-- **Package SA (closing theorem).** At a height with the image-end hypotheses, for every collar and every stage,
one rate `r > 0` and one window `0 < η ≤ r`, chosen before the end family, the parameter and the strip, such that
every final-frame strip of every member of every end family over the collar has the physical sections at `(r, η)`. -/
theorem imageUniformSections : ImageUniformSections G φ edge hR := by
  intro a hEnd hFinite U hU s
  have : Finite (EndChord G edge hR (P a (imageIndex edge s)) (imageIndex edge s)) := hFinite s
  have hp : ∀ c : EndChord G edge hR (P a (imageIndex edge s)) (imageIndex edge s),
      ∃ x, vertexBraneParam G φ x = c.val chordStart := fun c ↦ by
    change c.val chordStart ∈ range (vertexBraneParam G φ)
    rw [range_vertexBraneParam G φ]
    exact c.property.1
  choose pL hpL using hp
  have hq : ∀ c : EndChord G edge hR (P a (imageIndex edge s)) (imageIndex edge s),
      ∃ y, imageUpperEmbedding hR edge s y = c.val chordFinish := fun c ↦ by
    obtain ⟨y, hy⟩ := c.property.2.1
    exact ⟨y, by rw [coe_imageUpperEmbedding]; exact hy⟩
  choose qL hqL using hq
  have hj₀ (c : EndChord G edge hR (P a (imageIndex edge s)) (imageIndex edge s)) :
      imageLower G φ edge hR a s (pL c) = c.val chordFinish :=
    imageLower_apply_of_chord G φ edge hR a s c (hpL c)
  have hx (c : EndChord G edge hR (P a (imageIndex edge s)) (imageIndex edge s)) :
      imageLower G φ edge hR a s (pL c) = imageUpperEmbedding hR edge s (qL c) :=
    (hj₀ c).trans (hqL c).symm
  obtain ⟨r, hr, η, hη, hηr, hFam⟩ := exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm
    (i := ι) (A := chordFinalFrameData (P a (imageIndex edge s)) hσ)
    (j₀ := imageLower G φ edge hR a s) (j₁ := imageUpperEmbedding hR edge s)
    hσ (stripData_freezeSmooth_compatible _ 0)
    (movedVertexEmbedding_isLagrangian G φ _) (imageUpperEmbedding_isLagrangian hR edge s)
    (fun k : EndFamily hJ₀ Up hUp a U × Λ ↦ imageFinal edge hR k.1 s k.2) (fun _ _ _ ↦ rfl)
    pL qL hx (fun c ↦ imageEnd_transverse G φ edge hR a s (hEnd s) (hx c))
    (fun k g ↦ by
      obtain ⟨c, hc⟩ := imageFinal_cover G φ edge hR k.1 s k.2 g
      exact ⟨c, (hj₀ c).trans hc.symm⟩)
    (isClosed_imageFrozenSet edge hR a U)
    (fun c t _ ↦ imageLower_not_mem_frozenSet G φ edge hR hU s c (hpL c) t)
    (fun k _ hz ↦ imageFinal_frozen edge hR k.1 s k.2 hz)
  refine ⟨r, hr, η, hη, hηr, ?_⟩
  intro Q p x y v
  obtain ⟨hRead, hChoose⟩ := hFam (Q, p) v
  have hFace (b : Bool) (t : ChordInterval) : v.map (side b, t) = v.map (side b, mid) := by
    cases b
    · exact ((v.atOutput t).trans
        (Native.Gluing.chord_constant_of_zeroHamiltonian _ (fun _ _ ↦ rfl) y t)).trans
        ((v.atOutput mid).trans
          (Native.Gluing.chord_constant_of_zeroHamiltonian _ (fun _ _ ↦ rfl) y mid)).symm
    · exact ((v.atInput t).trans
        (Native.Gluing.chord_constant_of_zeroHamiltonian _ (fun _ _ ↦ rfl) x t)).trans
        ((v.atInput mid).trans
          (Native.Gluing.chord_constant_of_zeroHamiltonian _ (fun _ _ ↦ rfl) x mid)).symm
  obtain ⟨F, hCommon, hF⟩ := exists_sphereProductFrame_commonForm v.map v.smooth
    (fun b ↦ v.map (side b, mid)) hFace hr hRead
  obtain ⟨T, _, hNative⟩ := hChoose F hCommon hF
  obtain ⟨B, hB, hMatrix⟩ :=
    exists_cobordismFixedBoundary_boundedMatrixDerivative F.matrix F.matrix_smooth hr.le hF
  refine ⟨⟨F, hRead, ⟨B, hB, hMatrix⟩, T, fun δ hδ hsmall ↦ ?_⟩⟩
  obtain ⟨C, hC₀, hC₁, _, hC₂, hC₃⟩ := hNative δ hδ hsmall
  exact ⟨C, hC₀, hC₁, hC₂, hC₃⟩

end JainFirst.Unconditional.CylindricalEndData.ImageEnd
