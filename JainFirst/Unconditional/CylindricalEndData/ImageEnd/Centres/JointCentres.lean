module

public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.UniversalAt
public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Interfaces
public import JainFirst.Unconditional.CylindricalEndData.Construction
public import JainFirst.Unconditional.CylindricalEndData.FirstLemmas
public import JainFirst.Pairwise.CobordismFixedBoundaryCayleyBaseUniqueness
import all JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion

/-!
# Package JC: joint centres of the image ends (agent `ijc`)

`imageJointCentres : ImageJointCentres G φ edge hR` (the frozen statement `ImageEnd/Interfaces.lean:264`), with no
further hypothesis. The generic joint centre of a final-frame Hilbert family (`exists_finalFrame_hilbertJointSection_at`,
`Centres/UniversalAt.lean`) is applied to the family `p ↦ Q.data p (imageIndex edge s)` (its final frames are
`imageFinal Q s p`), with the native Hilbert/Cayley representation of the end family (`EndFamily.coefficient`, about
the common lower slice `Jref`), and the image-end adapter facts:

* `Centres.closure_chordFlowFreeTarget_subset` — the closure of the permitted region avoids the moving interior collar;
* `Centres.exists_endChord_of_finalChord`, `Centres.exists_endStrip_of_finalStrip` — chords and strips of the final
  frame between the two embedding ranges come from end chords and end strips (`chordFinalFrameChordEquiv`,
  `chordPhysicalFrameStrip`);
* `Centres.isCompact_imageFrozenSet` — the frozen set is compact (preimage of the compact closure of the permitted
  region under the physical homeomorphism);
* `Centres.imageFinal_frozen` — off the frozen set all final-frame members agree (`EndFamily.frozen` at the physical
  point and the conjugation identity);
* `Centres.finalChord_not_mem_imageFrozenSet` — the final-frame chords avoid the frozen set (`EndCollar`);
* `Centres.exists_imageVisit` — a visit of the physical strip (`EndVisits`) is a point of the final-frame strip whose
  physical point lies in the active cutoff region.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CylindricalEndData.ImageEnd

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block.F3
open JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
open JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
open JainFirst.Unconditional.CylindricalEndData.Escape
open JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "Λ" => HilbertParameters
local notation "ι" => cobordismFixedBoundary_sphereProductInclusion D

/-- The closure of the permitted region of `A` avoids the moving interior of `U`. -/
theorem Centres.closure_chordFlowFreeTarget_subset (A : StripData σ) (U : Set Pt) :
    closure (chordFlowFreeTarget A U) ⊆ {r : ℝ × Pt | chordFlow A r.1 0 r.2 ∉ interior U} := by
  apply closure_minimal
  · rintro r ⟨-, hr⟩ hint
    exact hr (interior_subset hint)
  · exact isOpen_interior.isClosed_compl.preimage
      ((chordFlow_contMDiff A (hσ).isNondegenerate).continuous.comp
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))

variable (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

/-- A chord of the final frame of `A` between the two embedding ranges is the constant path at the final endpoint of
an end chord of `A`. -/
theorem Centres.exists_endChord_of_finalChord (s : Finset E) {A B : StripData σ}
    (hH : A.hamiltonian = B.hamiltonian)
    (g : HamiltonianChord (chordFinalFrameData A hσ) (range (movedVertexEmbedding G φ B))
      (range (imageUpperEmbedding hR edge s))) :
    ∃ γ : EndChord G edge hR A (imageIndex edge s), ∀ t, g.val t = γ.val chordFinish := by
  have h₀ := range_movedVertexEmbedding G φ hH
  have h₁ := range_imageUpperEmbedding hR edge s
  revert g
  rw [h₀, h₁]
  intro g
  refine ⟨(chordFinalFrameChordEquiv A hσ).symm g, fun t ↦ ?_⟩
  have he : chordFinalFrameChord A hσ ((chordFinalFrameChordEquiv A hσ).symm g) = g := by
    rw [← chordFinalFrameChordEquiv_apply, Equiv.apply_symm_apply]
  rw [← chordFinalFrameChord_apply A hσ ((chordFinalFrameChordEquiv A hσ).symm g) t, he]

/-- A strip of the final frame of `A` between chords of the two embedding ranges is the final frame of an end strip
of `A` (`chordPhysicalFrameStrip`), nonstationary when it is. -/
theorem Centres.exists_endStrip_of_finalStrip (s : Finset E) {A B : StripData σ}
    (hH : A.hamiltonian = B.hamiltonian)
    {x y : HamiltonianChord (chordFinalFrameData A hσ) (range (movedVertexEmbedding G φ B))
      (range (imageUpperEmbedding hR edge s))}
    (v : Strip (chordFinalFrameData A hσ) x y) :
    ∃ (x₀ y₀ : EndChord G edge hR A (imageIndex edge s)) (u : Strip A x₀ y₀),
      u.map = chordFromFinalMap A (hσ).isNondegenerate v.map ∧ (v.Nonstationary → u.Nonstationary) := by
  have h₀ := range_movedVertexEmbedding G φ hH
  have h₁ := range_imageUpperEmbedding hR edge s
  revert x y v
  rw [h₀, h₁]
  intro x y v
  obtain ⟨x₀, rfl⟩ : ∃ x₀, chordFinalFrameChord A hσ x₀ = x :=
    ⟨(chordFinalFrameChordEquiv A hσ).symm x, by
      rw [← chordFinalFrameChordEquiv_apply, Equiv.apply_symm_apply]⟩
  obtain ⟨y₀, rfl⟩ : ∃ y₀, chordFinalFrameChord A hσ y₀ = y :=
    ⟨(chordFinalFrameChordEquiv A hσ).symm y, by
      rw [← chordFinalFrameChordEquiv_apply, Equiv.apply_symm_apply]⟩
  refine ⟨x₀, y₀, chordPhysicalFrameStrip hσ v, rfl, fun hv ↦ ?_⟩
  rw [← chordFinalFrameStrip_nonstationary_iff hσ]
  rwa [show chordFinalFrameStrip hσ (chordPhysicalFrameStrip hσ v) = v from
    (chordFinalFrameStripHomeomorph hσ).right_inv v]

local notation "hJ₀" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "P" => originalHeightData hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)

/-- The frozen set of the image-end final frames is compact. -/
theorem Centres.isCompact_imageFrozenSet (a : D → Vec3) (U : Set Pt) :
    IsCompact (imageFrozenSet edge hR a U) := by
  show IsCompact ((physicalHomeomorph (hσ).isNondegenerate (P a (∅, false))) ⁻¹'
    closure (endFreeRegion hJ₀ Up hUp a U))
  exact (Homeomorph.isCompact_preimage _).2 (endFreeRegion_closure_isCompact hJ₀ Up hUp a U)

/-- The flow of every member at an image index is the flow of the representative seed `P a (∅, false)`. -/
theorem Centres.chordFlow_member {a : D → Vec3} {U : Set Pt} (Q : EndFamily hJ₀ Up hUp a U)
    (s : Finset E) (p : Λ) :
    chordFlow (Q.data p (imageIndex edge s)) = chordFlow (P a (∅, false)) :=
  finalFrame_chordFlow_eq ((Q.sameHamiltonian p (imageIndex edge s)).trans (by
    ext z
    exact Eq.refl (sphereProductHeight a z.2)))

/-- Off the frozen set (and at the base parameter) all final-frame members agree. -/
theorem Centres.imageFinal_frozen {a : D → Vec3} {U : Set Pt} (Q : EndFamily hJ₀ Up hUp a U)
    (s : Finset E) (p b : Λ) (q : ℝ × Pt) (hq : b = p ∨ q ∉ imageFrozenSet edge hR a U) :
    (chordFinalFrameData (Q.data b (imageIndex edge s)) hσ).complexStructure.tangentEndomorphism q =
      (chordFinalFrameData (Q.data p (imageIndex edge s)) hσ).complexStructure.tangentEndomorphism q := by
  rcases hq with rfl | hq
  · rfl
  have hH (c : Λ) : (Q.data c (imageIndex edge s)).hamiltonian = (Q.data p (imageIndex edge s)).hamiltonian :=
    (Q.sameHamiltonian c (imageIndex edge s)).trans (Q.sameHamiltonian p (imageIndex edge s)).symm
  have hfree : (q.1, chordFlow (Q.data p (imageIndex edge s)) 1 q.1 q.2) ∉ endFreeRegion hJ₀ Up hUp a U := by
    rw [Centres.chordFlow_member edge hR Q s p]
    exact fun h ↦ hq (subset_closure h)
  have hJ := (Q.frozen b (imageIndex edge s) _ (Or.inr hfree)).trans
    (Q.frozen p (imageIndex edge s) _ (Or.inr hfree)).symm
  ext v
  rw [finalFrame_tangentEndomorphism hσ (hH b) q v, finalFrame_tangentEndomorphism hσ (hH p) q v, hJ]

/-- The final-frame chords between the two embedding ranges avoid the frozen set. -/
theorem Centres.finalChord_not_mem_imageFrozenSet {a : D → Vec3} {U : Set Pt}
    (hU : EndCollar G edge hJ₀ Up hUp hR a U) (Q : EndFamily hJ₀ Up hUp a U) (s : Finset E) (p : Λ)
    (g : HamiltonianChord (imageFinal edge hR Q s p) (range (imageLower G φ edge hR a s))
      (range (imageUpperEmbedding hR edge s))) (t : ChordInterval) :
    (t.val, g.val t) ∉ imageFrozenSet edge hR a U := by
  have hH : (Q.data p (imageIndex edge s)).hamiltonian = (P a (imageIndex edge s)).hamiltonian :=
    Q.sameHamiltonian p (imageIndex edge s)
  obtain ⟨γ, hγ⟩ := Centres.exists_endChord_of_finalChord G φ edge hR s hH g
  intro hK
  have h1 := Centres.closure_chordFlowFreeTarget_subset (P a (∅, false)) U hK
  apply h1
  change chordFlow (P a (∅, false)) t.val 0 (chordFlow (P a (∅, false)) 1 t.val (g.val t)) ∈ interior U
  rw [chordFlow_trans _ (hσ).isNondegenerate, hγ, ← Centres.chordFlow_member edge hR Q s p]
  have hs := chord_eq_flow_from_final (Q.data p (imageIndex edge s)) (hσ).isNondegenerate γ chordStart
  change chordFlow (Q.data p (imageIndex edge s)) 1 0 (γ.val chordFinish) = γ.val chordStart at hs
  rw [hs]
  exact hU.2 (imageIndex edge s) (chordEquivOfHamiltonian hH _ _ γ)

/-- **The visit.** If the physical strip of a nonstationary final-frame strip `v` has the visits of the escape
collar, some point of the open strip has its physical point in the active region of the cutoff of the end family. -/
theorem Centres.exists_imageVisit {a : D → Vec3} {U : Set Pt} (Q : EndFamily hJ₀ Up hUp a U)
    (s : Finset E) (p : Λ)
    (hVis : EndVisits G edge hJ₀ Up hUp hR a U (Q.data p (imageIndex edge s)) (imageIndex edge s))
    {x y : HamiltonianChord (imageFinal edge hR Q s p) (range (imageLower G φ edge hR a s))
      (range (imageUpperEmbedding hR edge s))}
    (v : Strip (imageFinal edge hR Q s p) x y) (hv : v.Nonstationary) :
    ∃ z ∈ Floer.openStrip,
      Q.cutoff (imageIndex edge s)
          (z.2, sphereProductInclusion D
            (chordFlow (Q.data p (imageIndex edge s)) 1 z.2 (stripMap v.map z))) ≠ 0 ∧
        (z.2, sphereProductInclusion D
            (chordFlow (Q.data p (imageIndex edge s)) 1 z.2 (stripMap v.map z))) ∈
          interior (Q.support (imageIndex edge s) : Set (ℝ × (D → Vec3))) := by
  have hH : (Q.data p (imageIndex edge s)).hamiltonian = (P a (imageIndex edge s)).hamiltonian :=
    Q.sameHamiltonian p (imageIndex edge s)
  obtain ⟨x₀, y₀, u, hu, hns⟩ := Centres.exists_endStrip_of_finalStrip G φ edge hR s hH v
  obtain ⟨W, -, ⟨z, hz⟩, hW⟩ := hVis x₀ y₀ u (hns hv)
  obtain ⟨hzO, hzF, -, -⟩ := hW z hz
  have hmap : stripMap u.map z =
      chordFlow (Q.data p (imageIndex edge s)) 1 z.2 (stripMap v.map z) := by
    rw [hu]
    exact stripMap_chordFromFinalMap _ _ v.map (Ioo_subset_Icc_self hzO)
  rw [hmap] at hzF
  have hne := (Q.cutoff_active (imageIndex edge s) _).2 hzF
  exact ⟨z, hzO, hne, Q.cutoff_support (imageIndex edge s) (subset_tsupport _ hne)⟩

/-- **Package JC (closing theorem).** `ImageJointCentres` holds: every nonstationary final-frame strip of every
image member with the visits of the escape collar, at every positive weight, with a Fredholm weighted section in a
compact tube at the centre, has a joint centre of the final-frame family, frozen off `imageFrozenSet a U`. -/
theorem imageJointCentres : ImageJointCentres G φ edge hR := by
  intro a U hU Q s p hVis δ hδ x y v F T C hC0 hCs hFred hv
  have he : ⇑ι = sphereProductInclusion D := by
    rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hFreeze := seed_freeze_zero hJ₀ Up hUp a (imageIndex edge s)
  have hCompat := (exists_nativeCayleyBaseField_of_stripData (hσ).isNondegenerate
    (P a (imageIndex edge s))).1
  simp only [hFreeze] at hCompat
  have hSmooth₀ := contMDiff_nativeCayleyBaseField_of_reconstructs σ (hσ).isNondegenerate
    (P a (imageIndex edge s)) (Q.baseCoefficient (imageIndex edge s))
    (fun q ↦ by rw [hFreeze]; exact Q.base_valid (imageIndex edge s) q)
    (fun q ↦ by rw [hFreeze]; exact Q.base_eq (imageIndex edge s) q)
  have hBH (b : Λ) : (Q.data b (imageIndex edge s)).hamiltonian =
      (Q.data p (imageIndex edge s)).hamiltonian :=
    (Q.sameHamiltonian b (imageIndex edge s)).trans (Q.sameHamiltonian p (imageIndex edge s)).symm
  have hCoeff (b : Λ) (q : ℝ × Pt) := Q.coefficient b (imageIndex edge s) q
  rw [← he] at hCoeff
  have hOff (q : ℝ × Pt) (hq : q ∉ imageFrozenSet edge hR a U) :
      Q.cutoff (imageIndex edge s)
        (q.1, ι (chordFlow (Q.data p (imageIndex edge s)) 1 q.1 q.2)) = 0 := by
    by_contra hne
    rw [he] at hne
    have hfree := (Q.cutoff_active (imageIndex edge s)
      (q.1, chordFlow (Q.data p (imageIndex edge s)) 1 q.1 q.2)).1 hne
    rw [Centres.chordFlow_member edge hR Q s p] at hfree
    exact hq (subset_closure hfree)
  have hFix (b : Λ) (q : ℝ × Pt) (hq : b = p ∨ q ∉ imageFrozenSet edge hR a U) :
      (chordFinalFrameData (Q.data b (imageIndex edge s)) hσ).complexStructure.tangentEndomorphism q =
        (imageFinal edge hR Q s p).complexStructure.tangentEndomorphism q :=
    Centres.imageFinal_frozen edge hR Q s p b q hq
  have hEnd (out : Bool) (t : ChordInterval) :
      (t.val, (if out then y else x).val t) ∉ imageFrozenSet edge hR a U :=
    Centres.finalChord_not_mem_imageFrozenSet G φ edge hR hU Q s p _ t
  have hHit := Centres.exists_imageVisit G φ edge hR Q s p hVis v hv
  rw [← he] at hHit
  have hdom : MapsTo ι univ (sphereProductAmbientOpen D) := by
    rw [he]
    exact fun x _ ↦ sphereProductInclusion_mem_ambientOpen D x
  have hleft : LeftInverse (sphereProductNormalize D) ι := by
    rw [he]
    exact sphereProductNormalize_inclusion D
  exact exists_finalFrame_hilbertJointSection_at v C hσ (fun _ _ ↦ rfl) _ hCompat
    (sphereProductNormalize D) (sphereProductAmbientOpen D).isOpen (contMDiffOn_sphereProductNormalize D)
    hdom hleft (Q.baseCoefficient (imageIndex edge s)) hSmooth₀ (Q.support (imageIndex edge s))
    (Q.cutoff (imageIndex edge s)) (Q.cutoff_smooth (imageIndex edge s)) (Q.radius_pos (imageIndex edge s))
    (fun b ↦ Q.data b (imageIndex edge s)) p hBH (Q.jointSmooth (imageIndex edge s)) hCoeff
    (Centres.isCompact_imageFrozenSet edge hR a U) hOff hFix hEnd hFred hv hHit one_pos

end JainFirst.Unconditional.CylindricalEndData.ImageEnd
