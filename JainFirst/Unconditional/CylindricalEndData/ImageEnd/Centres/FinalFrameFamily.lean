module

public import JainFirst.Pairwise.HamiltonianImageStripData
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructureFamily
public import TauCeti.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import all JainFirst.Pairwise.HamiltonianImageStripData
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructureFamily

/-!
# Package JC (a): the final frame of a family with one Hamiltonian (agent `ijc`)

Generic in the compact boundaryless symplectic manifold. For a family `B a` of strip data with the Hamiltonian of a
datum `A`, the final-frame data `chordFinalFrameData (B a)` all use the flow of `A`:

* `finalFrame_chordFlow_eq` — the chord flow depends only on the Hamiltonian (generic copy of
  `CylindricalEndData.chordFlow_eq_of_hamiltonian`, `FirstLemmas.lean:42`);
* `chordFinalFrameTransport_apply_of_hamiltonian`, `chordFinalFrameTransport_symm_apply_of_hamiltonian` — the
  final-frame transports of `B a` and of `A` agree;
* `finalFrame_tangentEndomorphism` — the conjugation identity
  `(chordFinalFrameData B).J (t, x) = T⁻¹ ∘ B.J (t, chordFlow A 1 t x) ∘ T`, `T = chordFinalFrameTransport A x t`;
* `jointStripComplexSmooth_finalFrame` — **joint smoothness of the final-frame family** (survey `PLAN.md` §4 JC (a)):
  the parameterized copy of `contMDiff_chordFinalFrameStructureAction` (`HamiltonianImageStripData.lean:73`).
-/

@[expose] public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres

open JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- The chord flow depends only on the Hamiltonian. -/
theorem finalFrame_chordFlow_eq {A B : StripData form} (hH : A.hamiltonian = B.hamiltonian) :
    chordFlow A = chordFlow B := by
  funext s t x
  unfold chordFlow chordVectorField
  rw [hH]

/-- The final-frame transports of two data with the same Hamiltonian agree. -/
theorem chordFinalFrameTransport_apply_of_hamiltonian (hform : form.IsNondegenerate)
    {A B : StripData form} (hH : B.hamiltonian = A.hamiltonian) (x : M) (t : ℝ) (v : E) :
    (chordFinalFrameTransport B hform x t v : E) = chordFinalFrameTransport A hform x t v := by
  rw [chordFinalFrameTransport_apply, chordFinalFrameTransport_apply, finalFrame_chordFlow_eq hH]

/-- The inverse final-frame transports of two data with the same Hamiltonian agree. -/
theorem chordFinalFrameTransport_symm_apply_of_hamiltonian (hform : form.IsNondegenerate)
    {A B : StripData form} (hH : B.hamiltonian = A.hamiltonian) (x : M) (t : ℝ) (v : E) :
    ((chordFinalFrameTransport B hform x t).symm v : E) =
      (chordFinalFrameTransport A hform x t).symm v := by
  rw [chordFinalFrameTransport_symm_apply, chordFinalFrameTransport_symm_apply, finalFrame_chordFlow_eq hH]

variable [I.Boundaryless]

/-- **The conjugation identity.** The final-frame structure of `B` at `(t, x)` is the structure of `B` at the
physical point `(t, chordFlow A 1 t x)` conjugated by the final-frame transport of `A`. -/
theorem finalFrame_tangentEndomorphism (hω : form.IsSymplectic) {A B : StripData form}
    (hH : B.hamiltonian = A.hamiltonian) (q : ℝ × M) (v : E) :
    ((chordFinalFrameData B hω).complexStructure.tangentEndomorphism q v : E) =
      (chordFinalFrameTransport A hω.isNondegenerate q.2 q.1).symm
        (B.complexStructure.tangentEndomorphism (q.1, chordFlow A 1 q.1 q.2)
          (chordFinalFrameTransport A hω.isNondegenerate q.2 q.1 v)) := by
  change (chordFinalFrameFamily B hω.isNondegenerate).tangentEndomorphism (q.1, q.2) v = _
  rw [chordFinalFrameFamily_apply]
  change ((chordFinalFrameTransport B hω.isNondegenerate q.2 q.1).symm
    (B.complexStructure.tangentEndomorphism (q.1, chordFlow B 1 q.1 q.2)
      (chordFinalFrameTransport B hω.isNondegenerate q.2 q.1 v)) : E) = _
  rw [chordFinalFrameTransport_symm_apply_of_hamiltonian hω.isNondegenerate hH,
    chordFinalFrameTransport_apply_of_hamiltonian hω.isNondegenerate hH,
    finalFrame_chordFlow_eq hH]

/-- **Package JC (a): joint smoothness of the final-frame family.** If the structures of a normed-parameter family
`B a` with the Hamiltonian of `A` are jointly smooth, so are the structures of their final-frame data. -/
theorem jointStripComplexSmooth_finalFrame (hω : form.IsSymplectic) {Λ : Type} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] (A : StripData form) (B : Λ → StripData form)
    (hBH : ∀ a, (B a).hamiltonian = A.hamiltonian)
    (hBs : JointStripComplexSmooth (fun a ↦ (B a).complexStructure)) :
    JointStripComplexSmooth (fun a ↦ (chordFinalFrameData (B a) hω).complexStructure) := by
  let hform := hω.isNondegenerate
  unfold JointStripComplexSmooth at hBs ⊢
  have hfor : ContMDiff (𝓘(ℝ).prod I) I ∞ (uncurry (chordFlow A 1)) :=
    (chordFlow_contMDiff A hform).comp
      (((contMDiff_const (c := (1 : ℝ))).prodMk contMDiff_fst).prodMk contMDiff_snd)
  have hrev : ContMDiff (𝓘(ℝ).prod I) I ∞ (uncurry (fun t ↦ chordFlow A t 1)) :=
    (chordFlow_contMDiff A hform).comp
      ((contMDiff_fst.prodMk (contMDiff_const (c := (1 : ℝ)))).prodMk contMDiff_snd)
  let q (p : (Λ × ℝ) × TangentBundle I M) : M := chordFlow A 1 p.1.2 p.2.proj
  let vf (p : (Λ × ℝ) × TangentBundle I M) : TangentSpace I (q p) :=
    chordFinalFrameTransport A hform p.2.proj p.1.2 p.2.2
  have htime : ContMDiff ((𝓘(ℝ, Λ).prod 𝓘(ℝ)).prod I.tangent) 𝓘(ℝ) ∞
      (fun p : (Λ × ℝ) × TangentBundle I M ↦ p.1.2) :=
    contMDiff_snd.comp contMDiff_fst
  have hq : ContMDiff ((𝓘(ℝ, Λ).prod 𝓘(ℝ)).prod I.tangent) I ∞ q :=
    hfor.comp (htime.prodMk ((contMDiff_proj (TangentSpace I : M → Type)).comp contMDiff_snd))
  have hvf : ContMDiff ((𝓘(ℝ, Λ).prod 𝓘(ℝ)).prod I.tangent) I.tangent ∞
      (fun p ↦ (⟨q p, vf p⟩ : TangentBundle I M)) := by
    refine ((hfor.contMDiff_tangentMap_family (n := ∞) (by simp)).comp
      (htime.prodMk contMDiff_snd)).congr ?_
    intro p
    change (⟨q p, chordFinalFrameTransport A hform p.2.proj p.1.2 p.2.2⟩ :
      TangentBundle I M) = ⟨q p, mfderiv I I (chordFlow A 1 p.1.2) p.2.proj p.2.2⟩
    rw [chordFinalFrameTransport_apply]
  let middle (p : (Λ × ℝ) × TangentBundle I M) : TangentSpace I (q p) :=
    (B p.1.1).complexStructure.tangentEndomorphism (p.1.2, q p) (vf p)
  have hm : ContMDiff ((𝓘(ℝ, Λ).prod 𝓘(ℝ)).prod I.tangent) I.tangent ∞
      (fun p ↦ (⟨q p, middle p⟩ : TangentBundle I M)) :=
    (hBs.comp ((contMDiff_fst.comp contMDiff_fst).prodMk (htime.prodMk hq))).clm_bundle_apply hvf
  have hAct : ContMDiff ((𝓘(ℝ, Λ).prod 𝓘(ℝ)).prod I.tangent) I.tangent ∞
      (fun p : (Λ × ℝ) × TangentBundle I M ↦ (⟨p.2.proj,
        (chordFinalFrameData (B p.1.1) hω).complexStructure.tangentEndomorphism (p.1.2, p.2.proj) p.2.2⟩ :
          TangentBundle I M)) := by
    apply ((hrev.contMDiff_tangentMap_family (n := ∞) (by simp)).comp
      (htime.prodMk hm)).congr
    intro p
    change (⟨p.2.proj, (chordFinalFrameData (B p.1.1) hω).complexStructure.tangentEndomorphism
        (p.1.2, p.2.proj) p.2.2⟩ : TangentBundle I M) =
      ⟨chordFlow A p.1.2 1 (q p), mfderiv I I (chordFlow A p.1.2 1) (q p) (middle p)⟩
    apply congrArg₂ (fun (x : M) (v : E) ↦ (⟨x, v⟩ : TangentBundle I M))
    · exact ((chordFlow_trans A hform 1 p.1.2 1 p.2.proj).trans (chordFlow_self A 1 p.2.proj)).symm
    · rw [finalFrame_tangentEndomorphism hω (hBH p.1.1) (p.1.2, p.2.proj) p.2.2,
        chordFinalFrameTransport_symm_apply]
  have hF : ContMDiff ((𝓘(ℝ, Λ).prod 𝓘(ℝ)).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y : (Λ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) y.2
        ((chordFinalFrameData (B y.1.1) hω).complexStructure.tangentEndomorphism (y.1.2, y.2))) := by
    intro y
    exact (contMDiffAt_hom_bundle_prod_iff
      (fun y : (Λ × ℝ) × M ↦ (chordFinalFrameData (B y.1.1) hω).complexStructure.tangentEndomorphism
        (y.1.2, y.2)) y).2 fun v ↦ hAct (y.1, ⟨y.2, v⟩)
  have hg : ContMDiff (𝓘(ℝ, Λ).prod (𝓘(ℝ).prod I)) ((𝓘(ℝ, Λ).prod 𝓘(ℝ)).prod I) ∞
      (fun y : Λ × (ℝ × M) ↦ ((y.1, y.2.1), y.2.2)) :=
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk (contMDiff_snd.comp contMDiff_snd)
  exact hF.comp hg

end JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres
