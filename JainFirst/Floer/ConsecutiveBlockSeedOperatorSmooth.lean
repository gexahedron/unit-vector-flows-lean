module

public import JainFirst.Floer.ConsecutiveBlockSeedFamilyAction
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyAction
import all JainFirst.Floer.ConsecutiveBlockSeedSmooth
import all JainFirst.Floer.ConsecutiveBlockCoreCalculus
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport

/-! Joint operator-norm smoothness of the parameter derivative in a moving physical slot. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

private theorem sourcePartialMap_contDiffAt {g : B × ℂ → ℂ} {p : B × ℂ}
    (hg : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (fun q : B × ℂ ↦ fderiv ℝ (fun y ↦ g (q.1,y)) q.2) p := by
  let read (q : (B × ℂ) × ℂ) : B × ℂ := (q.1.1,q.2)
  let G (q : B × ℂ) (x : ℂ) := g (q.1,x)
  have hRead : ContDiff ℝ ∞ read := (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have hG : ContDiffAt ℝ ∞ G.uncurry (p,p.2) := ContDiffAt.comp (p,p.2) (g := g) (f := read) hg hRead.contDiffAt
  exact ContDiffAt.fderiv (f := G) (g := Prod.snd) hG contDiffAt_snd (by simp)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] {n : ℕ}

set_option maxHeartbeats 2600000 in
/-- The genuine scalar coefficient operator is smooth in operator norm even when the source
point, ordered domain and physical tangent direction all move. -/
theorem blockSeedFamilyParameterCLM_moving_smooth
    (κ : ℕ → ℂ → M → A →L[ℝ] (ℂ →L[ℝ] ℝ))
    (hκ : ∀ r, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ,A →L[ℝ] (ℂ →L[ℝ] ℝ)) ∞
      (fun p : ℂ × M ↦ κ r p.1 p.2))
    {d : B → PolygonDomain n} {U : Set B} (hU : IsOpen U)
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U)
    {v : B × ℂ → ℂ} (hv : ContDiffOn ℝ ∞ v {p | p.1 ∈ U ∧ p.2 ∈ (d p.1).surface}) :
    ContMDiffOn (𝓘(ℝ,B).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ,A →L[ℝ] ℝ) ∞
      (fun p : B × ℂ × M ↦ blockSeedFamilyParameterCLM κ (d p.1) p.2.1 p.2.2 (v (p.1,p.2.1)))
      {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).surface} := by
  let S : Set (B × ℂ) := {p | p.1 ∈ U ∧ p.2 ∈ (d p.1).surface}
  let T : Set (B × ℂ × M) := {p | (p.1,p.2.1) ∈ S}
  let Q := 𝓘(ℝ,B).prod (𝓘(ℝ,ℂ).prod I)
  let pr (p : B × ℂ × M) := (p.1,p.2.1)
  let read (p : B × ℂ) := (finiteCoordinate (d p.1),outputHalfPlaneCoordinate (d p.1) p.2)
  have hPr : ContMDiff Q 𝓘(ℝ,B × ℂ) ∞ pr :=
    contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)
  have hMap : MapsTo pr T S := fun _ h ↦ h
  have hRead (p : B × ℂ) (hp : p ∈ S) : ContDiffAt ℝ ∞ read p := by
    have hAngle := ((hd p.1 hp.1).contDiffAt (hU.mem_nhds hp.1)).comp p contDiffAt_fst
    exact (contDiffAt_pi.mpr fun i ↦ contDiffAt_finiteCoordinate (d := d ∘ Prod.fst) hAngle i).prodMk
      (contDiffAt_outputHalfPlaneCoordinate (d := d ∘ Prod.fst) hAngle contDiffAt_snd hp.2)
  have hFree : ContDiffOn ℝ ∞ (fun p : B × ℂ ↦ blockFreeWeight (read p).1 (read p).2) S := by
    intro p hp
    exact ((blockFreeWeight_contDiffAt (p := read p) (coordinate_strictMono (d p.1))
      (fun i ↦ outputHalfPlaneCoordinate_ne_mark (d p.1) hp.2 i)).comp p (hRead p hp)).contDiffWithinAt
  simp only [blockSeedFamilyParameterCLM,seedParameterCLM]
  apply contMDiffOn_finsetSum
  intro r hr
  apply (hFree.contMDiffOn.comp hPr.contMDiffOn hMap).smul
  apply contMDiffOn_finsetSum
  intro C _
  let g (p : B × ℂ) := blockCoreDomainCoordinate (d p.1) C p.2
  have hg (p : B × ℂ) (hp : p ∈ S) : ContDiffAt ℝ ∞ g p :=
    (blockCoreCoordinate_contDiffAt C (p := read p) (coordinate_strictMono (d p.1))).comp p (hRead p hp)
  have hW : ContDiffOn ℝ ∞ (fun p : B × ℂ ↦ blockSeedSelector r (read p).1 C *
      blockExteriorWeight (read p).1 C (read p).2 * blockCoreBump (g p)) S := by
    intro p hp
    have hX : ContDiffAt ℝ ∞ (fun p : B × ℂ ↦ (read p).1) p := contDiffAt_fst.comp p (hRead p hp)
    have hS₁ := (blockSeedSelector_contDiffAt_of_strictMono r (Finset.mem_Icc.mp hr).1 C
      (x := (read p).1) (coordinate_strictMono (d p.1))).comp p hX
    have hS₂ := (blockExteriorWeight_contDiffAt C (p := read p) (coordinate_strictMono (d p.1))).comp p (hRead p hp)
    exact ((hS₁.mul hS₂).mul (blockCoreBump_contDiff.contDiffAt.comp p (hg p hp))).contDiffWithinAt
  let gSlot (p : B × ℂ) := fderiv ℝ (fun w ↦ g (p.1,w)) p.2 (v p)
  have hDg : ContDiffOn ℝ ∞ (fun p : B × ℂ ↦ fderiv ℝ (fun w ↦ g (p.1,w)) p.2) S :=
    fun p hp ↦ (sourcePartialMap_contDiffAt (hg p hp)).contDiffWithinAt
  have hSlot : ContDiffOn ℝ ∞ gSlot S := hDg.clm_apply hv
  let ev : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  have hBasis (w : ℂ) : w.re • (1 : ℂ) + w.im • Complex.I = w := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hForm (w : ℂ) : ev w = w.re • ev 1 + w.im • ev Complex.I := by
    ext f
    change f w = (w.re • ev 1 + w.im • ev Complex.I) f
    conv_lhs => rw [← hBasis w]
    simp only [map_add,map_smul,add_apply,smul_apply,ev,ContinuousLinearMap.apply_apply]
  have hR₀ : ContDiff ℝ ∞ (fun w : ℂ ↦ w.re) := Complex.reCLM.contDiff
  have hI₀ : ContDiff ℝ ∞ (fun w : ℂ ↦ w.im) := Complex.imCLM.contDiff
  have hR₁ : ContDiffOn ℝ ∞ (fun p : B × ℂ ↦ (gSlot p).re) S := hR₀.comp_contDiffOn hSlot
  have hI₁ : ContDiffOn ℝ ∞ (fun p : B × ℂ ↦ (gSlot p).im) S := hI₀.comp_contDiffOn hSlot
  have hR : ContMDiffOn Q 𝓘(ℝ) ∞ (fun p : B × ℂ × M ↦ (gSlot (pr p)).re) T :=
    hR₁.contMDiffOn.comp hPr.contMDiffOn hMap
  have hI : ContMDiffOn Q 𝓘(ℝ) ∞ (fun p : B × ℂ × M ↦ (gSlot (pr p)).im) T :=
    hI₁.contMDiffOn.comp hPr.contMDiffOn hMap
  let t (p : B × ℂ × M) := (g (pr p),p.2.2)
  have h₂ : ContMDiff Q I ∞ (fun p : B × ℂ × M ↦ p.2.2) := contMDiff_snd.comp contMDiff_snd
  have hT : ContMDiffOn Q (𝓘(ℝ,ℂ).prod I) ∞ t T := by
    have hg' : ContDiffOn ℝ ∞ g S := fun p hp ↦ (hg p hp).contDiffWithinAt
    exact (hg'.contMDiffOn.comp hPr.contMDiffOn hMap).prodMk h₂.contMDiffOn
  have hK : ContMDiffOn Q 𝓘(ℝ,A →L[ℝ] (ℂ →L[ℝ] ℝ)) ∞ (fun p : B × ℂ × M ↦ κ r (t p).1 (t p).2) T :=
    (hκ r).comp_contMDiffOn hT
  have hConst (w : ℂ) : ContMDiffOn Q 𝓘(ℝ,(ℂ →L[ℝ] ℝ) →L[ℝ] ℝ) ∞
      (fun _ : B × ℂ × M ↦ ev w) T := contMDiffOn_const
  have hEval : ContMDiffOn Q 𝓘(ℝ,A →L[ℝ] ℝ) ∞
      (fun p : B × ℂ × M ↦ (ev (gSlot (pr p))).comp (κ r (t p).1 (t p).2)) T := by
    refine ((hR.smul ((hConst 1).clm_comp hK)).add (hI.smul ((hConst Complex.I).clm_comp hK))).congr ?_
    intro p _
    let F := κ r (t p).1 (t p).2
    let u := gSlot (pr p)
    change (ev u).comp F = u.re • (ev 1).comp F + u.im • (ev Complex.I).comp F
    ext a
    simpa only [ContinuousLinearMap.comp_apply,add_apply,smul_apply] using
      congrArg (fun Q : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ ↦ Q (F a)) (hForm u)
  exact (hW.contMDiffOn.comp hPr.contMDiffOn hMap).smul hEval

/-- Pull the operator back to the actual reference disc through its jointly smooth source
transport, with the tangent direction expressed in reference coordinates. -/
theorem harmonicBlockSeedFamilyParameterCLM_reference_smooth
    (hn : 2 ≤ n) (d₀ : NormalizedDomain n)
    (κ : ℕ → ℂ → M → A →L[ℝ] (ℂ →L[ℝ] ℝ))
    (hκ : ∀ r, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ,A →L[ℝ] (ℂ →L[ℝ] ℝ)) ∞
      (fun p : ℂ × M ↦ κ r p.1 p.2))
    (v : (Fin (n-2) → ℝ) × ℂ → ℂ)
    (hv : ContDiffOn ℝ ∞ v ((harmonicNormalizedSource hn d₀).transportParameters ×ˢ d₀.val.surface)) :
    let G := harmonicNormalizedSource hn d₀
    let B := Fin (n-2) → ℝ
    ContMDiffOn (𝓘(ℝ,B).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ,A →L[ℝ] ℝ) ∞
      (fun p : B × ℂ × M ↦ blockSeedFamilyParameterCLM κ (G.domain p.1)
        (G.discTransport p.1 p.2.1) p.2.2 (v (p.1,p.2.1)))
      (G.transportParameters ×ˢ d₀.val.surface ×ˢ univ) := by
  intro G B₀
  have hRef : G.reference = d₀.val := rfl
  let S := G.transportParameters ×ˢ d₀.val.surface
  let T : Set (B₀ × ℂ) := {q | q.1 ∈ G.transportParameters ∧ q.2 ∈ (G.domain q.1).surface}
  let U := G.transportParameters ×ˢ d₀.val.surface ×ˢ (univ : Set M)
  let W : Set (B₀ × ℂ × M) := {q | (q.1,q.2.1) ∈ T}
  let F := 𝓘(ℝ,B₀).prod (𝓘(ℝ,ℂ).prod I)
  let σ (q : B₀ × ℂ) := (q.1,G.discTransportInverse q.1 q.2)
  have hσ : ContDiffOn ℝ ∞ σ T := by
    intro q hq
    exact (contDiffAt_fst.prodMk (harmonicNormalizedSource_inverse_contDiffAt hn d₀ hq.1 hq.2)).contDiffWithinAt
  have hσS : MapsTo σ T S := by
    intro q hq
    refine ⟨hq.1,?_⟩
    change G.discTransportInverse q.1 q.2 ∈ d₀.val.surface
    rw [← hRef]
    exact G.discTransportInverse_mapsTo hq.1 hq.2
  have hw := hv.comp hσ hσS
  let τ (q : B₀ × ℂ × M) : B₀ × ℂ × M := (q.1,G.discTransport q.1 q.2.1,q.2.2)
  have hτ : ContMDiffOn F F ∞ τ U := by
    let q₂ (q : B₀ × ℂ × M) := (q.1,q.2.1)
    have h₂ : ContMDiff F 𝓘(ℝ,B₀ × ℂ) ∞ q₂ :=
      contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)
    have hTarget : ContMDiff F I ∞ (fun q : B₀ × ℂ × M ↦ q.2.2) := contMDiff_snd.comp contMDiff_snd
    have hDiffer : ContMDiffOn F 𝓘(ℝ,ℂ) ∞ (fun q : B₀ × ℂ × M ↦ G.discTransport q.1 q.2.1) U := by
      intro q hq
      exact (((harmonicNormalizedSource_transport_contDiffAt hn d₀ q.1 hq.2.1).contMDiffAt).comp q
        h₂.contMDiffAt).contMDiffWithinAt
    exact contMDiffOn_fst.prodMk (hDiffer.prodMk hTarget.contMDiffOn)
  have hτW : MapsTo τ U W := by
    intro q hq
    have hz : q.2.1 ∈ G.reference.surface := by simpa only [hRef] using hq.2.1
    exact ⟨hq.1,G.discTransport_mapsTo hq.1 hz⟩
  have hField := blockSeedFamilyParameterCLM_moving_smooth κ hκ
    (harmonicNormalizedSource_isOpen hn d₀) (harmonicNormalizedSource_angle_contDiff hn d₀).contDiffOn hw
  refine (hField.comp hτ hτW).congr ?_
  intro q hq
  change blockSeedFamilyParameterCLM κ (G.domain q.1) (G.discTransport q.1 q.2.1) q.2.2 (v (q.1,q.2.1)) =
    blockSeedFamilyParameterCLM κ (G.domain q.1) (G.discTransport q.1 q.2.1) q.2.2
      (v (q.1,G.discTransportInverse q.1 (G.discTransport q.1 q.2.1)))
  have hz : q.2.1 ∈ G.reference.surface := by simpa only [hRef] using hq.2.1
  rw [G.discTransportInverse_left hq.1 hz]

end JainFirst.NativeInterface.V2
