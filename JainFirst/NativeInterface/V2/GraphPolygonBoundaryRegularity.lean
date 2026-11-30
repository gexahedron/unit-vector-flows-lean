module

public import JainFirst.NativeInterface.V2.PolygonBoundaryStableSource
public import JainFirst.NativeInterface.V2.HarmonicPolygonChartFrame
public import JainFirst.NativeInterface.PolygonBoundaryFeatureNeighborhood
public import JainFirst.NativeInterface.PolygonValueTubeVertical
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonLocalTargetChart
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport
import all JainFirst.NativeInterface.PolygonValueTube

/-! Smoothness at an actual labelled side of the graph polygon, from the
closed weak equation on the original spatial tube. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 5600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E O H : Type} [Fintype E] [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  {n : ℕ} (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n + 1) → Option Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d₀.val u)
  {form : SmoothTwoForm (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {L : O → Set (Dart E → UnitSphere)} (P : O → O → StripData form)
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)) (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2) (X : Fin (n + 1) → O)
  {F : Fin (n + 1) → ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
  (T : PolygonValueTube (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    d₀.val (harmonicPolygonSobolevData d₀.val hn δ) F 4)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Target" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "B" => (Fin (n-2) → ℝ)
local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Src" => harmonicNormalizedSource hn d₀
local notation "Tube" => A.tube G φ labels
local notation "Wₐ" => PolygonW1p (Sₐ) d₀.val F 4
local notation "Geom" => blockFloerGeometry (L := L) P J hJ degree
local notation "Iₕ" => 𝓘(ℝ,H × H)
local notation "Half" Ω:max => Set.inter (Ω : Set ℂ) (Set.preimage Complex.im (Ici (0 : ℝ)))
local notation "EdgePart" U:max => Set.inter U (Set.preimage (Complex.im ∘ Prod.fst) (Ici (0 : ℝ)))

/-- The closed weak representative is smooth at a nonpunctured side using
the same tube and literal target chart. -/
theorem graphPolygon_weakValue_smoothAt_side
    (hTube : T.tube = (Tube)) (v : (Wₐ)) {p : B} (hp : p ∈ (Src).transportParameters)
    {J₀ : ℂ → Fibre → Fibre →L[ℝ] Fibre} {η : ℂ → Fibre → Fibre} {W₀ : Set (ℂ × Fibre)}
    (hW₀ : IsOpen W₀)
    {L₀ : Set Target}
    (ψ : PartialDiffeomorph Iₛ Iₕ Target (H × H) ∞)
    (Jedge : SmoothAlmostComplexStructure Iₛ Target)
    (hAdapted : IsAdaptedChart (Jedge.toContMDiff (⊤ : ℕ∞)) L₀ ψ.toOpenPartialHomeomorph)
    {i : Fin (n + 1)} {z₀ : ℂ}
    (hz₀ : z₀ ∈ ((Src).domain p).side i)
    (hψ₀ : T.map v ((Src).discTransportInverse p z₀) ∈ ψ.source)
    (hJ₀ : ContDiffOn ℝ ∞ (uncurry J₀) (W₀ ∩ (((Src).domain p).surface ×ˢ univ)))
    (hη : ContDiffOn ℝ ∞ (uncurry η) (W₀ ∩ (((Src).domain p).surface ×ˢ univ)))
    (hGraph : ∀ z ∈ ((Src).domain p).surface, (z,(T.valueAt v ∘ (Src).discTransportInverse p) z) ∈ W₀ ∧
      J₀ z ((T.valueAt v ∘ (Src).discTransportInverse p) z) *
        J₀ z ((T.valueAt v ∘ (Src).discTransportInverse p) z) = -1)
    (hWeak : IsWeakCauchyRiemannOn 4 ((Src).domain p).surface J₀ η (T.valueAt v ∘ (Src).discTransportInverse p))
    (hTrace : ∀ z ∈ ((Src).domain p).side i, T.map v ((Src).discTransportInverse p z) ∈ L₀)
    (hConst : ∀ z ∈ ((Src).domain p).side i,
      (((Geom).polygonData n X ((Src).domain p)).complexStructure z) = Jedge)
    (hFrame : ∀ z ∈ ((Src).domain p).surface,
      let w := (Src).discTransportInverse p z
      let x := T.valueAt v w
      let Q := (Geom).polygonData n X ((Src).domain p)
      ∃ L₁ : Fibre ≃L[ℝ] TangentSpace Iₛ ((Tube) (w,x)),
        L₁.toContinuousLinearMap = mfderiv 𝓘(ℝ,Fibre) Iₛ (fun y ↦ (Tube) (w,y)) x ∧
        J₀ z x = L₁.symm.toContinuousLinearMap.comp
          (((Q.complexStructure z).toEndomorphism ((Tube) (w,x))).comp L₁.toContinuousLinearMap)) :
    ContDiffWithinAt ℝ ∞ (T.valueAt v ∘ (Src).discTransportInverse p) ((Src).domain p).surface z₀ := by
  let d := (Src).domain p
  let τ := (Src).discTransport p
  let σ := (Src).discTransportInverse p
  let a := T.valueAt v ∘ σ
  let U := T.map v ∘ σ
  let Q := (Geom).polygonData n X d
  let Φ := fromOutputHalfPlane d
  have hpos : 1 ≤ n := (by decide : 1 ≤ 2).trans hn
  obtain ⟨r,N,hr,hΦr,hPole,hNmap,hEdge⟩ := exists_polygonBoundary_sourceHalfPlane_of_positive d hpos hz₀
  obtain ⟨R,hR,hRN⟩ := Metric.mem_nhds_iff.1 (N.isOpen.mem_nhds hr)
  let ρ := R/2
  have hρ : 0 < ρ := half_pos hR
  have hCloseN : closedBall (r : ℂ) ρ ⊆ N := (closedBall_subset_ball (half_lt_self hR)).trans hRN
  let Ω : Opens ℂ := ⟨ball (r : ℂ) ρ,isOpen_ball⟩
  have hrΩ : (r : ℂ) ∈ Ω := mem_ball_self hρ
  have hΩN : (Ω : Set ℂ) ⊆ N := ball_subset_closedBall.trans hCloseN
  have hΦ : ContDiffOn ℝ ∞ Φ Ω := fun z hz ↦
    (contDiffAt_fromOutputHalfPlane_of_positive d hpos (hPole z (hΩN hz))).contDiffWithinAt
  have hΦmap : MapsTo Φ (Half Ω) d.surface := fun z hz ↦ hNmap ⟨hΩN hz.1,hz.2⟩
  have hσmap : MapsTo σ d.surface d₀.val.surface := (Src).discTransportInverse_mapsTo hp
  have hσ : ContDiffOn ℝ ∞ σ d.surface := harmonicNormalizedSource_inverse_contDiffOn hn d₀ hp
  have hInv (z : ℂ) (hz : z ∈ d.surface) : τ (σ z) = z :=
    (harmonicNormalizedSource_transport_realized hn d₀ hp).2.2.1 hz
  let J₁ (z : ℂ) (x : Fibre) := J₀ (Φ z) x
  let η₁ (z : ℂ) (x : Fibre) := crDirectionChange (J₁ z x).toLinearMap (deriv Φ z) (η (Φ z) x)
  let b := a ∘ Φ
  have hCR : IsWeakCauchyRiemannOn 4 (Half Ω) J₁ η₁ b :=
    weakCauchyRiemannOn_comp_polygonBoundary_of_positive d hpos hWeak
      (fun z hz ↦ (hGraph z hz).2) N.isOpen hPole hCloseN hΦmap
  let χ := A.features ∘ σ ∘ Φ
  have hχ : ContDiffOn ℝ ∞ χ (Half Ω) := ((A.contDiffOn_features.comp hσ hσmap).comp
    (hΦ.mono inter_subset_left) hΦmap)
  let y₀ := (Tube) (σ (Φ r),b r)
  have hMap (z : ℂ) : U z = (Tube) (σ z,a z) := congrFun hTube (σ z,a z)
  have hy₀ : y₀ ∈ ψ.source := by
    have h : y₀ = U z₀ := by
      change (Tube) (σ (Φ r),a (Φ r)) = _
      rw [show Φ (r : ℂ) = z₀ from hΦr, ← hMap]
    rwa [h]
  have hrS := hΦmap (show (r : ℂ) ∈ Half Ω from ⟨hrΩ,by simp⟩)
  obtain ⟨L₁,hL₁,_⟩ := hFrame (Φ r) hrS
  obtain ⟨e,he,heA,he₀,heSmooth⟩ := exists_graphPolygonTargetChartInverse G φ labels A ψ hy₀ L₁ hL₁
  let g₀ := graphPolygonTargetChartRead G φ labels ψ (u 0)
  let O := graphPolygonTargetChartDomain G φ labels ψ (u 0)
  have hO : IsOpen O := isOpen_graphPolygonTargetChartDomain G φ labels ψ (u 0)
  have hg₀ : ContDiffOn ℝ ∞ g₀ O := contDiffOn_graphPolygonTargetChartRead G φ labels ψ (u 0)
  let f (q : ℂ × Fibre) := (Φ q.1,q.2)
  let V₀ : Set (ℂ × Fibre) := (Ω : Set ℂ) ×ˢ univ
  have hfMap : MapsTo (Prod.fst : ℂ × Fibre → ℂ) V₀ (Ω : Set ℂ) := fun _ h ↦ h.1
  have hf : ContDiffOn ℝ ∞ f V₀ := (hΦ.comp contDiffOn_fst hfMap).prodMk contDiffOn_snd
  let W₁ := V₀ ∩ f ⁻¹' W₀
  have hW₁ : IsOpen W₁ := hf.continuousOn.isOpen_inter_preimage (Ω.isOpen.prod isOpen_univ) hW₀
  let U₁ := (univ : Set ℂ) ×ˢ ψ.target
  have hU₁ : IsOpen U₁ := isOpen_univ.prod ψ.open_target
  have hrW₁ : ((r : ℂ),b r) ∈ W₁ := ⟨⟨hrΩ,mem_univ _⟩,(hGraph (Φ r) hrS).1⟩
  have hrU₁ : ((r : ℂ),g₀ (χ r,b r)) ∈ U₁ := by
    refine ⟨mem_univ _,?_⟩
    change g₀ (A.features (σ (Φ r)),b r) ∈ ψ.target
    rw [show g₀ (A.features (σ (Φ r)),b r) = ψ y₀ from
      graphPolygonTargetChartRead_eq G φ labels A ψ _ _]
    exact ψ.map_source hy₀
  obtain ⟨Ω',hr',hΩ',W,U',hW,hU',hWW,hUU,hg,hk,hgO,hBack,hNear⟩ :=
    exists_polygonBoundaryFeatureNeighborhood hrΩ hχ hO hg₀ e he₀ heSmooth hCR.continuousOn hW₁ hU₁
      he (graphPolygonTargetChartDomain_mem G φ labels A ψ hy₀) hrW₁ hrU₁
  let g (q : ℂ × Fibre) := g₀ (χ q.1,q.2)
  let k (q : ℂ × (H × H)) := (e.symm (χ q.1,q.2)).2
  let J' (z : ℂ) (x : H × H) :=
    harmonicPolygonChartStructure hn d₀ P X J hJ ψ ((p,σ (Φ z)),x)
  have hFMap : MapsTo f (EdgePart W) (W₀ ∩ (d.surface ×ˢ univ)) :=
    fun q hq ↦ ⟨(hWW hq.1).2,hΦmap ⟨(hWW hq.1).1.1,hq.2⟩,mem_univ _⟩
  have hfW : ContDiffOn ℝ ∞ f (EdgePart W) := hf.mono fun _ hq ↦ (hWW hq.1).1
  have hJL : ContDiffOn ℝ ∞ (uncurry J₁) (EdgePart W) := hJ₀.comp hfW hFMap
  have hEt : ContDiffOn ℝ ∞ (uncurry η₁) (EdgePart W) := by
    have hdd : ContDiffOn ℝ ∞ (deriv Φ) Ω :=
      contDiffOn_deriv_fromOutputHalfPlane_of_positive d hpos (fun z hz ↦ hPole z (hΩN hz))
    have hdw : ContDiffOn ℝ ∞ (fun z : ℂ × Fibre ↦ deriv Φ z.1) (EdgePart W) :=
      hdd.comp contDiffOn_fst (fun _ hq ↦ (hWW hq.1).1.1)
    refine ((((Complex.reCLM.contDiff.comp_contDiffOn hdw).smul
      (contDiffOn_const (c := ContinuousLinearMap.id ℝ Fibre))).sub
      ((Complex.imCLM.contDiff.comp_contDiffOn hdw).smul hJL)).clm_apply (hη.comp hfW hFMap)).congr ?_
    intro q _
    simp only [uncurry,η₁,crDirectionChange_apply,sub_apply]
    rfl
  have hJ'C : ContDiffOn ℝ ∞ (uncurry J') (EdgePart U') := by
    have hSMap (q : ℂ × (H × H)) (hq : q ∈ EdgePart U') : Φ q.1 ∈ d.surface := by
      have hB := hBack hq
      exact hΦmap ⟨(hWW hB.1).1.1,hq.2⟩
    have hF' : ContDiffOn ℝ ∞ (fun q : ℂ × (H × H) ↦ Φ q.1) (EdgePart U') :=
      hΦ.comp contDiffOn_fst (fun _ hq ↦ (hWW (hBack hq).1).1.1)
    exact (contDiffOn_harmonicPolygonChartStructure hn d₀ δ P X J hJ ψ).comp
      ((contDiffOn_const.prodMk (hσ.comp hF' hSMap)).prodMk contDiffOn_snd)
      (fun q hq ↦ ⟨harmonicBlockCoefficientGuard_of_surface hn d₀ δ hp (hσmap (hSMap q hq)),(hUU hq.1).2⟩)
  have hG (z : ℂ) : g (z,b z) = ψ (U (Φ z)) :=
    (graphPolygonTargetChartRead_eq G φ labels A ψ _ _).trans (congrArg ψ (hMap (Φ z)).symm)
  have hSrc (z : ℂ) (hz : z ∈ Half Ω') : U (Φ z) ∈ ψ.source := by
    have hq := hgO ⟨(hNear z hz).1,hz.2⟩
    change (A.features (σ (Φ z)), b z) ∈ O at hq
    have hq' : sphereProductNormalize D
      (graphPolygonTransportAmbient G φ labels (u 0) (A.features (σ (Φ z)),b z)) ∈ ψ.source := hq.2
    rw [congrFun (A.transportAmbient_eq_tube G φ labels (σ (Φ z))) (b z), Function.comp_apply,
      sphereProductNormalize_inclusion] at hq'
    exact (show U (Φ z) = (Tube) (σ (Φ z),b z) from hMap (Φ z)).symm ▸ hq'
  have hStd (s : ℝ) (hs : (s : ℂ) ∈ Ω') :
      J' s (g (s,b s)) = (-ContinuousLinearMap.snd ℝ H H).prod (ContinuousLinearMap.fst ℝ H H) := by
    have hsH : (s : ℂ) ∈ Half Ω' := ⟨hs,by simp⟩
    have hside := hEdge s (hΩN (hΩ' hs))
    change Φ (s : ℂ) ∈ d.side i at hside
    have hsS := d.side_subset_surface i hside
    have hsJ : harmonicBlockTransportedStructure hn d₀ P J hJ X (p,σ (Φ s)) = Jedge := by
      rw [harmonicBlockTransportedStructure_eq_native hn d₀ P J hJ degree X hp (hσmap hsS)]
      change Q.complexStructure (τ (σ (Φ s))) = Jedge
      rw [hInv _ hsS]
      exact hConst _ hside
    have ht : (ψ (U (Φ s))).2 = 0 := (hAdapted.isImage (hSrc _ hsH)).2 (hTrace _ hside)
    unfold J' harmonicPolygonChartStructure
    rw [hsJ,hG,← Jedge.toContMDiff_chartPushforward (⊤ : ℕ∞)]
    exact hAdapted.chartPushforward_of_snd_eq_zero _ (ψ.map_source (hSrc _ hsH)) ht
  have htrace (s : ℝ) (hs : (s : ℂ) ∈ Ω') : (g (s,b s)).2 = 0 := by
    have hsH : (s : ℂ) ∈ Half Ω' := ⟨hs,by simp⟩
    have hside := hEdge s (hΩN (hΩ' hs))
    rw [hG]
    exact (hAdapted.isImage (hSrc _ hsH)).2 (hTrace _ hside)
  have hInt (z : ℂ) (hz : z ∈ interior (Half Ω')) (t : Fibre) :
      J' z (g (z,b z)) (fderiv ℝ g (z,b z) (0,t)) =
        fderiv ℝ g (z,b z) (0,J₁ z (b z) t) := by
    have hzH := interior_subset hz
    have hzS := hΦmap ⟨hΩ' hzH.1,hzH.2⟩
    have hy := hSrc z hzH
    have hy' : (Tube) (σ (Φ z),b z) ∈ ψ.source := (hMap (Φ z)) ▸ hy
    have hPos : 0 < z.im := by
      change z ∈ interior ((Ω' : Set ℂ) ∩ {s : ℂ | 0 ≤ s.im}) at hz
      rw [interior_inter_setOf_im_nonneg Ω'.isOpen] at hz
      exact hz.2
    have hWN : EdgePart W ∈ 𝓝 (z,b z) :=
      inter_mem (hW.mem_nhds (hNear z hzH).1)
        (mem_of_superset
          ((isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).mem_nhds hPos)
          (fun q hq ↦ (show 0 < q.1.im from hq).le))
    have hgd := ((hg _ ⟨(hNear z hzH).1,hzH.2⟩).contDiffAt hWN).differentiableAt (by simp)
    have hqO : (χ z,b z) ∈ O := hgO ⟨(hNear z hzH).1,hzH.2⟩
    have hg₀d := ((hg₀ _ hqO).contDiffAt (hO.mem_nhds hqO)).differentiableAt (by simp)
    have hd₁ := hasFDerivAt_fiberDerivative g (p := (z,b z)) hgd
    have hd₂ := hasFDerivAt_fiberDerivative g₀ (p := (χ z,b z)) hg₀d
    obtain ⟨L₂,hL₂,hJL₂⟩ := hFrame (Φ z) hzS
    let Y := (Tube) (σ (Φ z),b z)
    let M := mfderiv Iₛ Iₕ ψ Y
    have hD (c : Fibre) : fderiv ℝ g (z,b z) (0,c) = M (L₂ c) := by
      calc
        fderiv ℝ g (z,b z) (0,c) = fderiv ℝ g₀ (χ z,b z) (0,c) :=
          DFunLike.congr_fun (hd₁.unique (show HasFDerivAt (fun x ↦ g (z,x)) _ (b z) from hd₂)) c
        _ = M (L₂ c) := by
          have hL : L₂ c = mfderiv 𝓘(ℝ,Fibre) Iₛ (fun x ↦ (Tube) (σ (Φ z),x)) (b z) c :=
            DFunLike.congr_fun hL₂ c
          rw [hL]
          exact fderiv_graphPolygonTargetChartRead_vertical G φ labels A ψ hy' c
    have hGT : g (z,b z) = ψ Y := graphPolygonTargetChartRead_eq G φ labels A ψ _ _
    have hnJ := harmonicPolygonChartStructure_intertwines hn d₀ P X J hJ degree ψ hp
      (hσmap hzS) hy' (L₂ t)
    change J' z (ψ Y) (M (L₂ t)) = M ((Q.complexStructure (τ (σ (Φ z)))).toEndomorphism Y (L₂ t)) at hnJ
    rw [hInv _ hzS] at hnJ
    have hj : L₂ (J₁ z (b z) t) = (Q.complexStructure (Φ z)).toEndomorphism Y (L₂ t) := by
      have hJt : J₁ z (b z) t =
          L₂.symm ((Q.complexStructure (Φ z)).toEndomorphism Y (L₂ t)) := DFunLike.congr_fun hJL₂ t
      rw [hJt]
      exact L₂.apply_symm_apply _
    rw [hD,hD,hGT,hnJ,hj]
  have hJ2 (z : ℂ) (hz : z ∈ Half Ω') :
      J' z (g (z,b z)) * J' z (g (z,b z)) = -1 :=
    harmonicPolygonChartStructure_square hn d₀ P X J hJ ψ _ (hUU (hNear z hz).2.1).2
  have hWeak' : IsWeakCauchyRiemannOn 4 (Half Ω') J₁ η₁ b :=
    hCR.mono (fun _ hz ↦ ⟨hΩ' hz.1,hz.2⟩)
  have hu := (contDiffOn_of_polygonBoundaryGraphChange hWeak' hW hU' hg hk hEt hJ'C hBack
    (fun z hz ↦ (hNear z hz).1) (fun z hz ↦ (hNear z hz).2.1) (fun z hz ↦ (hNear z hz).2.2)
    hJ2 hInt htrace hStd).2
  exact contDiffWithinAt_of_fromOutputHalfPlane d (d.side_subset_surface i hz₀) hΦr hr' hu

end JainFirst.NativeInterface.V2
