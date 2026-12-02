module

public import JainFirst.Unconditional.Extraction.SmallEnergy.ComponentChartData
public import JainFirst.Unconditional.Extraction.SmallEnergy.ComponentWindows
public import JainFirst.Unconditional.Extraction.SmallEnergy.NativeBoundaryData
public import JainFirst.Unconditional.Extraction.SmallEnergy.SelectedLabels
import all JainFirst.Floer.V4.Coherence
import JainFirst.NativeInterface.V2.PolygonBoundaryStableSource

/-!
# Small energy on the actual boundary window of a selected component

A compact buffer around the half-window stays in the moving punctured surface
and puts the real edge in one moving side with the prescribed label. The
boundary estimate then uses the actual reparametrized polygon and its energy
on the image of the positive half of the relative ball.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.SmallEnergy

open Floer
open JainFirst.Unconditional.Polygon (selectedGeometry selectedGeometry_perturbationCoherence)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "Point" => (ℝ × ℝ)
local notation "posHalf" => Set.preimage (Prod.snd : Point → ℝ) (Set.Ioi (0 : ℝ))
local notation "realEdge" => Set.preimage (Prod.snd : Point → ℝ) (Set.singleton (0 : ℝ))

section Selected

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (χ : ∀ v, Fin 3 ≃ G.Incident v) (a : V5.Native.HamiltonianSeedParameters)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (X : Fin (n + 2) → Option V2.Label) (Y : Fin (m + 2) → Option V2.Label)
    (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (m + 1))
    (φ : ℕ → DiscAutomorphism) {π : Fin (n + 2) → Fin (m + 2)}
    (hLimit : V4.ComponentLimit X Y ds d φ π) (i : Fin (m + 2)) (g : ℂ → ℂ)

local notation "Dt" => Dart E
local notation "Mₛ" => (Dt → UnitSphere)
local notation "Iₛ" => sphereProductModel Dt
local notation "Fₛ" => sphereProductForm Dt
local notation "Dₛ" => selectedGeometry G χ a
local notation "Lₛ" => V2.decoratedLabels G
local notation "J₀" => V4.potentialProductStructure Dt
local notation "P" k:max => FloerGeometry.polygonData (Dₛ) (n + 1) X (ds k)
local notation "Q" => FloerGeometry.polygonData (Dₛ) (m + 1) Y d
local notation "gφ" k:max => (componentGaugeExtension (φ k) ∘ g)

include hn hm hLimit in
/-- The selected perturbation data give a common small-energy bound for all native polygons
on the moving domains sufficiently far along a stable component limit. -/
theorem selectedComponent_smallEnergy_boundary
    {U W B : Set Point} (hU : IsOpen U) (hW : IsCompact W) (hWU : W ⊆ U ∩ upperHalf)
    (hB : IsCompact B) (hUB : U ∩ upperHalf ⊆ B)
    (hg : ∀ q ∈ B, ContDiffAt ℝ ∞ g (equivRealProdCLM.symm q))
    (hhol : ∀ q ∈ U ∩ posHalf, DifferentiableAt ℂ g (equivRealProdCLM.symm q))
    (hMapB : MapsTo (toReal g) B d.surface)
    (hMapPos : MapsTo (toReal g) (U ∩ posHalf) openDisc)
    (hEdgeB : MapsTo (toReal g) (B ∩ realEdge) (d.side i))
    (hinj : InjOn (toReal g) (U ∩ upperHalf)) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ k in atTop,
      ∀ ⦃chord : Fin (n + 2) → C(ChordInterval, Mₛ)⦄
        (u : Polygon (P k) (Lₛ ∘ FloerGeometry.sideLabels X) chord)
        ⦃q : Point⦄ ⦃r : ℝ⦄, 0 < r → q ∈ upperHalf → ball q r ∩ upperHalf ⊆ W →
        let energy := ∫ z in toReal (gφ k) '' (ball q r ∩ {y : Point | 0 < y.2}),
          (P k).energyDensity u.toFun z
        r ^ 2 + energy < δ →
        r ^ 2 * ‖fderivWithin ℝ (V4.sphereProductInclusion Dt ∘ nativeChartMap u (gφ k))
          upperHalf q‖ ^ 2 ≤ C * (r ^ 2 + energy) ∧
        r ^ 2 * floerEnergyDensityWithin Fₛ
          (nativeChartHamiltonian (P k) (gφ k) stdComplexLineReal)
          (nativeChartHamiltonian (P k) (gφ k) stdComplexLineImag)
          (nativeChartMap u (gφ k)) upperHalf q ≤ C * (r ^ 2 + energy) := by
  have hgc : ContinuousOn (toReal g) B := by
    intro q hq
    have h := (hg q hq).comp q equivRealProdCLM.symm.contDiff.contDiffAt
    exact h.continuousAt.continuousWithinAt
  have hBEdge : IsCompact (B ∩ realEdge) :=
    hB.inter_right (isClosed_eq continuous_snd continuous_const)
  have heSurface := componentLimit_eventually_mapsTo_surface hLimit
    (hB.image_of_continuousOn hgc) (image_subset_iff.mpr hMapB)
  have heSide := componentLimit_eventually_mapsTo_labelledSide hLimit i
    (hBEdge.image_of_continuousOn (hgc.mono inter_subset_left))
    (image_subset_iff.mpr hEdgeB)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (heSurface.and heSide)
  have hMap : MapsTo (toReal g) (U ∩ upperHalf) d.surface := hMapB.mono_left hUB
  have hEdge : ∀ q ∈ U, q.2 = 0 → toReal g q ∈ d.side i :=
    fun q hq hq0 ↦ hEdgeB ⟨hUB ⟨hq, hq0.ge⟩, hq0⟩
  have hExt (k : ℕ) {q : Point} (hq : q ∈ U ∩ upperHalf) :
      toReal (gφ k) q = (φ k).toFun (toReal g q) :=
    componentGaugeExtension_eqOn (φ k) (hMap hq).1
  have hSmooth (k : ℕ) (q : Point) (hq : q ∈ U ∩ upperHalf) :
      ContDiffAt ℝ ∞ (gφ k) (equivRealProdCLM.symm q) :=
    (componentGaugeExtension_contDiffAt (φ k) (hMap hq).1).comp
      (equivRealProdCLM.symm q) (hg q (hUB hq))
  have hMove (k : ℕ) (hk : N ≤ k) :
      MapsTo ((φ k).toFun ∘ g ∘ equivRealProdCLM.symm) (U ∩ upperHalf) (ds k).surface :=
    fun q hq ↦ (hN k hk).1 (mem_image_of_mem (toReal g) (hUB hq))
  have hMoved (k : ℕ) (hk : N ≤ k) :
      MapsTo (toReal (gφ k)) (U ∩ upperHalf) (ds k).surface := by
    intro q hq
    rw [hExt k hq]
    exact hMove k hk hq
  have hSide (k : ℕ) (hk : N ≤ k) :
      ∃ j, (∀ q ∈ U, q.2 = 0 → toReal (gφ k) q ∈ (ds k).side j) ∧
        FloerGeometry.sideLabels X j = FloerGeometry.sideLabels Y i := by
    obtain ⟨j, hj, hjLabel⟩ := (hN k hk).2
    refine ⟨j, ?_, hjLabel⟩
    intro q hq hq0
    rw [hExt k ⟨hq, hq0.ge⟩]
    exact hj (mem_image_of_mem (toReal g) (show q ∈ B ∩ realEdge from
      ⟨hUB ⟨hq, hq0.ge⟩, hq0⟩))
  have hPos (k : ℕ) : MapsTo (toReal (gφ k)) (U ∩ posHalf) openDisc := by
    intro q hq
    rw [hExt k ⟨hq.1, hq.2.le⟩]
    exact (φ k).interior (hMapPos hq)
  have hHol (k : ℕ) (q : Point) (hq : q ∈ U ∩ posHalf) :
      DifferentiableAt ℂ (gφ k) (equivRealProdCLM.symm q) :=
    (componentGaugeExtension_differentiableAt (φ k) (hMapPos hq)).comp
      (equivRealProdCLM.symm q) (hhol q hq)
  have hInj (k : ℕ) : InjOn (toReal (gφ k)) (U ∩ upperHalf) := by
    intro q hq w hw he
    rw [hExt k hq, hExt k hw] at he
    exact hinj hq hw ((φ k).inverse.1.injOn (hMap hq).1 (hMap hw).1 he)
  let ds' (k : ℕ) := ds (k + N)
  let φ' (k : ℕ) := φ (k + N)
  have hLimit' : V4.ComponentLimit X Y ds' d φ' π := componentLimit_shift hLimit N
  let J := componentWindowStructure Dₛ X Y ds' d φ' g
  let Ks := componentWindowHamiltonian Dₛ X Y ds' d φ' g stdComplexLineReal
  let Kt := componentWindowHamiltonian Dₛ X Y ds' d φ' g stdComplexLineImag
  let hω := (sphereProductForm_isSymplectic Dt).isNondegenerate
  have hCons : V4.SeidelConsistency Dₛ :=
    (selectedGeometry_perturbationCoherence G χ a).2.2.2
  have hdata : HalfChartDataConvergeWithin Fₛ J Ks Kt U :=
    componentWindow_halfChartDataConvergeWithin Dₛ hω hCons hn hm X Y ds' d φ' hLimit' g
      hU (fun q hq ↦ hg q (hUB hq)) hMap (fun k ↦ hMove (k + N) (by omega))
  have hTame (p : OnePoint ℕ) (q : Point) (hq : q ∈ W) (x : Mₛ) :
      (hω.symplecticFormAt x).Tames (J p q x) := by
    induction p using OnePoint.rec with
    | infty => exact nativeChartStructure_tames hω Q g (hMap (hWU hq)) x
    | coe k =>
      exact nativeChartStructure_tames hω (P (k + N)) (gφ (k + N))
        (hMoved (k + N) (by omega) (hWU hq)) x
  have hBoundary (p : OnePoint ℕ) (q : Point) (hq : q ∈ U) (hq0 : q.2 = 0) (x : Mₛ) :
      J p q x = (J₀).almostComplexStructureAt x ∧ Ks p q x = 0 := by
    induction p using OnePoint.rec with
    | infty =>
      exact selected_nativeChart_boundaryData G χ a Y d i g hU hEdge hq hq0
        ((hg q (hUB ⟨hq, hq0.ge⟩)).differentiableAt (by simp)) x
    | coe k =>
      obtain ⟨j, hj, _⟩ := hSide (k + N) (by omega)
      exact selected_nativeChart_boundaryData G χ a X (ds (k + N)) j (gφ (k + N))
        hU hj hq hq0 ((hSmooth (k + N) q ⟨hq, hq0.ge⟩).differentiableAt (by simp)) x
  let lab := FloerGeometry.sideLabels Y i
  let brane := NativeInterface.V2.graphBranes G χ (V2.decoration lab)
  let : CompactSpace brane.carrier := selectedBrane_compactSpace G χ lab
  let : brane.model.Boundaryless := selectedBrane_boundaryless G χ lab
  let : IsManifold brane.model ∞ brane.carrier := selectedBrane_isManifold G χ lab
  have hJ₀ : (Fₛ).Tames J₀ := (Native.Slice.Block.productStructure_compatible Dt).tames
  obtain ⟨δ, hδ, C, hC, hev⟩ := selected_smallEnergy_boundary Dt (I' := brane.model)
    (selectedBrane_isLagrangianEmbedding G χ lab) hJ₀
    (J := J) (Ks := Ks) (Kt := Kt) hU hW (hWU.trans inter_subset_left)
    (hWU.trans inter_subset_right) hdata hTame
    (fun p q hq hq0 x ↦ (hBoundary p q hq hq0 x).1)
    (fun p q hq hq0 x ↦ (hBoundary p q hq hq0 x).2)
  have hevNat := OnePoint.tendsto_coe_infty.eventually hev
  simp only [coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at hevNat
  obtain ⟨N', hN'⟩ := eventually_atTop.mp hevNat
  refine ⟨δ, hδ, C, hC, eventually_atTop.mpr ⟨N + N', ?_⟩⟩
  intro k hk chord u q r hr hq hBall
  dsimp only
  intro hsmall
  let j := k - N
  have hj : N' ≤ j := by dsimp [j]; omega
  have hIndex : j + N = k := by dsimp [j]; omega
  have hbound := hN' j hj
  have hReadJ : J j = nativeChartStructure (P (j + N)) (gφ (j + N)) := rfl
  have hReadKs : Ks j = nativeChartHamiltonian (P (j + N)) (gφ (j + N)) stdComplexLineReal :=
    rfl
  have hReadKt : Kt j = nativeChartHamiltonian (P (j + N)) (gφ (j + N)) stdComplexLineImag :=
    rfl
  rw [hReadJ, hReadKs, hReadKt, hIndex] at hbound
  have hSub : ball q r ∩ upperHalf ⊆ U ∩ upperHalf := hBall.trans hWU
  have hSubPos : ball q r ∩ posHalf ⊆ U ∩ posHalf :=
    fun _ hy ↦ ⟨(hSub ⟨hy.1, hy.2.le⟩).1, hy.2⟩
  have hSmoothBall : ContDiffOn ℝ ∞ (toReal (gφ k)) (ball q r ∩ upperHalf) := by
    intro y hy
    have h := (hSmooth k y (hSub hy)).comp y equivRealProdCLM.symm.contDiff.contDiffAt
    exact h.contDiffWithinAt
  have huSmooth := nativeChart_smoothOn u (gφ k) hSmoothBall
    ((hMoved k (by omega)).mono_left hSub)
  have huEq (y : Point) (hy : y ∈ ball q r) (hy0 : 0 < y.2) :=
    nativeChart_solvesAt u (gφ k) (hHol k y (hSubPos ⟨hy, hy0⟩)).hasDerivAt
      (hPos k (hSubPos ⟨hy, hy0⟩))
  obtain ⟨l, hl, hLab⟩ := hSide k (by omega)
  have huEdge (y : Point) (hy : y ∈ ball q r) (hy0 : y.2 = 0) :
      nativeChartMap u (gφ k) y ∈ range brane.embedding := by
    rw [selectedBrane_range G χ lab]
    have hmem := u.onSide l (hl y (hSub ⟨hy, hy0.ge⟩).1 hy0)
    change u.toFun (toReal (gφ k) y) ∈ Lₛ (FloerGeometry.sideLabels Y i)
    simpa only [Function.comp_apply, hLab] using hmem
  obtain ⟨hint, hEnergy⟩ := nativeChart_energyOn_halfPlane u (gφ k)
    (S := ball q r) measurableSet_ball
    ((hInj k).mono (fun y (hy : y ∈ ball q r ∩ posHalf) ↦ hSub ⟨hy.1, hy.2.le⟩))
    (fun y hy ↦ hHol k y (hSubPos hy)) ((hPos k).mono_left hSubPos)
  rw [← hEnergy] at hsmall ⊢
  exact hbound (u := nativeChartMap u (gφ k)) hr hq hBall
    (huSmooth.of_le (by simp)) huEq huEdge hint hsmall

end Selected

section CayleyWindow

open NativeInterface.V2.MarkedAffineSplice

/-- The actual inverse half-plane coordinate gives the buffered window at every ordinary
point of a labelled side. The two closed half-balls allow smaller relative balls. -/
theorem exists_polygonBoundary_componentWindow {m : ℕ} (d : PolygonDomain (m + 1))
    (i : Fin (m + 2)) {z : ℂ} (hz : z ∈ d.side i) :
    ∃ (g : ℂ → ℂ) (q₀ : Point) (ρ : ℝ), 0 < ρ ∧ q₀.2 = 0 ∧ toReal g q₀ = z ∧
      let U := ball q₀ ρ
      let W := closedBall q₀ (ρ / 2) ∩ upperHalf
      let B := closedBall q₀ ρ ∩ upperHalf
      IsOpen U ∧ IsCompact W ∧ q₀ ∈ W ∧ W ⊆ U ∩ upperHalf ∧
        IsCompact B ∧ U ∩ upperHalf ⊆ B ∧
        (∀ q ∈ B, ContDiffAt ℝ ∞ g (equivRealProdCLM.symm q)) ∧
        (∀ q ∈ U ∩ posHalf, DifferentiableAt ℂ g (equivRealProdCLM.symm q)) ∧
        MapsTo (toReal g) B d.surface ∧
        MapsTo (toReal g) (U ∩ posHalf) openDisc ∧
        MapsTo (toReal g) (B ∩ realEdge) (d.side i) ∧
        InjOn (toReal g) (U ∩ upperHalf) := by
  obtain ⟨s, Ω, hs, hsRead, hPole, hSurface, hSide⟩ :=
    exists_polygonBoundary_sourceHalfPlane_of_positive d (by omega) hz
  let q₀ : Point := (s, 0)
  let ΩReal := (equivRealProdCLM.symm : Point → ℂ) ⁻¹' (Ω : Set ℂ)
  have he : equivRealProdCLM.symm q₀ = (s : ℂ) := by
    simp [q₀, equivRealProdCLM_symm_apply]
  have hΩ : IsOpen ΩReal := Ω.isOpen.preimage equivRealProdCLM.symm.continuous
  have hqΩ : q₀ ∈ ΩReal := by
    change equivRealProdCLM.symm q₀ ∈ (Ω : Set ℂ)
    rwa [he]
  obtain ⟨R, hR, hRO⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hqΩ)
  let ρ := R / 2
  have hρ : 0 < ρ := half_pos hR
  have hρΩ : closedBall q₀ ρ ⊆ ΩReal :=
    (closedBall_subset_ball (half_lt_self hR)).trans hRO
  have hHclosed : IsClosed upperHalf := isClosed_le continuous_const continuous_snd
  have hq₀Half : q₀ ∈ upperHalf := by
    change 0 ≤ (0 : ℝ)
    exact le_rfl
  have him (q : Point) : (equivRealProdCLM.symm q).im = q.2 :=
    equivRealProdCLM_symm_apply_im q
  refine ⟨fromOutputHalfPlane d, q₀, ρ, hρ, rfl, ?_, ?_⟩
  · change fromOutputHalfPlane d (equivRealProdCLM.symm q₀) = z
    rwa [he]
  refine ⟨isOpen_ball, (isCompact_closedBall _ _).inter_right hHclosed,
    ⟨mem_closedBall_self (half_pos hρ).le, hq₀Half⟩,
    fun _ hq ↦ ⟨closedBall_subset_ball (half_lt_self hρ) hq.1, hq.2⟩,
    (isCompact_closedBall _ _).inter_right hHclosed,
    fun _ hq ↦ ⟨ball_subset_closedBall hq.1, hq.2⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact contDiffAt_fromOutputHalfPlane_of_positive d (by omega) (hPole _ (hρΩ hq.1))
  · intro q hq
    exact (hasDerivAt_fromOutputHalfPlane d
      (hPole _ (hρΩ (ball_subset_closedBall hq.1)))).differentiableAt
  · intro q hq
    refine hSurface ⟨hρΩ hq.1, ?_⟩
    change 0 ≤ (equivRealProdCLM.symm q).im
    rw [him q]
    exact hq.2
  · intro q hq
    apply fromOutputHalfPlane_mem_openDisc d
    rw [him q]
    exact hq.2
  · intro q hq
    have hqReal : equivRealProdCLM.symm q = (q.1 : ℂ) := by
      simp [equivRealProdCLM_symm_apply, show q.2 = 0 from hq.2]
    have hqΩ : equivRealProdCLM.symm q ∈ Ω := hρΩ hq.1.1
    change fromOutputHalfPlane d (equivRealProdCLM.symm q) ∈ d.side i
    rw [hqReal]
    exact hSide q.1 (hqReal ▸ hqΩ)
  · intro q hq q' hq' heq
    have hl := fromOutputHalfPlane_right d (w := equivRealProdCLM.symm q)
      (by rw [him]; exact hq.2)
    have hr := fromOutputHalfPlane_right d (w := equivRealProdCLM.symm q')
      (by rw [him]; exact hq'.2)
    exact equivRealProdCLM.symm.injective
      (hl.symm.trans ((congrArg (outputHalfPlaneCoordinate d) heq).trans hr))

end CayleyWindow

end JainFirst.Unconditional.Extraction.SmallEnergy
