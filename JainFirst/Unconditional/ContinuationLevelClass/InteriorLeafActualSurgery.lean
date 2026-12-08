module

public import JainFirst.Unconditional.ContinuationLevelClass.InteriorCompactActualExcision
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorLeafPhysicalGeometry
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorLeafControlledShell
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorLeafHomotopy
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestEdges
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestEdges
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import all JainFirst.Unconditional.ContinuationLevelClass.InteriorCompactPinch

/-! One genuine spherical leaf excises in the original two-labelled
class. Its cut uses a large fixed shell in the same signed native
rescaling, and its supported cap is homotopic to that literal
limiting sphere. The remaining compact square keeps both full ends. -/

@[expose] public noncomputable section

open CategoryTheory Complex Filter Function Metric Set TauCeti Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

local notation "CI" => ChordInterval
local notation "Sq" => CI × CI
local notation "CL" => Complex.equivRealProdCLM

theorem signed_square_native_single_sphere_leaf_excision
    {M E V : Type} [MetricSpace M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {lo hi : Set M} (ret : SquareNeighborhoodRetracts M E lo hi)
    (u : ℕ → C(Sq,M)) (hL : ∀ n s, u n (s,0) ∈ lo) (hH : ∀ n s, u n (s,1) ∈ hi)
    (c : ℕ → ℂ) (r : ℕ → ℝ) (hr : ∀ᶠ n in atTop, r n ≠ 0)
    (hClear : NativePlaneClearance c r) (g : C(OnePoint ℂ,M))
    (hConv : TendstoLocallyUniformlyOn
      (fun n z ↦ signedStripPhysicalMap (u n) (CL (c n+(r n:ℂ)*z)))
      (fun z : ℂ ↦ g z) atTop univ)
    (ψ : OpenPartialHomeomorph M V) (hp : g OnePoint.infty ∈ ψ.source)
    (Rmin : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > max Rmin 0, ∀ᶠ n in atTop, ∃ w : C(Sq,M), ∃ hw₀ : ∀ s, w (s,0) ∈ lo,
      ∃ hw₁ : ∀ s, w (s,1) ∈ hi,
      (∀ t : CI, w (0,t) = u n (0,t) ∧ w (1,t) = u n (1,t)) ∧
      (∀ z : ℝ × ℝ, z ∈ closedStrip →
        R * |r n| ≤ interiorPhysicalRadius (c n).re (c n).im z →
        signedStripPhysicalMap w z = signedStripPhysicalMap (u n) z) ∧
      (∀ z : ℝ × ℝ, z ∈ closedStrip →
        interiorPhysicalRadius (c n).re (c n).im z ≤ R * |r n| →
        dist (signedStripPhysicalMap w z) (g OnePoint.infty) < ε) ∧
      signedSquareClass (stripLabels lo hi) false true (u n) (hL n) (hH n) =
        signedSquareClass (stripLabels lo hi) false true w hw₀ hw₁ +
        PolygonClass.absolute (stripLabels lo hi)
          (ContinuousMap.singularHomologyMap ℤ 2 g equatorRiemannSphereClass) := by
  let p := g OnePoint.infty
  let F (n : ℕ) (z : ℂ) := signedStripPhysicalMap (u n) (CL (c n+(r n:ℂ)*z))
  have hF : TendstoLocallyUniformlyOn F (fun z : ℂ ↦ g z) atTop univ := hConv
  obtain ⟨η,hη,hCompare⟩ := native_leaf_cap_homotopic_from_original_core ret
    (isCompact_univ : IsCompact (univ : Set M)) g (subset_univ _) F hF
  let θ := min η ε
  have hθ : 0 < θ := lt_min hη hε
  obtain ⟨R,δ,hR,hδ,hK,hKθ,hTail,hSheet⟩ :=
    exists_native_leaf_shell_in_small_chart g F hF ψ hp (Rmin/4) hθ
  have hKη : ψ.symm '' ball (ψ p) δ ⊆ ball p η :=
    hKθ.trans (ball_subset_ball (min_le_left _ _))
  have hR₀ : 0 < R := lt_of_le_of_lt (le_max_right (Rmin/4) 0) hR
  have hComp := hCompare (R := R) (fun z hz ↦ (hTail z hz.le).trans_le (min_le_left _ _))
  have hRmin : Rmin < 4*R := by
    linarith only [lt_of_le_of_lt (le_max_left (Rmin/4) 0) hR]
  refine ⟨4*R,max_lt hRmin (mul_pos (by norm_num) hR₀),?_⟩
  filter_upwards [hr,native_plane_scale_eventually_fits_true_edges hr hClear (4*R),hSheet,hComp]
    with n hn hEdge hSheet' hComp'
  let x := (c n).re
  let y := (c n).im
  let k := |r n|
  let a := R*k
  let b := 4*R*k
  let d := (3*R/2)*k
  let A := x-b-1
  let B := x+b+1
  have hk : 0 < k := abs_pos.2 hn
  have haD : a < d := mul_lt_mul_of_pos_right (by linarith) hk
  have hd₀ : 0 < d := mul_pos (by linarith) hk
  have hdB : 2*d < b := by dsimp [d,b]; nlinarith [mul_pos hR₀ hk]
  have hd₂ : d ≤ 2*d := by linarith
  have hA : A < x-b := by dsimp [A]; linarith
  have hB : x+b < B := by dsimp [B]; linarith
  have hBD : d < b := by linarith
  have hAB : A ≤ B := by linarith
  have hY : b < y := hEdge.1
  have hY' : y+b < 1 := hEdge.2
  let W := ball (ψ p) δ
  have hpW : ψ p ∈ W := mem_ball_self hδ
  have hRead (q : ℝ × ℝ) : ∃ z : ℂ,
      q = CL (c n+(r n:ℂ)*z) ∧ interiorPhysicalRadius x y q = k*‖z‖ := by
    let z := (Complex.equivRealProdCLM.symm q-c n)/(r n:ℂ)
    have hN : (r n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
    have he : c n + (r n:ℂ)*z = Complex.equivRealProdCLM.symm q := by
      change c n + (r n:ℂ)*((Complex.equivRealProdCLM.symm q-c n)/(r n:ℂ)) = _
      rw [mul_comm (r n:ℂ),div_mul_cancel₀ _ hN,add_sub_cancel]
    have hq := (congrArg (fun z : ℂ ↦ CL z) he).trans (Complex.equivRealProdCLM.apply_symm_apply q)
    exact ⟨z,hq.symm,hq ▸ native_physical_radius_at_signed_scale (c n) (r n) z⟩
  have hSrc (q : ℝ × ℝ) (hq : interiorPhysicalRadius x y q ∈ Icc a b) :
      signedStripPhysicalMap (u n) q ∈ ψ.source ∧ ψ (signedStripPhysicalMap (u n) q) ∈ W := by
    obtain ⟨z,hz,hEq⟩ := hRead q
    have hA₁ : a ≤ interiorPhysicalRadius x y q := hq.1
    have hB₁ : interiorPhysicalRadius x y q ≤ b := hq.2
    rw [hEq] at hA₁ hB₁
    have hZ : ‖z‖ ∈ Icc R (4*R) := by
      exact ⟨le_of_mul_le_mul_right (by simpa only [mul_comm k] using hA₁) hk,
        le_of_mul_le_mul_right (by simpa only [mul_comm k] using hB₁) hk⟩
    rw [hz]
    exact hSheet' z hZ
  obtain ⟨v,hv₀,hv₁,hV,hEnds,hPl,hEig,hChart⟩ :=
    signedSquare_exists_physical_interior_plateau (stripLabels lo hi) false true (u n) (hL n) (hH n)
      haD hd₂ hdB hA hB hAB ((mul_pos (by norm_num) hd₀).le.trans hdB.le) hY hY' ψ (convex_ball _ _) hK hp hpW
      (fun q hq ↦ (hSrc q hq).1) (fun q hq ↦ (hSrc q hq).2)
  obtain ⟨w,hw₀,hw₁,cap,hInf,hExt,hCap,hExterior,hPhysicalExterior,hFilledCore,hSurgery⟩ :=
    signedSquare_exists_complement_and_native_sphere_after_plateau (stripLabels lo hi) false true
      v hv₀ hv₁ (A := A) (B := B) (x := x) (y := y) (d := d)
      hd₀ (by linarith only [hA,hBD]) (by linarith only [hB,hBD])
      (hdB.trans hY) (by linarith only [hY',hdB]) p hPl
  let α : ℂ := ↑(r n/d)
  have hα : α ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hn hd₀.ne')
  have hNorm (z : ℂ) : ‖α*z‖ = (k*‖z‖)/d := by
    simp only [α,norm_mul,norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hd₀,k,div_mul_eq_mul_div]
  have hQ (q : ℝ × ℝ) (hq : interiorPhysicalRadius x y q ≤ b) : q ∈ closedStrip := by
    have hAbs := abs_le.1 ((abs_second_le_interiorPhysicalRadius x y q).trans hq)
    change q.2 ∈ Icc (0:ℝ) 1
    constructor <;> linarith [hAbs.1,hAbs.2]
  have hWrite (z : ℂ) : nativeCircleWrite x y d (α*z) = CL (c n+(r n:ℂ)*z) :=
    nativeCircleWrite_mul_signed_ratio (c n) hd₀.ne' (r n) z
  have hCapCore (z : ℂ) (hz : ‖z‖ ≤ R) : cap (α*z) = F n z := by
    have hA₀ : k*‖z‖ ≤ a := by simpa only [mul_comm k] using mul_le_mul_of_nonneg_left hz hk.le
    have hUse : ‖α*z‖ ≤ 1 := by rw [hNorm]; exact (div_le_iff₀ hd₀).2 (by
      rw [one_mul]; exact hA₀.trans haD.le)
    rw [hCap _ hUse,hWrite]
    have hradius : interiorPhysicalRadius x y (CL (c n+(r n:ℂ)*z)) = k*‖z‖ :=
      native_physical_radius_at_signed_scale (c n) (r n) z
    have hcut := hradius.trans_le hA₀
    exact hEig _ (hQ _ (hcut.trans (haD.trans hBD).le)) (Or.inl hcut)
  have hCapTail (z : ℂ) (hz : R < ‖z‖) : dist (cap (α*z)) p < η := by
    by_cases h : 1 ≤ ‖α*z‖
    · rw [hExt _ h,dist_self]
      exact hη
    · have hUse := (le_of_not_ge h)
      have hLtD : k*‖z‖ ≤ d := by
        have hh := hUse
        rw [hNorm] at hh
        simpa only [one_mul] using (div_le_iff₀ hd₀).1 hh
      rw [hCap _ hUse,hWrite]
      let q := CL (c n+(r n:ℂ)*z)
      have hrad : interiorPhysicalRadius x y q = k*‖z‖ :=
        native_physical_radius_at_signed_scale (c n) (r n) z
      have hq := hQ q ((hrad.trans_le hLtD).trans hBD.le)
      have hqShell : interiorPhysicalRadius x y q ∈ Icc a b := by
        rw [hrad]
        refine ⟨?_,hLtD.trans (by linarith)⟩
        simpa only [mul_comm k] using (mul_le_mul_of_nonneg_left hz.le hk.le)
      exact hKη (hChart q hq hqShell)
  have hHom : cap.Homotopic g := hComp' cap α (subset_univ _) hα hInf hCapCore hCapTail
  have hSame := ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ 2 hHom
  have hEnds' (t : CI) : w (0,t) = u n (0,t) ∧ w (1,t) = u n (1,t) := by
    refine ⟨(hExterior 0 t (Or.inl ?_)).trans (hEnds t).1,
      (hExterior 1 t (Or.inr ?_)).trans (hEnds t).2⟩
    · exact (stripParameter A).property.1
    · exact (stripParameter B).property.2
  have hWholeOutside (q : ℝ × ℝ) (hq : q ∈ closedStrip)
      (hRad : b ≤ interiorPhysicalRadius x y q) :
      signedStripPhysicalMap w q = signedStripPhysicalMap (u n) q :=
    (hPhysicalExterior q hq (hBD.le.trans hRad)).trans (hEig q hq (Or.inr hRad))
  have hPatchClose (q : ℝ × ℝ) (hq : q ∈ closedStrip)
      (hqB : interiorPhysicalRadius x y q ≤ b) :
      dist (signedStripPhysicalMap w q) p < ε := by
    by_cases hqD : interiorPhysicalRadius x y q ≤ d
    · rw [hFilledCore q hq hqD,dist_self]
      exact hε
    · have hqD' := (lt_of_not_ge hqD).le
      rw [hPhysicalExterior q hq hqD']
      exact (mem_ball.1 (hKθ (hChart q hq ⟨haD.le.trans hqD',hqB⟩))).trans_le
        (min_le_right _ _)
  exact ⟨w,hw₀,hw₁,hEnds',hWholeOutside,hPatchClose,hV.trans (by rw [hSurgery,hSame])⟩

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.signed_square_native_single_sphere_leaf_excision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.signed_square_native_single_sphere_leaf_excision
