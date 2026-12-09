module

public import JainFirst.Unconditional.Polygon.Index.StripPhaseReadback
public import JainFirst.Unconditional.Polygon.Index.StripAdaptedFrame
public import JainFirst.Floer.DeterminantBoundaryDegree
import all JainFirst.Unconditional.Polygon.Index.StripPhaseReadback
import all JainFirst.Unconditional.Polygon.Index.StripPhaseAngles
public import JainFirst.Unconditional.Polygon.Index.StripUnaryExpansion
public import JainFirst.Unconditional.Polygon.Index.GraphChordPrisms
import all JainFirst.Floer.PolygonClassOrientation
public import JainFirst.Floer.ComplexDiscCap
import all JainFirst.Floer.UnaryStripExpandedEnds
import all JainFirst.Unconditional.Polygon.Index.ChordCapGeometry

/-! The exact four-arc winding of the genuine expanded unary strip. -/

public noncomputable section

open Bundle CategoryTheory Complex Filter Function Manifold Set TauCeti
open scoped unitInterval ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.Polygon.Index

open Floer Floer.V4 Floer.UnaryStrip NativeInterface NativeInterface.V2
  NativeInterface.V2.MarkedAffineSplice Native.StripAnalysis Native.Slice.Block
  Caps Caps.Degree Torus AffineEndRadiiCaps DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option autoImplicit false

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
  {φ : ∀ v, Fin 3 ≃ G.Incident v} {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "P₂" => diskBoundaryPair 2
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "M" => (D → UnitSphere)
local notation "Cplx" => (D → ℂ)
local notation "rank" => Fintype.card D
local notation "Vec" => (Fin rank → ℂ)
local notation "J" => AlmostComplexStructure.ofComplexModule Vec
local notation "e" => ContinuousLinearEquiv.refl ℝ Vec
local notation "j" => stripComplexReindex E
local notation "jℝ" => stripRealReindex E
local notation "F" => roundDeterminantCore D
local notation "W" => roundDeterminantPair (E := E)
local notation "height" => roundGraphHeightPairData G φ X Y
local notation "pair" => selectedPair G φ X Y
local notation "L" a:max => V2.decoratedLabels G a
local notation "edge" b:max => (ite (b = true) chordFinish chordStart)
local notation "S" => ChordInterval × ChordInterval

variable {input output : HamiltonianChord (selectedPair G φ X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
  {m : ℕ} {d : Domain m} {hm : 1 ≤ m} {R₀ : AffineEndRadii d hm}
  {u : Floer.Strip (selectedPair G φ X Y) input output}
  {ref : ∀ b : Bool, ChordCapModel G φ X Y (selectedPair G φ X Y)
    (if b then input else output)} (C : StripCappingData G φ u ref R₀)

local notation "g" b:max => (ite (b = true) input output)
local notation "gh" b:max =>
  roundGraphHeightChordOfSameHamiltonian G φ X Y pair (selectedPair_hamiltonian G φ X Y) (g b)

local notation "sec" b:max => referenceChordBoundarySection G φ X Y (gh b)

variable (d₁ : PolygonDomain 1)

local notation "Q" => explicitPolygonExpansion (UnaryStrip.polygonData pair d₁)
local notation "hDisc" => expandedUnaryStripHomeomorph pair d₁
local notation "sArc" i:max => PolygonExpansion.sideArc Q i
local notation "eArc" i:max => (boundaryArc (PolygonExpansion.beginAngle Q i) (PolygonExpansion.endAngle Q i))

private theorem stripStandardDisk_boundary (p : Circle) :
    standardToComplexDisc ((P₂).map (sphereOneIsoCircleUnlifted.inv p)) = boundaryInclusion p := by
  rw [standardToComplexDisc_boundary]
  exact congrArg boundaryInclusion (sphereOneIsoCircleUnlifted.inv_hom_id_apply p)

/-- The oriented boundary in either disc coordinate is the same point. -/
theorem stripStandardDisk_arc (p : Circle) :
    (P₂).map (sphereOneIsoCircleUnlifted.inv p) = complexToStandardDisc (boundaryInclusion p) := by
  exact (complexToStandardDisc_boundary p).symm

private theorem boundaryArc_eq_exp (a b : ℝ) (t : ChordInterval) :
    boundaryArc a b t = Circle.exp (a + (b - a) * (t : ℝ)) := by
  apply Circle.ext
  rw [Circle.coe_exp]
  rfl

private theorem capPathReverse_plane {Ω : SymplecticForm Vec} {A B : Submodule ℝ Vec}
    (γ : CapPath Ω J A B) (s : ℝ) :
    (capPathReverse γ).plane s = γ.plane (-s) := by
  rw [CapPath.plane, capPathReverse_frame, map_clm_comp, capPath_map_frameInv_one]
  rfl

private theorem capAngle_clamp {Ω : SymplecticForm Vec} {A B : Submodule ℝ Vec}
    {γ : CapPath Ω J A B} {θ : ℝ → ℝ} (h : IsCapAngle e stripIdentity_intertwines γ θ) (s : ℝ) :
    θ (clampIcc (-1) 1 s) = θ s := by
  rcases le_or_gt s (-1) with hs | hs
  · rw [clampIcc_of_le (by norm_num) hs, h.2.2.1 s hs]
  rcases le_or_gt 1 s with hs' | hs'
  · rw [clampIcc_of_ge (by norm_num) hs', h.2.2.2 s hs']
  rw [clampIcc_of_mem ⟨hs.le, hs'.le⟩]

private theorem stripEdgeLabel (b : Bool) (x : ChordInterval) :
    u.map (x, edge b) ∈ L (if b then Y else X) := by
  cases b
  · exact u.atLower x
  · exact u.atUpper x

private theorem q_stripEdge
    (b : Bool) (s t : ChordInterval)
    (h : hDisc (s, edge b) = ((Q).sideParam (if b then 0 else 1) t : closedDisc)) :
    (hDisc).symm (boundaryInclusion ((sArc (if b then 0 else 1)) t)) = (s, edge b) := by
  apply (hDisc).injective
  exact ((hDisc).apply_symm_apply _).trans h.symm

private theorem q_chordEdge (b : Bool) (t : ChordInterval) :
    (hDisc).symm (boundaryInclusion ((eArc (if b then 1 else 0)) t)) =
      (edge b, if b then t else reflectedChordParameter t) := by
  apply (hDisc).injective
  rw [(hDisc).apply_symm_apply, expandedUnaryStripHomeomorph_apply]
  cases b
  · exact ((expandedUnaryStripSlice_output pair d₁ (reflectedChordParameter t)).trans
      (congrArg (fun τ ↦ boundaryInclusion ((eArc 0) τ)) (reflectedChordParameter_involutive t))).symm
  · exact (expandedUnaryStripSlice_input pair d₁ t).symm

/-- The prescribed determinant-square section on the expanded strip sides
and chord arcs has exactly the Maslov index of the excision loop. -/
theorem strip_expandedDisk_winding_eq_cappedMaslov
    (v : P₂ ⟶ W) (hbase : ∀ z, (TopPair.Hom.fst v z).proj =
      u.map ((hDisc).symm (standardToComplexDisc z)))
    (hs : ∀ (i : Fin 2) (t : ChordInterval),
      let z := (P₂).map (sphereOneIsoCircleUnlifted.inv ((sArc i) t))
      ((TopPair.Hom.fst v z).2 : ℂ) =
        graphBraneDeterminantSection G φ (![Y, X] i) (u.map ((hDisc).symm (boundaryInclusion ((sArc i) t)))))
    (he : ∀ (b : Bool) (t : ChordInterval),
      let z := (P₂).map (sphereOneIsoCircleUnlifted.inv ((eArc (if b then 1 else 0)) t))
      ((TopPair.Hom.fst v z).2 : ℂ) = ((sec b).sectionMap
        (if b then t else reflectedChordParameter t)).val.2) :
    complexLineSectionWinding v complexOrientedDiskClass = C.loop.maslovIndex := by
  obtain ⟨A, hA, hsA, heA⟩ := exists_stripAdaptedRoundFrame C
  let Q₀ : C((P₂).fst, S) :=
    ⟨fun z ↦ (hDisc).symm (standardToComplexDisc z),
      (hDisc).symm.continuous.comp standardToComplexDisc.continuous⟩
  let f₀ : C((P₂).fst, M) := u.map.comp Q₀
  let R (z : (P₂).fst) := A (Q₀ z)
  have hR (w : Cplx) : Continuous (fun z ↦ (⟨f₀ z, R z w⟩ : (roundComplexTangentCore D).TotalSpace)) :=
    (hA w).comp Q₀.continuous
  let v₀ : C((P₂).fst, (F).TotalSpace) :=
    ⟨fun z ↦ ⟨f₀ z, (R z).toContinuousLinearMap.det ^ 2⟩,
      continuous_squaredDeterminantFrame (roundComplexTangentCore D) f₀ R hR⟩
  have hv₀ (z : (P₂).fst) : (v₀ z).2 ≠ 0 := by
    change (R z).toContinuousLinearMap.det ^ 2 ≠ 0
    apply pow_ne_zero
    exact (R z).toLinearEquiv.isUnit_det'.ne_zero
  obtain ⟨f, hDegree, hRead⟩ := exists_lineSectionCoordinateDegree F v v₀ hv₀ hbase
  let eJ : ∀ w : Vec, e (capJ J w) = Complex.I • e w := stripIdentity_intertwines
  let out := capPathReverse (C.chordPath false)
  obtain ⟨θ₀, hθ₀⟩ := exists_capPath_angle e eJ (C.sidePath false)
  obtain ⟨θ₁, hθ₁⟩ := exists_capPath_angle e eJ (C.sidePath true)
  obtain ⟨θi, hθi⟩ := exists_capPath_angle e eJ (C.chordPath true)
  obtain ⟨θo, hθo⟩ := exists_capPath_angle e eJ out
  have hΩ := C.compatible
  obtain ⟨α₀, hα₀⟩ := exists_capRayAngle (E := E) hΩ (C.sidePath false) hθ₀
  obtain ⟨α₁, hα₁⟩ := exists_capRayAngle (E := E) hΩ (C.sidePath true) hθ₁
  obtain ⟨αi, hαi⟩ := exists_capRayAngle (E := E) hΩ (C.chordPath true) hθi
  obtain ⟨αo, hαo⟩ := exists_capRayAngle (E := E) hΩ out hθo
  obtain ⟨ρ, hρ₀, hρ₁, hρ⟩ := exists_compactStripSideParameter C.rate (zero_lt_one.trans_le C.rate_pos)
  choose reparam hRe₀ hRe₁ hRe using exists_expandedUnaryStripSide_reparam pair d₁
  let τ (b : Bool) : C(ChordInterval, ℝ) :=
    ⟨fun t ↦ ρ (reparam b t), ρ.continuous.comp (reparam b).continuous⟩
  let θ (b : Bool) := if b then θ₁ else θ₀
  let α (b : Bool) := if b then α₁ else α₀
  have hReadSide (b : Bool) (t : ChordInterval) :
      Circle.exp (2 * θ b (τ b t) + α b) = f ((sArc (if b then 0 else 1)) t) := by
    let k (b : Bool) (t : ChordInterval) := Circle.exp (2 * θ b (τ b t) + α b)
    have hc (b : Bool) : Continuous (k b) := by
      have hh : Continuous (θ b) := by cases b <;> first | exact hθ₀.1 | exact hθ₁.1
      exact Circle.exp.continuous.comp (((hh.comp (τ b).continuous).const_mul 2).add continuous_const)
    let w (b : Bool) (t : ChordInterval) := f ((sArc (if b then 0 else 1)) t)
    have hw (b : Bool) : Continuous (w b) := f.continuous.comp (sArc (if b then 0 else 1)).continuous
    refine congr_fun (show k b = w b from ?_) t
    apply ((reparam b).symm.surjective.denseRange.comp denseRange_stripParameter
      (reparam b).symm.continuous).equalizer (hc b) (hw b)
    funext s
    let t₀ := (reparam b).symm (stripParameter s)
    let i : Fin 2 := if b then 0 else 1
    let p : Circle := (sArc i) t₀
    let q := (stripParameter s, edge b)
    let z := (P₂).map (sphereOneIsoCircleUnlifted.inv p)
    have ht : reparam b t₀ = stripParameter s := (reparam b).apply_symm_apply _
    have hq : Q₀ z = q := by
      change (hDisc).symm (standardToComplexDisc z) = q
      rw [stripStandardDisk_boundary]
      exact q_stripEdge d₁ b (stripParameter s) t₀ (ht ▸ hRe b t₀)
    let x : L (if b then Y else X) := ⟨u.map q, stripEdgeLabel (u := u) b (stripParameter s)⟩
    let y := stripBraneParameter (φ := φ) b x
    have hy := stripBraneParameter_image (φ := φ) b x
    have hz : ((TopPair.Hom.fst v z).2 : ℂ) =
        graphBraneDeterminantSection G φ (if b then Y else X) (u.map q) := by
      have hh := hs i t₀
      change ((TopPair.Hom.fst v z).2 : ℂ) =
        graphBraneDeterminantSection G φ (![Y,X] i) (u.map ((hDisc).symm (boundaryInclusion p))) at hh
      rw [show (![Y,X] i) = (if b then Y else X) from by cases b <;> rfl] at hh
      have hEq : (hDisc).symm (boundaryInclusion p) = q := q_stripEdge d₁ b _ t₀ (ht ▸ hRe b t₀)
      rwa [hEq] at hh
    have hRay := graphBraneDeterminantSection_ray G φ (if b then Y else X) y
    change (graphBraneDeterminantSection G φ (if b then Y else X)
      ((graphBranes G φ (V2.decoration (if b then Y else X))).embedding y) : ℂ) ∈ _ at hRay
    rw [hy, ← hz] at hRay
    have hPlane := hsA b s x rfl
    have hθ : IsCapAngle e eJ (C.sidePath b) (θ b) := by cases b <;> first | exact hθ₀ | exact hθ₁
    have hAngle :
        ∃ a : ℝ, 0 < a ∧ @Div.div ℂ inferInstance (TopPair.Hom.fst v z).2
          ((A q).toContinuousLinearMap.det ^ 2) =
          a • (Circle.exp (2 * θ b (s / C.rate) + α b) : ℂ) := by
      cases b
      · exact hα₀ (s / C.rate) (A q) (graphBraneComplexPlane_isRealForm G φ X y) hPlane _ hRay
      · exact hα₁ (s / C.rate) (A q) (graphBraneComplexPlane_isRealForm G φ Y y) hPlane _ hRay
    obtain ⟨a, ha, hAngle⟩ := hAngle
    obtain ⟨a', ha', hPhase⟩ := hRead p
    have hv : @Eq ℂ (v₀ z).2 ((A q).toContinuousLinearMap.det ^ 2) := by
      change (A (Q₀ z)).toContinuousLinearMap.det ^ 2 = _
      rw [hq]
    change @Div.div ℂ inferInstance (TopPair.Hom.fst v z).2 (v₀ z).2 =
      a' • (f p : ℂ) at hPhase
    rw [hv, hAngle] at hPhase
    apply (show Circle.exp (2 * θ b (τ b t₀) + α b) = f p from ?_)
    change Circle.exp (2 * θ b (ρ (reparam b t₀)) + α b) = _
    rw [ht, hρ, capAngle_clamp (E := E) hθ]
    exact direction_eq_of_pos_smul ha ha' hPhase
  let time : C(ChordInterval, ℝ) := ⟨chordCapTime, continuous_chordCapTime⟩
  have hReadEnd (b : Bool) (t : ChordInterval) :
      Circle.exp (2 * (if b then θi else θo) (time t) + (if b then αi else αo)) =
        f ((eArc (if b then 1 else 0)) t) := by
    let i : Fin 2 := if b then 1 else 0
    let p : Circle := (eArc i) t
    let z := (P₂).map (sphereOneIsoCircleUnlifted.inv p)
    let t' := if b then t else reflectedChordParameter t
    let q := (edge b, t')
    have hq : Q₀ z = q := by
      change (hDisc).symm (standardToComplexDisc z) = q
      rw [stripStandardDisk_boundary]
      exact q_chordEdge d₁ b t
    have hz := he b t
    change ((TopPair.Hom.fst v z).2 : ℂ) = ((sec b).sectionMap t').val.2 at hz
    have hRay := (sec b).ray t'
    rw [← hz] at hRay
    have hPlane := heA b t'
    have hAngle :
        ∃ a : ℝ, 0 < a ∧ @Div.div ℂ inferInstance (TopPair.Hom.fst v z).2
          ((A q).toContinuousLinearMap.det ^ 2) =
          a • (Circle.exp (2 * (if b then θi else θo) (time t) + (if b then αi else αo)) : ℂ) := by
      cases b
      · have ht' : chordCapTime t' = -chordCapTime t := by
          exact (congrArg chordCapTime (projIcc_of_mem zero_le_one
            (reflectedChordParameter t).property)).symm.trans (chordCapTime_reverse t)
        rw [ht', ← capPathReverse_plane (E := E)] at hPlane
        exact hαo (time t) (A q) _ hPlane _ hRay
      · exact hαi (time t) (A q) _ hPlane _ hRay
    obtain ⟨a, ha, hAngle⟩ := hAngle
    obtain ⟨a', ha', hPhase⟩ := hRead p
    have hv : @Eq ℂ (v₀ z).2 ((A q).toContinuousLinearMap.det ^ 2) := by
      change (A (Q₀ z)).toContinuousLinearMap.det ^ 2 = _
      rw [hq]
    change @Div.div ℂ inferInstance (TopPair.Hom.fst v z).2 (v₀ z).2 =
      a' • (f p : ℂ) at hPhase
    rw [hv, hAngle] at hPhase
    exact direction_eq_of_pos_smul ha ha' hPhase
  let a := (Q).endAngle 1 - 2 * Real.pi
  have ha : a + 2 * Real.pi = (Q).endAngle 1 := by dsimp [a]; ring
  have hturn : a ≤ (Q).beginAngle 0 := by
    have hb := ((Q).angleRange (1 : Fin 2)).2.2
    exact (sub_nonpos.mpr hb.le).trans ((Q).angleRange 0).1
  have hmid : (Q).endAngle 0 ≤ (Q).beginAngle 1 := ((Q).ordered _ _ (by decide)).le
  have hv : ∀ z : Circle, circlePlanes C.loop z =
      (gzPlanes R₀ (C.chordPath true) out (C.sidePath false) (C.sidePath true) 3 3 z).map
        (e).toLinearMap := by
    intro z
    rw [C.loop_plane]
    exact (Submodule.map_id _).symm
  have hτ (b : Bool) : τ b 0 = (if b then 1 else -1) ∧ τ b 1 = (if b then -1 else 1) := by
    change ρ (reparam b 0) = _ ∧ ρ (reparam b 1) = _
    rw [hRe₀, hRe₁]
    cases b
    · exact ⟨hρ₀, hρ₁⟩
    · exact ⟨hρ₁, hρ₀⟩
  have hTime : time 0 = -1 ∧ time 1 = 1 := ⟨chordCapTime_start, chordCapTime_finish⟩
  have hLast : (Q).beginAngle 1 ≤ a + 2 * Real.pi := by
    rw [ha]
    exact ((Q).angleRange 1).2.1.le
  have hLoop := gzLoop_maslovIndex_eq_degree_of_four_arc_readout e eJ R₀
    (C.chordPath true) out (C.sidePath false) (C.sidePath true) (show (2 : ℝ) ≤ 3 from by norm_num)
    (show (2 : ℝ) ≤ 3 from by norm_num)
    C.loop hv θi θo θ₀ θ₁ hθi hθo hθ₀ hθ₁ f hturn
    ((Q).angleRange 0).2.1.le hmid hLast
    (τ true) time (τ false) time (hτ true) hTime (hτ false) hTime α₁ αo α₀ αi
    (fun t ↦ by
      rw [← boundaryArc_eq_exp]
      exact hReadSide true t)
    (fun t ↦ by
      rw [← boundaryArc_eq_exp]
      exact hReadEnd false t)
    (fun t ↦ by
      rw [← boundaryArc_eq_exp]
      exact hReadSide false t)
    (fun t ↦ by
      rw [ha, ← boundaryArc_eq_exp]
      exact hReadEnd true t)
  exact hDegree.trans hLoop.symm

end JainFirst.Unconditional.Polygon.Index
