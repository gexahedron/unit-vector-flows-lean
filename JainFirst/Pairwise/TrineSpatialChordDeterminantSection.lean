module

public import JainFirst.LabelledSquareSectionMaps
public import JainFirst.Native.BlockClosedDeterminantMaslov
public import JainFirst.Pairwise.TrineHeightChords
public import JainFirst.Pairwise.TrineNativeSignedBlockClass
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripClassCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Pairwise.TrineNativeSignedBlockClass
import all JainFirst.DeterminantSquareBundle

/-!
# Actual determinant sections with fixed chord traces

Choose a nonzero path in the actual squared determinant line over each of
the four chord points. Every framed native strip then admits a map to the
Thom pair with its genuine tangent determinant sections on the horizontal
sides and precisely these fixed paths on the vertical sides. Consequently,
matched chord traces agree as maps into the total space.
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Set TauCeti
open scoped ContDiff Manifold unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Native.Slice.Block TrineReindex TiltedTorus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

section LineSection

variable {X : Type} [TopologicalSpace X] {κ : Type}
  (C : VectorBundleCore ℂ X ℂ κ)

/-- Restriction of an actual line frame to a vertical face. -/
def trineVerticalLineFrame (v : C(I × I, C.TotalSpace)) (s : I) : C(I, C.TotalSpace) :=
  v.comp ⟨fun t ↦ (s, t), continuous_const.prodMk continuous_id⟩

/-- Four prescribed compatible nonzero boundary sections extend over a
framed square. Nonvanishing is required and asserted only on the boundary. -/
theorem exists_trinePrescribedFaceLineSection
    (v : C(I × I, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0)
    (bottom top left right : C(I, C.TotalSpace))
    (hb : ∀ s, (bottom s).2 ≠ 0) (ht : ∀ s, (top s).2 ≠ 0)
    (hl : ∀ t, (left t).2 ≠ 0) (hr : ∀ t, (right t).2 ≠ 0)
    (hpb : ∀ s, (bottom s).proj = (v (s, 0)).proj)
    (hpt : ∀ s, (top s).proj = (v (s, 1)).proj)
    (hpl : ∀ t, (left t).proj = (v (0, t)).proj)
    (hpr : ∀ t, (right t).proj = (v (1, t)).proj)
    (hbl : bottom 0 = left 0) (htl : top 0 = left 1)
    (hbr : bottom 1 = right 0) (htr : top 1 = right 1) :
    ∃ f : C(I × I, C.TotalSpace),
      (∀ q, (f q).proj = (v q).proj) ∧
      (∀ s, f (s, 0) = bottom s) ∧ (∀ s, f (s, 1) = top s) ∧
      (∀ t, f (0, t) = left t) ∧ (∀ t, f (1, t) = right t) ∧
      (∀ q ∈ unitSquareBoundary, (f q).2 ≠ 0) := by
  let B := lineFrameCoefficient C bottom (horizontalLineFrame C v 0)
    (fun s ↦ hv (s, 0)) hpb
  let T := lineFrameCoefficient C top (horizontalLineFrame C v 1)
    (fun s ↦ hv (s, 1)) hpt
  let L := lineFrameCoefficient C left (trineVerticalLineFrame C v 0)
    (fun t ↦ hv (0, t)) hpl
  let R := lineFrameCoefficient C right (trineVerticalLineFrame C v 1)
    (fun t ↦ hv (1, t)) hpr
  have hBL : B 0 = L 0 :=
    congrArg (fun p : C.TotalSpace ↦ @Div.div ℂ inferInstance p.2 (v (0, 0)).2) hbl
  have hTL : T 0 = L 1 :=
    congrArg (fun p : C.TotalSpace ↦ @Div.div ℂ inferInstance p.2 (v (0, 1)).2) htl
  have hBR : B 1 = R 0 :=
    congrArg (fun p : C.TotalSpace ↦ @Div.div ℂ inferInstance p.2 (v (1, 0)).2) hbr
  have hTR : T 1 = R 1 :=
    congrArg (fun p : C.TotalSpace ↦ @Div.div ℂ inferInstance p.2 (v (1, 1)).2) htr
  let a := squareBoundaryExtension B T L R
  let f := scaledLineFrame C a v
  have hfb (s : I) : f (s, 0) = bottom s := by
    change (⟨(v (s, 0)).proj, a (s, 0) • (v (s, 0)).2⟩ : C.TotalSpace) = bottom s
    rw [squareBoundaryExtension_bottom]
    exact lineFrameCoefficient_smul C bottom (horizontalLineFrame C v 0) _ hpb s
  have hft (s : I) : f (s, 1) = top s := by
    change (⟨(v (s, 1)).proj, a (s, 1) • (v (s, 1)).2⟩ : C.TotalSpace) = top s
    rw [squareBoundaryExtension_top]
    exact lineFrameCoefficient_smul C top (horizontalLineFrame C v 1) _ hpt s
  have hfl (t : I) : f (0, t) = left t := by
    change (⟨(v (0, t)).proj, a (0, t) • (v (0, t)).2⟩ : C.TotalSpace) = left t
    rw [squareBoundaryExtension_left B T L R hBL hTL]
    exact lineFrameCoefficient_smul C left (trineVerticalLineFrame C v 0) _ hpl t
  have hfr (t : I) : f (1, t) = right t := by
    change (⟨(v (1, t)).proj, a (1, t) • (v (1, t)).2⟩ : C.TotalSpace) = right t
    rw [squareBoundaryExtension_right B T L R hBR hTR]
    exact lineFrameCoefficient_smul C right (trineVerticalLineFrame C v 1) _ hpr t
  refine ⟨f, fun _ ↦ rfl, hfb, hft, hfl, hfr, ?_⟩
  rintro ⟨s, t⟩ (hs | hs | ht' | ht')
  · dsimp only at hs
    subst s
    rw [hfl]
    exact hl t
  · dsimp only at hs
    subst s
    rw [hfr]
    exact hr t
  · dsimp only at ht'
    subst t
    rw [hfb]
    exact hb s
  · dsimp only at ht'
    subst t
    rw [hft]
    exact ht s

end LineSection

local notation "Line" => blockDeterminantSquareCore
local notation "K" => stripLabels (vertexTorus 0) trine

/-- The literal reindexed point of one of the four native chords. -/
def trineChordDeterminantPoint (c : Bool × Bool) : Fin 3 → UnitSphere :=
  toPi (globalArcEndPoint c.1 c.2)

theorem trineChordDeterminantPoint_lower (c : Bool × Bool) :
    trineChordDeterminantPoint c ∈ K true := by
  apply trineNativeBlockMap_mapsTo false
  simpa only [globalTrine_eq_nativeLabels, stripLabels] using (globalArcEndPoint_boundaries c.1 c.2).1

theorem trineChordDeterminantPoint_upper (c : Bool × Bool) :
    trineChordDeterminantPoint c ∈ K false := by
  apply trineNativeBlockMap_mapsTo true
  simpa only [globalEquators_eq_nativeLabels, stripLabels] using (globalArcEndPoint_boundaries c.1 c.2).2

/-- A fixed actual chord fibre admits a nonzero path from its trine
tangent determinant section to its equator tangent determinant section. -/
theorem exists_trineChordDeterminantPath (c : Bool × Bool) :
    ∃ e : C(I, blockDeterminantSquareCore.TotalSpace),
      (∀ t, (e t).proj = trineChordDeterminantPoint c) ∧
      e 0 = (⟨trineChordDeterminantPoint c,
        blockDeterminantSectionVector 0 true (trineChordDeterminantPoint c)⟩ : blockDeterminantSquareCore.TotalSpace) ∧
      e 1 = (⟨trineChordDeterminantPoint c,
        blockDeterminantSectionVector 0 false (trineChordDeterminantPoint c)⟩ : blockDeterminantSquareCore.TotalSpace) ∧
      (∀ t, (e t).2 ≠ 0) := by
  let p := trineChordDeterminantPoint c
  obtain ⟨a, ha₀, ha₁, ha⟩ := exists_nonzeroComplexPath
    (blockDeterminantSectionVector 0 true p) (blockDeterminantSectionVector 0 false p)
    (blockDeterminantSectionVector_ne_zero 0 true ⟨p, trineChordDeterminantPoint_lower c⟩)
    (blockDeterminantSectionVector_ne_zero 0 false ⟨p, trineChordDeterminantPoint_upper c⟩)
  let v : C(I, blockDeterminantSquareCore.TotalSpace) := ContinuousMap.const I (⟨p, (1 : ℂ)⟩ : blockDeterminantSquareCore.TotalSpace)
  refine ⟨scaledLineFrame Line a v, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · change (⟨p, a 0 * (1 : ℂ)⟩ : blockDeterminantSquareCore.TotalSpace) = _
    rw [mul_one, ha₀]
  · change (⟨p, a 1 * (1 : ℂ)⟩ : blockDeterminantSquareCore.TotalSpace) = _
    rw [mul_one, ha₁]
  · intro t
    change a t * (1 : ℂ) ≠ 0
    simpa only [mul_one] using ha t

/-- These actual paths are chosen once per chord, independently of any strip. -/
def trineChordDeterminantPath (c : Bool × Bool) : C(I, blockDeterminantSquareCore.TotalSpace) :=
  Classical.choose (exists_trineChordDeterminantPath c)

theorem trineChordDeterminantPath_proj (c : Bool × Bool) (t : I) :
    (trineChordDeterminantPath c t).proj = trineChordDeterminantPoint c :=
  (Classical.choose_spec (exists_trineChordDeterminantPath c)).1 t

theorem trineChordDeterminantPath_zero (c : Bool × Bool) :
    trineChordDeterminantPath c 0 = (⟨trineChordDeterminantPoint c,
      blockDeterminantSectionVector 0 true (trineChordDeterminantPoint c)⟩ : blockDeterminantSquareCore.TotalSpace) :=
  (Classical.choose_spec (exists_trineChordDeterminantPath c)).2.1

theorem trineChordDeterminantPath_one (c : Bool × Bool) :
    trineChordDeterminantPath c 1 = (⟨trineChordDeterminantPoint c,
      blockDeterminantSectionVector 0 false (trineChordDeterminantPoint c)⟩ : blockDeterminantSquareCore.TotalSpace) :=
  (Classical.choose_spec (exists_trineChordDeterminantPath c)).2.2.1

theorem trineChordDeterminantPath_ne_zero (c : Bool × Bool) (t : I) :
    (trineChordDeterminantPath c t).2 ≠ 0 :=
  (Classical.choose_spec (exists_trineChordDeterminantPath c)).2.2.2 t

/-- Each original strip has an actual relative determinant section with
its tangent sections on the horizontal sides and the fixed actual chord
paths on both full vertical faces. -/
theorem exists_trineStripChordDeterminantSection
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D input output) (k : Bool → Bool × Bool)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t =
      globalArcEndPoint (k out).1 (k out).2)
    (v : C(I × I, blockDeterminantSquareCore.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0)
    (hpv : ∀ q, (v q).proj = trineNativeBlockMap (u.map q)) :
    ∃ f : squareBoundaryPair ⟶ thomPair ℂ blockDeterminantSquareCore.Fiber,
      (∀ q, (TopPair.Hom.fst f q).proj = trineNativeBlockMap (u.map q)) ∧
      (∀ s, TopPair.Hom.fst f (s, 0) =
        (⟨trineNativeBlockMap (u.map (s, 0)),
          blockDeterminantSectionVector 0 true (trineNativeBlockMap (u.map (s, 0)))⟩ :
            blockDeterminantSquareCore.TotalSpace)) ∧
      (∀ s, TopPair.Hom.fst f (s, 1) =
        (⟨trineNativeBlockMap (u.map (s, 1)),
          blockDeterminantSectionVector 0 false (trineNativeBlockMap (u.map (s, 1)))⟩ :
            blockDeterminantSquareCore.TotalSpace)) ∧
      (∀ t, TopPair.Hom.fst f (0, t) = trineChordDeterminantPath (k true) t) ∧
      (∀ t, TopPair.Hom.fst f (1, t) = trineChordDeterminantPath (k false) t) := by
  let F := trineNativeBlockMap.hom.comp u.map
  let sideSection (j : Bool) (t : I) : C(I, blockDeterminantSquareCore.TotalSpace) :=
    ⟨fun s ↦ ⟨F (s, t), blockDeterminantSectionVector 0 j (F (s, t))⟩,
      (continuous_blockDeterminantSectionVector 0 j).comp
        (F.continuous.comp (continuous_id.prodMk continuous_const))⟩
  have hstart : chordStart = (0 : I) := Subtype.ext rfl
  have hfinish : chordFinish = (1 : I) := Subtype.ext rfl
  have hF₀ (s : I) : F (s, 0) ∈ K true := by
    apply trineNativeBlockMap_mapsTo false
    simpa only [globalTrine_eq_nativeLabels, stripLabels, hstart] using u.atLower s
  have hF₁ (s : I) : F (s, 1) ∈ K false := by
    apply trineNativeBlockMap_mapsTo true
    simpa only [globalEquators_eq_nativeLabels, stripLabels, hfinish] using u.atUpper s
  have hFl (t : I) : F (0, t) = trineChordDeterminantPoint (k true) :=
    congrArg trineNativeBlockMap ((u.atOutput t).trans (ha true t))
  have hFr (t : I) : F (1, t) = trineChordDeterminantPoint (k false) :=
    congrArg trineNativeBlockMap ((u.atInput t).trans (ha false t))
  have hbl : sideSection true 0 0 = trineChordDeterminantPath (k true) 0 := by
    rw [trineChordDeterminantPath_zero]
    exact congrArg (fun x ↦ (⟨x, blockDeterminantSectionVector 0 true x⟩ : blockDeterminantSquareCore.TotalSpace)) (hFl 0)
  have htl : sideSection false 1 0 = trineChordDeterminantPath (k true) 1 := by
    rw [trineChordDeterminantPath_one]
    exact congrArg (fun x ↦ (⟨x, blockDeterminantSectionVector 0 false x⟩ : blockDeterminantSquareCore.TotalSpace)) (hFl 1)
  have hbr : sideSection true 0 1 = trineChordDeterminantPath (k false) 0 := by
    rw [trineChordDeterminantPath_zero]
    exact congrArg (fun x ↦ (⟨x, blockDeterminantSectionVector 0 true x⟩ : blockDeterminantSquareCore.TotalSpace)) (hFr 0)
  have htr : sideSection false 1 1 = trineChordDeterminantPath (k false) 1 := by
    rw [trineChordDeterminantPath_one]
    exact congrArg (fun x ↦ (⟨x, blockDeterminantSectionVector 0 false x⟩ : blockDeterminantSquareCore.TotalSpace)) (hFr 1)
  obtain ⟨g, hpg, hgb, hgt, hgl, hgr, hg⟩ :=
    exists_trinePrescribedFaceLineSection Line v hv (sideSection true 0) (sideSection false 1)
      (trineChordDeterminantPath (k true)) (trineChordDeterminantPath (k false))
      (fun s ↦ blockDeterminantSectionVector_ne_zero 0 true ⟨F (s, 0), hF₀ s⟩)
      (fun s ↦ blockDeterminantSectionVector_ne_zero 0 false ⟨F (s, 1), hF₁ s⟩)
      (trineChordDeterminantPath_ne_zero (k true))
      (trineChordDeterminantPath_ne_zero (k false))
      (fun s ↦ (hpv (s, 0)).symm) (fun s ↦ (hpv (s, 1)).symm)
      (fun t ↦ (trineChordDeterminantPath_proj (k true) t).trans
        ((hFl t).symm.trans (hpv (0, t)).symm))
      (fun t ↦ (trineChordDeterminantPath_proj (k false) t).trans
        ((hFr t).symm.trans (hpv (1, t)).symm)) hbl htl hbr htr
  have hPair (q : I × I) :
      TopPair.Hom.fst (lineSquarePairMap (X := TopCat.of (Fin 3 → UnitSphere)) Line g hg) q =
        g q := lineSquarePairMap_fst_apply (X := TopCat.of (Fin 3 → UnitSphere)) Line g hg q
  refine ⟨lineSquarePairMap (X := TopCat.of (Fin 3 → UnitSphere)) Line g hg,
    fun q ↦ (congrArg (fun z : blockDeterminantSquareCore.TotalSpace ↦ z.proj) (hPair q)).trans
      ((hpg q).trans (hpv q)),
    fun s ↦ (hPair (s, 0)).trans (hgb s), fun s ↦ (hPair (s, 1)).trans (hgt s),
    fun t ↦ (hPair (0, t)).trans (hgl t), fun t ↦ (hPair (1, t)).trans (hgr t)⟩

end JainFirst.Pairwise.TrineAmbient
