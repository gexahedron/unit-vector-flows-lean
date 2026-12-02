module

public import JainFirst.Unconditional.Polygon.Index.GraphChordPrisms
public import JainFirst.Floer.PolygonBoundaryGlue
public import JainFirst.Floer.ComplexDiscCap
import all JainFirst.Floer.ConfigurationEndCharges
import all JainFirst.Floer.PolygonFilling
import all JainFirst.RelativeLineWinding
import all JainFirst.Floer.NormalizedPolygonEndCharges
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Unconditional.Polygon.Index.AmbientMaslov
import all JainFirst.Unconditional.Polygon.Index.GraphChordPrisms

/-! The winding on a normalized actual class, including the two chord prisms
of a strip when the arity is one. -/

public noncomputable section

open Bundle CategoryTheory HomologicalComplex MonoidalCategory Set TauCeti
open scoped unitInterval

namespace JainFirst.Unconditional.Polygon.Index

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
  {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : V5.Native.HamiltonianSeedParameters}
  {n : ℕ} {X : Fin (n + 1) → Option V2.Label}

local notation "D" => selectedGeometry G φ a
local notation "L" => V2.decoratedLabels G
local notation "T" => roundDeterminantPair (E := E)
local notation "Q₂" => diskBoundaryPair 2
local notation "S" => FloerGeometry.sideLabels X

variable {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {d : PolygonDomain n} (u : FilledPolygon ((selectedGeometry G φ a).expand n X d)
    (V2.decoratedLabels G ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z))

local notation "Q" => FloerGeometry.expand (selectedGeometry G φ a) n X d

/-- Source label of the forward chord read at a selected puncture. -/
@[expose] def selectedEndSourceLabel (X : Fin (n + 1) → Option V2.Label) : Fin (n + 1) → Option V2.Label :=
  Fin.cases (X 0) (fun j ↦ X j.castSucc)

/-- Target label of the forward chord read at a selected puncture. -/
@[expose] def selectedEndTargetLabel (X : Fin (n + 1) → Option V2.Label) : Fin (n + 1) → Option V2.Label :=
  Fin.cases (X (Fin.last n)) (fun j ↦ X j.succ)

local notation "XA" i:max => selectedEndSourceLabel X i
local notation "XB" i:max => selectedEndTargetLabel X i

/-- Chord paths for the fixed cap sections at the punctures of the selected polygon. -/
def selectedHeightEnd
    {a : V5.Native.HamiltonianSeedParameters}
    {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
    {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
    (i : Fin (n + 1)) :
    HamiltonianChord (roundGraphHeightPairData G φ (XA i) (XB i)) (L (XA i)) (L (XB i)) :=
  Fin.cases (motive := fun (i : Fin (n + 1)) ↦
    HamiltonianChord (roundGraphHeightPairData G φ (XA i) (XB i)) (L (XA i)) (L (XB i)))
    (selectedHeightChord G φ (X 0) (X (Fin.last n)) a z)
    (fun j ↦ selectedHeightChord G φ (X j.castSucc) (X j.succ) a (x j)) i

@[simp] theorem selectedHeightEnd_val (i : Fin (n + 1)) :
    (selectedHeightEnd (G := G) (φ := φ) (a := a) (X := X) (x := x) (z := z) i).val =
      (D).endPaths X x z i := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa only [selectedHeightEnd, FloerGeometry.endPaths, Fin.cases_zero] using
      selectedHeightChord_val G φ (X 0) (X (Fin.last n)) a z
  · simpa only [selectedHeightEnd, FloerGeometry.endPaths, Fin.cases_succ] using
      selectedHeightChord_val G φ (X j.castSucc) (X j.succ) a (x j)

/-- The forward cap section at each end, in the round determinant bundle. -/
def selectedEndBoundary
    {a : V5.Native.HamiltonianSeedParameters}
    {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
    {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
    (i : Fin (n + 1)) : C(ChordInterval, (T).snd) :=
  (referenceChordBoundarySection G φ (XA i) (XB i)
    (selectedHeightEnd (G := G) (φ := φ) (a := a) (X := X) (x := x) (z := z) i)).sectionMap

/-- The side section on the expanded boundary, carrying the original brane label. -/
def selectedSideBoundary (i : Fin (n + 1)) : C(ChordInterval, (T).snd) :=
  (TopPair.Hom.snd (graphBraneDeterminantPairMap G φ (S i))).hom.comp (u.sideMap i)

/-- The output is read backwards along the positively oriented boundary. -/
def selectedOrientedEndBoundary
    {a : V5.Native.HamiltonianSeedParameters}
    {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
    {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
    (i : Fin (n + 1)) : C(ChordInterval, (T).snd) :=
  if i = 0 then reverseChord (selectedEndBoundary (G := G) (φ := φ) (a := a) (X := X) (x := x) (z := z) i)
  else selectedEndBoundary (G := G) (φ := φ) (a := a) (X := X) (x := x) (z := z) i

local notation "v" => selectedEndBoundary (G := G) (φ := φ) (a := a) (X := X) (x := x) (z := z)
local notation "vo" => selectedOrientedEndBoundary (G := G) (φ := φ) (a := a) (X := X) (x := x) (z := z)
local notation "s" => selectedSideBoundary u
local notation "γ" => selectedHeightEnd (G := G) (φ := φ) (a := a) (X := X) (x := x) (z := z)
local notation "next" => finRotate (n + 1)

theorem selectedSideBoundary_val (i : Fin (n + 1)) (t : ChordInterval) :
    (s i t).val = (⟨(u.sideMap i t).val,
      graphBraneDeterminantSection G φ (S i) (u.sideMap i t).val⟩ :
        (roundDeterminantCore (Dart E)).TotalSpace) :=
  (TopPair.Hom.w_apply (graphBraneDeterminantPairMap G φ (S i)) (u.sideMap i t)).trans
    (graphBraneDeterminantPairMap_fst_apply G φ (S i) (u.sideMap i t).val)

private theorem selectedHeightEnd_sectionValue_eq (i : Fin (n + 1)) (j : Option V2.Label)
    (t : ChordInterval) :
    (⟨(γ i).val t, graphBraneDeterminantSection G φ j ((γ i).val t)⟩ :
        (roundDeterminantCore (Dart E)).TotalSpace) =
      ⟨(D).endPaths X x z i t, graphBraneDeterminantSection G φ j ((D).endPaths X x z i t)⟩ :=
  congrArg (fun p : Dart E → UnitSphere ↦ (⟨p, graphBraneDeterminantSection G φ j p⟩ :
    (roundDeterminantCore (Dart E)).TotalSpace))
      (ContinuousMap.congr_fun (selectedHeightEnd_val (G := G) (φ := φ)
        (a := a) (X := X) (x := x) (z := z) i) t)

private theorem sideBoundary_start_end (i : Fin (n + 1)) :
    s i 1 = vo i 0 := by
  apply Subtype.ext
  have hs := u.sideMap_end_eq_orientedEndPath_start i
  rw [selectedSideBoundary_val, hs]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [u.orientedEndPath_output, reverseChord_start]
    simp [selectedOrientedEndBoundary, reverseChord_start, FloerGeometry.sideLabels]
    let b := referenceChordBoundarySection G φ (X 0) (X (Fin.last n)) (γ 0)
    change _ = (b.sectionMap chordFinish).val
    exact ((selectedHeightEnd_sectionValue_eq 0 (X (Fin.last n)) chordFinish).symm).trans
      b.upper_value.symm
  · rw [u.orientedEndPath_input]
    simp [selectedOrientedEndBoundary, FloerGeometry.sideLabels]
    let b := referenceChordBoundarySection G φ (X j.castSucc) (X j.succ) (γ j.succ)
    change _ = (b.sectionMap chordStart).val
    exact ((selectedHeightEnd_sectionValue_eq j.succ (X j.castSucc) chordStart).symm).trans
      b.lower_value.symm

private theorem sideBoundary_end_next (i : Fin (n + 1)) :
    vo i 1 = s (next i) 0 := by
  apply Subtype.ext
  have hs := u.sideMap_start_eq_orientedEndPath_end i
  rw [selectedSideBoundary_val, hs, FloerGeometry.sideLabels_rotate]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [u.orientedEndPath_output, reverseChord_finish]
    simp [selectedOrientedEndBoundary, reverseChord_finish]
    let b := referenceChordBoundarySection G φ (X 0) (X (Fin.last n)) (γ 0)
    change (b.sectionMap chordStart).val = _
    exact b.lower_value.trans (selectedHeightEnd_sectionValue_eq 0 (X 0) chordStart)
  · rw [u.orientedEndPath_input]
    simp [selectedOrientedEndBoundary]
    let b := referenceChordBoundarySection G φ (X j.castSucc) (X j.succ) (γ j.succ)
    change (b.sectionMap chordFinish).val = _
    exact b.upper_value.trans (selectedHeightEnd_sectionValue_eq j.succ (X j.succ) chordFinish)

/-- There is a cap pair map with the actual side and oriented cap sections. Its
winding differs from the signed class evaluation by exactly the forward chord
prisms, with the input and output signs recorded separately. -/
theorem exists_selectedCappedWinding :
    ∃ (w : Q₂ ⟶ T),
      (∀ y, (TopPair.Hom.fst w y).proj = u.map (standardToComplexDisc y)) ∧
      (∀ i t, TopPair.Hom.fst w (complexToStandardDisc (boundaryInclusion ((Q).sideArc i t))) =
        (s i t).val) ∧
      (∀ i t, TopPair.Hom.fst w (complexToStandardDisc
        (boundaryInclusion (boundaryArc ((Q).beginAngle i) ((Q).endAngle i) t))) = (vo i t).val) ∧
      roundGraphWinding G φ (u.normalizedPolygonClassWithLabels L S) =
        complexLineSectionWinding w complexOrientedDiskClass +
          (∑ j : Fin n, referenceChordPrismWinding G φ (X j.castSucc) (X j.succ)
            (selectedHeightChord G φ (X j.castSucc) (X j.succ) a (x j))) -
          referenceChordPrismWinding G φ (X 0) (X (Fin.last n))
            (selectedHeightChord G φ (X 0) (X (Fin.last n)) a z) := by
  obtain ⟨b, hbS, hbE⟩ := PolygonExpansion.exists_windingBoundary (Q) s vo
    (sideBoundary_start_end u) (fun i ↦ by
      simpa only [Equiv.apply_symm_apply] using sideBoundary_end_next u ((next).symm i))
  have hs i t : b ((Q).sideArc i t) = s i t := ContinuousMap.congr_fun (hbS i) t
  have he i t : b (boundaryArc ((Q).beginAngle i) ((Q).endAngle i) t) = vo i t :=
    ContinuousMap.congr_fun (hbE i) t
  have hvb (i : Fin (n + 1)) (t : ChordInterval) :
      (v i t).val.proj = (D).endPaths X x z i t := by
    let w := referenceChordBoundarySection G φ (XA i) (XB i) (γ i)
    exact (w.base_eq t).trans (ContinuousMap.congr_fun (selectedHeightEnd_val (G := G) (φ := φ)
      (a := a) (X := X) (x := x) (z := z) i) t)
  have hbase (p : discBoundary) : (b p).val.proj = u.map (boundaryInclusion p) := by
    rcases (Q).sideOrEndArc_covers p with ⟨i,t,hp⟩ | ⟨i,t,hp⟩
    · rw [← hp, hs, selectedSideBoundary_val]
      rfl
    · rw [← hp, he, u.map_end]
      by_cases hi : i = 0
      · have ht : chordParameter (1 - (t : ℝ)) = unitInterval.symm t :=
          projIcc_of_mem zero_le_one (unitInterval.symm t).property
        rw [selectedOrientedEndBoundary, ite_eq_left hi, ite_eq_left hi, ht, reverseChord_apply]
        exact hvb i _
      · rw [selectedOrientedEndBoundary, ite_eq_right hi, ite_eq_right hi]
        exact hvb i _
  let C := roundDeterminantCore (Dart E)
  obtain ⟨w, h, hpr, hr⟩ := exists_complexDiscWindingPairMap C u.map b hbase
  have h₁ (p : discBoundary) : TopPair.Hom.fst w
      (complexToStandardDisc (boundaryInclusion p)) = (b p).val := by
    have hone : h (1, boundaryInclusion p) =
        TopPair.Hom.fst w (complexToStandardDisc (boundaryInclusion p)) :=
      h.map_one_left (boundaryInclusion p)
    have hh := hone.symm.trans (hr 1 p)
    change TopPair.Hom.fst w (complexToStandardDisc (boundaryInclusion p)) =
      TotalSpace.mk' ℂ (u.map (boundaryInclusion p)) ((1 : ℝ) • (b p).val.2) at hh
    rw [one_smul] at hh
    exact hh.trans (congrArg (fun q ↦ TotalSpace.mk' ℂ q ((b p).val.2 : ℂ)) (hbase p).symm)
  refine ⟨w,hpr,fun i t ↦ (h₁ _).trans (congrArg Subtype.val (hs i t)),
    fun i t ↦ (h₁ _).trans (congrArg Subtype.val (he i t)),?_⟩
  let k (i : Fin (n + 1)) :
      TopCat.Homotopy (TopCat.ofHom ((D).endPaths X x z i) ≫ roundDeterminantZero (E := E))
        (TopCat.ofHom (v i) ≫ (T).map) :=
    ((referenceChordBoundarySection G φ (XA i) (XB i) (γ i)).prism).cast
      (congrArg (fun c : C(ChordInterval, Dart E → UnitSphere) ↦
        (TopCat.ofHom c ≫ roundDeterminantZero (E := E)).hom)
        (selectedHeightEnd_val (G := G) (φ := φ) (a := a) (X := X) (x := x) (z := z) i)) rfl
  let f (j : Option V2.Label) := TopPair.Hom.snd (graphBraneDeterminantPairMap G φ j)
  let H := graphBraneDeterminantBoundaryHomotopy G φ
  have hS (i : Fin (n + 1)) :
      (TopCat.ofHom (boundaryInclusion.comp ((Q).sideArc i)) ▷ TopCat.I) ≫ h.h =
        (TopCat.ofHom (u.sideMap i) ▷ TopCat.I) ≫ (H (S i)).h := by
    apply TopCat.ext
    intro p
    change h (TopCat.I.homeomorph p.2, boundaryInclusion ((Q).sideArc i p.1)) =
      H (S i) (TopCat.I.homeomorph p.2, u.sideMap i p.1)
    rw [hr, hs, selectedSideBoundary_val, graphBraneDeterminantBoundaryHomotopy_apply,
      graphBraneDeterminantHomotopy_apply]
    rfl
  have hE (i : Fin (n + 1)) :
      (TopCat.ofHom (boundaryInclusion.comp (boundaryArc ((Q).beginAngle i) ((Q).endAngle i))) ▷ TopCat.I) ≫
        h.h = (TopCat.ofHom (if i = 0 then reverseChord (ContinuousMap.id ChordInterval)
          else ContinuousMap.id ChordInterval) ▷ TopCat.I) ≫ (k i).h := by
    apply TopCat.ext
    intro p
    let r := if i = 0 then reverseChord (ContinuousMap.id ChordInterval)
      else ContinuousMap.id ChordInterval
    change h (TopCat.I.homeomorph p.2,
        boundaryInclusion (boundaryArc ((Q).beginAngle i) ((Q).endAngle i) p.1)) =
      k i (TopCat.I.homeomorph p.2, r p.1)
    rw [hr, ← hbase, he]
    have hv : vo i p.1 = v i (r p.1) := by
      by_cases hi : i = 0 <;> simp [selectedOrientedEndBoundary, r, hi, reverseChord_apply]
    rw [hv]
    exact (ChordBoundarySection.prism_apply _ _ _).symm
  change roundGraphWindingLinear G φ (u.normalizedPolygonClassWithLabels L S) = _
  unfold roundGraphWindingLinear
  rw [u.winding_normalizedPolygonClass (η := roundWindingCocycle (E := E)) L S
    (roundDeterminantZero (E := E)) f H h hS (fun i ↦ TopCat.ofHom (v i)) k hE,
    (Q).winding_fundamentalChain (roundWindingCocycle (E := E)) w, roundWindingCocycle_class,
    complexLineSectionWinding, ModuleCat.comp_apply, complexLineThomWinding]
  rfl

end JainFirst.Unconditional.Polygon.Index
