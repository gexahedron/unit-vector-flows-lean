module

public import JainFirst.Floer.UnaryFilledPolygonOfStrip
public import JainFirst.NativeInterface.V2.Milestones
public import JainFirst.Floer.Cards.ClassInvariant2Sides
import all JainFirst.NativeInterface.V2.NormalizedActualUnaryStripConversion
import all JainFirst.Floer.UnaryStripOfFilledPolygon
public import JainFirst.Floer.UnaryStripExpandedHomeomorph
public import JainFirst.Floer.UnaryStripExpandedSides
import all JainFirst.Floer.NormalizedUnarySquare
import all JainFirst.Floer.Cards.ClassInvariant2Sides
import all JainFirst.Floer.UnaryFilledPolygonOfStrip

public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : Geometry (form := form) L)
  (a b : O) {input output : D.Generators a b}
  (d : PolygonDomain 1) (u : Strip input output)

local notation "Q" => UnaryStrip.polygonData (D.pairData a b) d
local notation "P" => explicitPolygonExpansion Q
local notation "chords" => unaryEndPaths input output

/-- Fill the existing strip in the expanded unary disc. Its normalized
labelled class is the literal queried strip class. -/
theorem exists_filledPolygonWithLabels_ofStrip (ha : IsClosed (L a)) (hb : IsClosed (L b)) :
    ∃ F : FilledPolygon P (L ∘ ![b,a]) chords,
      F.map = filledPolygonMapOfStrip d u ∧
      F.map.comp (expandedUnaryStripSlice d) = u.map ∧
      F.normalizedPolygonClassWithLabels L ![b,a] = stripClassWithLabels D a b u := by
  let F₀ := filledPolygonOfStrip d u ha hb
  let he := (unarySideSets_eq_labels (L := L) a b).symm
  let F := cast (congrArg (fun A ↦ FilledPolygon P A chords) he) F₀
  have hF : F.map = F₀.map := (castUnaryFilled_readback d he F₀).1
  have hMap : F.map.comp (expandedUnaryStripSlice d) = u.map := by
    rw [hF]
    exact stripOfFilledPolygon_filledPolygonOfStrip_map d u ha hb
  exact ⟨F, hF, hMap, normalizedActualUnaryClass_eq_stripClassWithLabels D a b d F u hMap.symm⟩

end JainFirst.NativeInterface.V2

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (D : StripData form) (d : PolygonDomain 1)

local notation "P" => explicitPolygonExpansion (polygonData D d)
local notation "Q" => expandedUnaryStripHomeomorph D d

/-- Each counterclockwise expanded side arc is exactly the corresponding
compact strip side under a homeomorphic change of parameter. -/
theorem exists_expandedUnaryStripSide_reparam (b : Bool) :
    ∃ e : ChordInterval ≃ₜ ChordInterval,
      e 0 = (if b then 1 else 0) ∧ e 1 = (if b then 0 else 1) ∧
      ∀ t, Q (e t, if b then chordFinish else chordStart) =
        ((P).sideParam (if b then 0 else 1) t : closedDisc) := by
  let i : Fin 2 := if b then 0 else 1
  let side := if b then chordFinish else chordStart
  have hSide (s : ChordInterval) : Q (s, side) ∈ (P).sideSet i := by
    rw [expandedUnaryStripHomeomorph_apply]
    cases b
    · exact (expandedUnaryStripSlice_sides D d s).1
    · exact (expandedUnaryStripSlice_sides D d s).2
  let U : ChordInterval → (P).sideSet i := fun s ↦ ⟨Q (s, side), hSide s⟩
  let V := (P).sideHomeomorph i
  have hV (s : ChordInterval) : V s = (P).sideParam i s := rfl
  let f := V.symm ∘ U
  have hf : Continuous f := V.symm.continuous.comp
    (((Q).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk hSide)
  have he₀ : f 0 = if b then 1 else 0 := by
    apply V.injective
    change V (V.symm (U 0)) = V (if b then 1 else 0)
    rw [V.apply_symm_apply, hV]
    apply Subtype.ext
    cases b
    · change Q (chordStart, chordStart) = ((P).sideParam 1 0 : closedDisc)
      rw [expandedUnaryStripHomeomorph_apply, expandedUnaryStripSlice_output D d,
        sideParam_initial, show chordStart = 0 from rfl, reflected_zero,
        show (finRotate 2).symm 1 = 0 by decide]
    · change Q (chordStart, chordFinish) = ((P).sideParam 0 1 : closedDisc)
      rw [expandedUnaryStripHomeomorph_apply, expandedUnaryStripSlice_output D d,
        sideParam_terminal, show chordFinish = 1 from rfl, reflected_one]
  have he₁ : f 1 = if b then 0 else 1 := by
    apply V.injective
    change V (V.symm (U 1)) = V (if b then 0 else 1)
    rw [V.apply_symm_apply, hV]
    apply Subtype.ext
    cases b
    · change Q (chordFinish, chordStart) = ((P).sideParam 1 1 : closedDisc)
      rw [expandedUnaryStripHomeomorph_apply, expandedUnaryStripSlice_input D d,
        sideParam_terminal, show chordStart = 0 from rfl]
    · change Q (chordFinish, chordFinish) = ((P).sideParam 0 0 : closedDisc)
      rw [expandedUnaryStripHomeomorph_apply, expandedUnaryStripSlice_input D d,
        sideParam_initial, show (finRotate 2).symm 0 = 1 by decide, show chordFinish = 1 from rfl]
  have hInj : Injective f := by
    intro x y h
    exact congrArg Prod.fst ((Q).injective (congrArg Subtype.val (V.symm.injective h)))
  have hSurj : Surjective f := by
    intro t
    let fl := fun s : ChordInterval ↦ (f s : ℝ)
    let : PreconnectedSpace ChordInterval :=
      Subtype.preconnectedSpace (convex_Icc (0 : ℝ) 1).isPreconnected
    have hConn : IsPreconnected (range fl) := isPreconnected_range (continuous_subtype_val.comp hf)
    have ht₀ : (0 : ℝ) ∈ range fl := by
      cases b
      · exact ⟨0, congrArg Subtype.val he₀⟩
      · exact ⟨1, congrArg Subtype.val he₁⟩
    have ht₁ : (1 : ℝ) ∈ range fl := by
      cases b
      · exact ⟨1, congrArg Subtype.val he₁⟩
      · exact ⟨0, congrArg Subtype.val he₀⟩
    obtain ⟨x, hx⟩ : (t : ℝ) ∈ range fl := hConn.ordConnected.out ht₀ ht₁ t.property
    exact ⟨x, Subtype.ext hx⟩
  let e : ChordInterval ≃ₜ ChordInterval :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hInj, hSurj⟩) hf
  refine ⟨e.symm, e.symm_apply_eq.mpr ?_, e.symm_apply_eq.mpr ?_, fun t ↦ ?_⟩
  · cases b
    · exact he₀.symm
    · exact he₁.symm
  · cases b
    · exact he₁.symm
    · exact he₀.symm
  · have h := e.apply_symm_apply t
    change V.symm (U (e.symm t)) = t at h
    exact congrArg Subtype.val ((V.symm_apply_eq.mp h).trans (hV t))

end JainFirst.Floer.UnaryStrip
