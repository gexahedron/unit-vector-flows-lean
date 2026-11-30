module

public import JainFirst.Floer.V5.Coefficients
public import JainFirst.Floer.V3.Cards.NormalizationWinding
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V5.Coefficients
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V3.Cards.NormalizationWinding
import all JainFirst.RelativeEvaluation
import all Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import all TauCeti.Topology.Category.TopPair
import all JainFirst.Floer.Cards.ClassInvariant2Map

/-!
# Winding on the actual placed universal side

The V3 mapping-cone construction applies unchanged to the placed family. A closed
integral cocycle on its universal side gives a character on every decorated class and
vanishes on every source class. The disc formula identifies it with the connecting
class, so cocycle transport also transports all disc windings.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits TauCeti
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace JainFirst.Floer.V5

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

/-- Winding is represented on every universal side and vanishes on every source class. -/
def UniversalBoundaryWinding {V E : Type} [Fintype E]
    (G : Graph V E) (g : TorusPlacement E)
    (ν : HybridClass (G := G) (g := g) →+ (Dart E → ℤ))
    (ω : ∀ _i : Dart E, (Cₛ (TopCat.of (placedLabels G g .torus))).X 1 ⟶ Zₘ) : Prop :=
  (∀ c l i, ν (PolygonClass.ofChains (X := TopCat.of (Dart E → UnitSphere))
    (decoratedLabels G g) c l) i = ω i ((universalSide G g).f 1 l)) ∧
    ∀ B, ν (sourceClassMap G g B) = 0

variable {V E : Type} [Fintype E]
  (G : Graph V E) (g : TorusPlacement E)

local notation "Xₐ" => TopCat.of (Dart E → UnitSphere)

/-- Actual side-chain winding vanishes on every absolute class. -/
theorem universalBoundaryWinding_absolute
    {ν : PolygonClass Xₐ (decoratedLabels G g) →+
      (Dart E → ℤ)}
    {ω : ∀ _i : Dart E, (Cₛ (TopCat.of (placedLabels G g .torus))).X 1 ⟶ Zₘ}
    (hν : UniversalBoundaryWinding G g ν ω)
    (B : (Cₛ Xₐ).homology 2) :
    ν (PolygonClass.absolute (X := Xₐ) (decoratedLabels G g) B) = 0 := by
  obtain ⟨z, rfl⟩ := (Cₛ Xₐ).moduleCat_homologyπ_surjective 2 B
  rw [V3.polygonClass_absolute_of_cycle]
  ext i
  rw [hν.1]
  simp

private theorem sideCocycle_closed
    (ω : ∀ _i : Dart E, (Cₛ (TopCat.of (placedLabels G g .torus))).X 1 ⟶ Zₘ)
    (hω : ∀ i, (Cₛ (TopCat.of (placedLabels G g .torus))).d 2 1 ≫ ω i = 0)
    (i : Dart E) :
    (polygonComplex Xₐ (decoratedLabels G g)).d 3 2 ≫
      (-fstX (labelledInclusion Xₐ (decoratedLabels G g)) 2 1 (by simp) ≫
        (universalSide G g).f 1 ≫ ω i) = 0 := by
  rw [Preadditive.comp_neg]
  change -((homotopyCofiber.d
    (labelledInclusion Xₐ (decoratedLabels G g)) 3 2 ≫
      fstX _ 2 1 (by simp)) ≫ (universalSide G g).f 1 ≫ ω i) = 0
  rw [d_fstX _ 3 2 1 (by simp) (by simp), Preadditive.neg_comp, neg_neg, Category.assoc,
    ← Hom.comm_assoc, hω i, comp_zero, comp_zero]

/-- The universal side cocycle descends through the actual polygon boundary relations. -/
def normalizationBoundaryWinding
    (ω : ∀ _i : Dart E, (Cₛ (TopCat.of (placedLabels G g .torus))).X 1 ⟶ Zₘ)
    (hω : ∀ i, (Cₛ (TopCat.of (placedLabels G g .torus))).d 2 1 ≫ ω i = 0) :
    PolygonClass Xₐ (decoratedLabels G g) →+
      (Dart E → ℤ) :=
  AddMonoidHom.pi fun i ↦
    ((polygonComplex Xₐ (decoratedLabels G g)).descOpcycles
      (-fstX (labelledInclusion Xₐ (decoratedLabels G g)) 2 1 (by simp) ≫
        (universalSide G g).f 1 ≫ ω i) 3 (by simp) 
        (sideCocycle_closed G g ω hω i)).hom.toAddMonoidHom

/-- On every representative, winding is the evaluation of its actual universal side. -/
theorem normalizationBoundaryWinding_ofChains
    (ω : ∀ _i : Dart E, (Cₛ (TopCat.of (placedLabels G g .torus))).X 1 ⟶ Zₘ)
    (hω : ∀ i, (Cₛ (TopCat.of (placedLabels G g .torus))).d 2 1 ≫ ω i = 0)
    (c : (Cₛ Xₐ).X 2)
    (l : (labelledChains Xₐ (decoratedLabels G g)).X 1)
    (i : Dart E) :
    normalizationBoundaryWinding G g ω hω
      (PolygonClass.ofChains (X := Xₐ) (decoratedLabels G g) c l) i =
      ω i ((universalSide G g).f 1 l) := by
  let f := labelledInclusion Xₐ (decoratedLabels G g)
  change ((polygonComplex Xₐ (decoratedLabels G g)).descOpcycles _ 3 (by simp) _)
    ((polygonComplex Xₐ (decoratedLabels G g)).pOpcycles 2 _) = _
  rw [← ModuleCat.comp_apply, p_descOpcycles]
  change -((ω i) ((universalSide G g).f 1
    (fstX f 2 1 (by simp) (inrX f 2 c - inlX f 1 2 (by simp) l)))) = _
  rw [map_sub, ← ModuleCat.comp_apply (inrX f 2), inrX_fstX,
    ← ModuleCat.comp_apply (inlX f 1 2 (by simp)), inlX_fstX]
  simp

private theorem universalSide_sourceMap :
    PolygonClass.labelledMap (X := Xₐ) (Y := Xₐ) (placedLabels G g) (decoratedLabels G g)
      (𝟙 Xₐ) some (fun _ _ h ↦ h) ≫
        universalSide G g = 0 := by
  apply Sigma.hom_ext
  intro X
  simp [PolygonClass.labelledMap, universalSide]

/-- The constructed winding vanishes on every source class, including classes with ends. -/
theorem normalizationBoundaryWinding_source
    (ω : ∀ _i : Dart E, (Cₛ (TopCat.of (placedLabels G g .torus))).X 1 ⟶ Zₘ)
    (hω : ∀ i, (Cₛ (TopCat.of (placedLabels G g .torus))).d 2 1 ≫ ω i = 0)
    (B : PolygonClass Xₐ (placedLabels G g)) :
    normalizationBoundaryWinding G g ω hω (sourceClassMap G g B) = 0 := by
  obtain ⟨c, l, rfl⟩ := V3.polygonClass_exists_ofChains (X := Xₐ) (placedLabels G g) B
  ext i
  change normalizationBoundaryWinding G g ω hω
    (PolygonClass.map (X := Xₐ) (Y := Xₐ)
      _ _ _ _ _ (PolygonClass.ofChains (X := Xₐ) _ c l)) i = 0
  rw [PolygonClass.map_ofChains, normalizationBoundaryWinding_ofChains]
  have h := congrArg (fun f ↦ f.f 1) (universalSide_sourceMap G g)
  have hz := ConcreteCategory.congr_hom h l
  change (universalSide G g).f 1
    ((PolygonClass.labelledMap (placedLabels G g) (decoratedLabels G g)
      (𝟙 Xₐ) some (fun _ _ h ↦ h)).f 1 l) = 0 at hz
  rw [hz, map_zero]

/-- Every cocycle family has the required extension to all decorated polygon classes. -/
theorem UniversalBoundaryWinding_holds
    (ω : ∀ _i : Dart E, (Cₛ (TopCat.of (placedLabels G g .torus))).X 1 ⟶ Zₘ)
    (hω : ∀ i, (Cₛ (TopCat.of (placedLabels G g .torus))).d 2 1 ≫ ω i = 0) :
    UniversalBoundaryWinding G g (normalizationBoundaryWinding G g ω hω) ω :=
  ⟨normalizationBoundaryWinding_ofChains G g ω hω,
    normalizationBoundaryWinding_source G g ω hω⟩

/-- The actual universal winding on an included disc is its coordinate boundary period. -/
private theorem universalBoundaryWinding_disc
    (ν : HybridClass (G := G) (g := g) →+ (Dart E → ℤ))
    (ω : ∀ _i : Dart E, (Cₛ (TopCat.of (placedLabels G g .torus))).X 1 ⟶ Zₘ)
    (hν : UniversalBoundaryWinding G g ν ω)
    (i : Dart E) (period : (Cₛ (TopCat.of (placedLabels G g .torus))).homology 1 ⟶ Zₘ)
    (hperiod : (Cₛ (TopCat.of (placedLabels G g .torus))).iCycles 1 ≫ ω i =
      (Cₛ (TopCat.of (placedLabels G g .torus))).homologyπ 1 ≫ period)
    (B : DiscClass (placedLabels G g .torus)) :
    ν ((PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
      (decoratedLabels G g) none).hom B) i =
      period
        ((TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
          (placedLabels G g .torus)).singularHomologyδ Zₘ 2 1 (by simp) B) := by
  let P := TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
    (placedLabels G g .torus)
  let A := Cₛ P.snd
  let R := P.singularChainComplex Zₘ
  obtain ⟨z, hz⟩ := A.moduleCat_homologyπ_surjective 1 (P.singularHomologyδ Zₘ 2 1 (by simp) B)
  have hS := P.shortExact_singularChainComplexShortComplex Zₘ
  obtain ⟨c, r, hc, hq, hr⟩ :=
    hS.moduleCat_exists_d_eq_of_δ_eq 2 1 (by simp) B z hz.symm
  obtain ⟨r', hr', hd⟩ := PolygonClass.disc_ofChains
    (X := TopCat.of (Dart E → UnitSphere)) (decoratedLabels G g) none c
    (A.iCycles 1 z) hc
  have heq : r' = r := R.moduleCat_iCycles_injective 2 (hr'.trans hq)
  rw [heq] at hd
  have hrR : R.homologyπ 2 r = B := hr
  have hd' : PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
      (decoratedLabels G g) none B =
        PolygonClass.ofChains (X := TopCat.of (Dart E → UnitSphere)) (decoratedLabels G g) c
          (PolygonClass.side (X := TopCat.of (Dart E → UnitSphere))
            (decoratedLabels G g) none 1 (A.iCycles 1 z)) :=
    (congrArg (PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
      (decoratedLabels G g) none) hrR).symm.trans hd
  rw [hd', hν.1]
  have hs : PolygonClass.side (X := TopCat.of (Dart E → UnitSphere)) (decoratedLabels G g) none 1 ≫
      (universalSide G g).f 1 = 𝟙 (A.X 1) := by
    rw [PolygonClass.side, ← comp_f, universalSide, Sigma.ι_comp_desc]
    rfl
  rw [← ModuleCat.comp_apply (PolygonClass.side
    (X := TopCat.of (Dart E → UnitSphere)) (decoratedLabels G g) none 1), hs]
  have hp := ConcreteCategory.congr_hom hperiod z
  exact hp.trans (congrArg (period) hz)

end JainFirst.Floer.V5
