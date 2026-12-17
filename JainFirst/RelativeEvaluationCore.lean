module

public import JainFirst.BackgroundBraneCore
public import TauCeti.Algebra.Homology.HomotopyCofiber
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Relative classes with labelled boundary and chord ends

Take the mapping cone of the sum of the inclusions of the singular chains of
the boundary labels. A surface with ends has a degree-two class modulo cone
boundaries. Its differential records the end paths and their labelled endpoints.
An arc on a boundary label contributes its chain with a minus sign in the cone.
Matching oriented ends cancel on addition. Closed relative disc classes enter via
the cone of the corresponding single inclusion.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits TauCeti
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace JainFirst

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Ch" => ChainComplex (ModuleCat ℤ) ℕ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
local notation "Cᵣ" P => TopPair.singularChainComplex P Zₘ
local notation "H₂" X => HomologicalComplex.homology (Cₛ X) 2

section

variable {ι : Type} (X : TopCat.{0}) (L : ι → Set X)

/-- The coproduct of the integral chain complexes of the labelled boundary spaces. -/
abbrev labelledChains : Ch := ∐ fun j => Cₛ (TopCat.of (L j))

private abbrev pairInclusion (j : ι) : (Cₛ (TopCat.of (L j))) ⟶ Cₛ X :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (L j)))) Zₘ

/-- Push the chains on each boundary label into the ambient space. -/
def labelledInclusion : labelledChains X L ⟶ Cₛ X :=
  Sigma.desc (pairInclusion X L)

/-- The relative chain complex in which repeated or intersecting boundary labels stay distinct. -/
abbrev polygonComplex : Ch := homotopyCofiber (labelledInclusion X L)

/-- Degree-two chains modulo boundaries in the labelled relative chain complex. The fibre over
zero under `PolygonClass.boundary` is ordinary degree-two homology of this complex. -/
abbrev PolygonClass : ModuleCat.{0} ℤ := (polygonComplex X L).opcycles 2

end

namespace PolygonClass

variable {ι : Type} {X : TopCat.{0}} (L : ι → Set X)

local notation "inc" => pairInclusion X L

/-- A chain on one boundary label, included into the coproduct of boundary chains. -/
def side (j : ι) (n : ℕ) : (Cₛ (TopCat.of (L j))).X n ⟶ (labelledChains X L).X n :=
  (Sigma.ι (fun j => Cₛ (TopCat.of (L j))) j).f n

/-- The class represented by an ambient two-chain and its labelled oriented boundary chains. -/
def ofChains (c : (Cₛ X).X 2) (l : (labelledChains X L).X 1) : PolygonClass X L :=
  let f := labelledInclusion X L
  (polygonComplex X L).pOpcycles 2 (inrX f 2 c - inlX f 1 2 rfl l)

/-- The end data of a class, consisting of ambient end chains and labelled endpoints. -/
def boundary : PolygonClass X L →ₗ[ℤ] (polygonComplex X L).X 1 :=
  ((polygonComplex X L).fromOpcycles 2 1).hom

private lemma cone_d_sub {A B : Ch} (f : A ⟶ B) (c : B.X 2) (l : A.X 1) :
    (homotopyCofiber f).d 2 1 (inrX f 2 c - inlX f 1 2 (by simp) l) =
      inrX f 1 (B.d 2 1 c - f.f 1 l) + inlX f 0 1 (by simp) (A.d 1 0 l) := by
  change d f 2 1 (inrX f 2 c - inlX f 1 2 (by simp) l) = _
  rw [map_sub, ← ModuleCat.comp_apply (inrX f 2),
    ← ModuleCat.comp_apply (inlX f 1 2 (by simp)), inrX_d, inlX_d f 2 1 0 (by simp) (by simp)]
  change inrX f 1 (B.d 2 1 c) - (-inlX f 0 1 (by simp) (A.d 1 0 l) + inrX f 1 (f.f 1 l)) = _
  rw [map_sub]
  abel

/-- The ambient end chain is the boundary of `c` minus the labelled sides pushed into the
ambient space. The other component is the boundary of the labelled sides. -/
theorem boundary_ofChains (c : (Cₛ X).X 2) (l : (labelledChains X L).X 1) :
    boundary L (ofChains L c l) =
      inrX (labelledInclusion X L) 1 ((Cₛ X).d 2 1 c - (labelledInclusion X L).f 1 l) +
        inlX (labelledInclusion X L) 0 1 rfl ((labelledChains X L).d 1 0 l) := by
  rw [boundary, ofChains, ← ModuleCat.comp_apply, p_fromOpcycles]
  exact cone_d_sub _ c l

/-- Summing the ambient chains and labelled side chains of two pieces gives the sum of their
classes. With matching faces in a triangulation along the seam, these are the sewn chains. -/
theorem ofChains_add (c c' : (Cₛ X).X 2) (l l' : (labelledChains X L).X 1) :
    ofChains L (c + c') (l + l') = ofChains L c l + ofChains L c' l' := by
  simp only [ofChains, map_add, map_sub]
  abel

private abbrev pairQuotient (j : ι) : (Cₛ X) ⟶ Cᵣ (TopPair.ofSubset (L j)) :=
  (TopPair.ofSubset (L j)).singularChainComplexπ Zₘ

private theorem hasPrev (j : ℕ) : ∃ i, (ComplexShape.down ℕ).Rel i j := ⟨j + 1, rfl⟩

private def discComparison (j : ι) :
    homotopyCofiber (inc j) ⟶ Cᵣ (TopPair.ofSubset (L j)) :=
  desc (inc j) (pairQuotient L j) (Homotopy.ofEq
    ((TopPair.ofSubset (L j)).singularChainComplexShortComplex Zₘ).zero)

private instance (j : ι) : QuasiIso (discComparison L j) :=
  ShortComplex.ShortExact.quasiIso_homotopyCofiberDesc
    ((TopPair.ofSubset (L j)).shortExact_singularChainComplexShortComplex Zₘ) hasPrev

private def discArrow (j : ι) : Arrow.mk (inc j) ⟶
    Arrow.mk (labelledInclusion X L) :=
  Arrow.homMk' (Sigma.ι (fun j => Cₛ (TopCat.of (L j))) j) (𝟙 _)
    (by simp only [labelledInclusion, Sigma.ι_comp_desc, Category.comp_id])

private def discInclusion (j : ι) : homotopyCofiber (inc j) ⟶ polygonComplex X L :=
  mapArrowHom _ _ hasPrev (discArrow L j)

@[reassoc]
private lemma discInclusion_snd (j : ι) (n : ℕ) :
    (discInclusion L j).f n ≫ sndX (labelledInclusion X L) n = sndX (inc j) n := by
  change (mapArrowHom _ _ hasPrev (discArrow L j)).f n ≫ _ = _
  rw [mapArrowHom_f_sndX]
  exact Category.comp_id _

@[reassoc]
private lemma discInclusion_fst (j : ι) (n : ℕ) :
    (discInclusion L j).f (n + 1) ≫ fstX (labelledInclusion X L) (n + 1) n rfl =
      fstX (inc j) (n + 1) n rfl ≫ side L j n :=
  mapArrowHom_f_fstX _ _ hasPrev (discArrow L j) (n + 1) n rfl

private lemma discComparison_f (j : ι) (n : ℕ) :
    (discComparison L j).f n = sndX (inc j) n ≫ (pairQuotient L j).f n :=
  desc_ofEq_f _ _ _ _

/-- The class of a disc on one label, using the relative homology of its ordinary pair. -/
def disc (j : ι) : (TopPair.ofSubset (L j)).singularHomology Zₘ 2 ⟶ PolygonClass X L :=
  inv (homologyMap (discComparison L j) 2) ≫ homologyMap (discInclusion L j) 2 ≫
    (polygonComplex X L).homologyι 2

/-- Include absolute homology as the classes with no boundary sides or ends. -/
def absolute : (H₂ X) ⟶ PolygonClass X L :=
  homologyMap (inr (labelledInclusion X L)) 2 ≫ (polygonComplex X L).homologyι 2

/-- A disc contributes no end data. -/
@[simp]
theorem boundary_disc (j : ι) (z : ↥((TopPair.ofSubset (L j)).singularHomology Zₘ 2)) :
    boundary L (disc L j z) = 0 := by
  have h : disc L j ≫ (polygonComplex X L).fromOpcycles 2 1 = 0 := by
    simp only [disc, Category.assoc, homologyι_comp_fromOpcycles, comp_zero]
  exact ConcreteCategory.congr_hom h z

set_option backward.isDefEq.respectTransparency false in
/-- If the entire boundary of a two-chain lies on one label, taking its ordinary relative
homology class and then including it as a disc gives the class of the same labelled chains. -/
theorem disc_ofChains (j : ι) (c : (Cₛ X).X 2) (l : (Cₛ (TopCat.of (L j))).X 1)
    (h : (Cₛ X).d 2 1 c =
      ((TopPair.ofSubset (L j)).singularChainComplexShortComplex Zₘ).f.f 1 l) :
    let P := TopPair.ofSubset (L j)
    ∃ z : (Cᵣ P).cycles 2,
      (Cᵣ P).iCycles 2 z = (P.singularChainComplexπ Zₘ).f 2 c ∧
        disc L j ((Cᵣ P).homologyπ 2 z) = ofChains L c (side L j 1 l) := by
  dsimp only
  change (Cₛ X).d 2 1 c = (inc j).f 1 l at h
  let P := TopPair.ofSubset (L j)
  let A := Cₛ (TopCat.of (L j))
  let i := inc j
  let f := labelledInclusion X L
  let t : (homotopyCofiber i).X 2 := inrX i 2 c - inlX i 1 2 (by simp) l
  have hl : A.d 1 0 l = 0 := by
    have hex := (shortExact_iff_degreewise_shortExact _).1
      (P.shortExact_singularChainComplexShortComplex Zₘ) 0
    have hm : Mono (i.f 0) := hex.mono_f
    apply (ModuleCat.mono_iff_injective _).mp hm
    have hd := ConcreteCategory.congr_hom (i.comm 1 0) l
    change (Cₛ X).d 1 0 (i.f 1 l) = i.f 0 (A.d 1 0 l) at hd
    rw [← h, (Cₛ X).d_comp_d_apply] at hd
    rw [← hd, map_zero]
  have ht : (homotopyCofiber i).d 2 1 t = 0 := by
    rw [show t = _ from rfl, cone_d_sub, h, sub_self, hl, map_zero, map_zero, add_zero]
  let y := (homotopyCofiber i).moduleCatCyclesMk t 1 (by simp) ht
  let q := discComparison L j
  let g := discInclusion L j
  refine ⟨cyclesMap q 2 y, ?_, ?_⟩
  · rw [← ModuleCat.comp_apply, cyclesMap_i, ModuleCat.comp_apply, iCycles_moduleCatCyclesMk]
    change (discComparison L j).f 2 t = _
    rw [discComparison_f, ModuleCat.comp_apply]
    congr 1
    change sndX i 2 (inrX i 2 c - inlX i 1 2 (by simp) l) = c
    rw [map_sub, ← ModuleCat.comp_apply (inrX i 2),
      ← ModuleCat.comp_apply (inlX i 1 2 (by simp)), inrX_sndX, inlX_sndX]
    exact sub_zero _
  · have hcomp : homologyMap q 2 ≫ disc L j =
        homologyMap g 2 ≫ (polygonComplex X L).homologyι 2 := by
      change homologyMap q 2 ≫ inv (homologyMap q 2) ≫ _ = _
      rw [IsIso.hom_inv_id_assoc]
    have hz : (Cᵣ P).homologyπ 2 (cyclesMap q 2 y) =
        homologyMap q 2 ((homotopyCofiber i).homologyπ 2 y) :=
      ConcreteCategory.congr_hom (homologyπ_naturality q 2).symm y
    rw [hz, ← ModuleCat.comp_apply, hcomp, ← ModuleCat.comp_apply,
      homologyπ_naturality_assoc, homology_π_ι, cyclesMap_i_assoc, ModuleCat.comp_apply,
      iCycles_moduleCatCyclesMk]
    have hr : inrX i 2 ≫ g.f 2 = inrX f 2 := by
      change inrX i 2 ≫ (mapArrowHom i f hasPrev (discArrow L j)).f 2 = _
      rw [inrX_mapArrowHom_f]
      exact Category.id_comp _
    have hs : inlX i 1 2 (by simp) ≫ g.f 2 = side L j 1 ≫ inlX f 1 2 (by simp) :=
      inlX_mapArrowHom_f _ _ hasPrev (discArrow L j) 1 2 (by simp)
    change (polygonComplex X L).pOpcycles 2 (g.f 2 t) = _
    change _ = (polygonComplex X L).pOpcycles 2
      (inrX f 2 c - inlX f 1 2 (by simp) (side L j 1 l))
    congr 1
    change g.f 2 (inrX i 2 c - inlX i 1 2 (by simp) l) = _
    rw [map_sub]
    exact congrArg₂ (· - ·) (ConcreteCategory.congr_hom hr c) (ConcreteCategory.congr_hom hs l)

/-- Sew two polygons along an end whose contributions have opposite orientations. For strips,
take `a` to be the negated incoming chord, `s` the middle chord and `b` the outgoing chord. -/
theorem glue_along_end {M : ModuleCat.{0} ℤ} (w : PolygonClass X L →ₗ[ℤ] M)
    (u v : PolygonClass X L) (a s b : (polygonComplex X L).X 1)
    (hu : boundary L u = a + s) (hv : boundary L v = b - s) :
    boundary L (u + v) = a + b ∧ w (u + v) = w u + w v := by
  refine ⟨?_, map_add w u v⟩
  rw [map_add, hu, hv]
  abel

/-- Attach a disc to a boundary label. The chord ends are unchanged and the disc evaluation
adds to the weight of the strip or polygon. -/
theorem attach_disc {M : ModuleCat.{0} ℤ} (w : PolygonClass X L →ₗ[ℤ] M)
    (u : PolygonClass X L) (j : ι)
    (z : ↥((TopPair.ofSubset (L j)).singularHomology Zₘ 2)) :
    boundary L (u + disc L j z) = boundary L u ∧
      w (u + disc L j z) = w u + w (disc L j z) := by
  exact ⟨by rw [map_add, boundary_disc, add_zero], map_add w _ _⟩

private abbrev cochain {M : ModuleCat.{0} ℤ} {C : Ch}
    (x : (C.linearYonedaObj ℤ M).cycles 2) : C.X 2 ⟶ M :=
  (C.linearYonedaObj ℤ M).iCycles 2 x

private lemma exists_cochain_representatives {M : ModuleCat.{0} ℤ}
    {χ : CohomologyTwo M X} (j : ι) (β : BackgroundBrane (TopPair.ofSubset (L j)) M χ)
    (x : (X.singularCochainComplex Zₘ ℤ M).cycles 2)
    (hx : (X.singularCochainComplex Zₘ ℤ M).homologyπ 2 x = χ) :
    let P := TopPair.ofSubset (L j)
    ∃ y : (P.singularCochainComplex Zₘ ℤ M).cycles 2,
      (P.singularCochainComplex Zₘ ℤ M).homologyπ 2 y = β.val ∧
      ∃ u : (Cₛ X).X 1 ⟶ M,
        (Cₛ X).d 2 1 ≫ u = cochain (C := Cₛ X) x -
          (pairQuotient L j).f 2 ≫ cochain (C := Cᵣ P) y := by
  dsimp only
  let P := TopPair.ofSubset (L j)
  obtain ⟨y, hy⟩ := (P.singularCochainComplex Zₘ ℤ M).moduleCat_homologyπ_surjective 2 β.val
  let q : P.singularCochainComplex Zₘ ℤ M ⟶ X.singularCochainComplex Zₘ ℤ M :=
    (P.singularCochainComplexShortComplex Zₘ ℤ M).f
  have hq : (X.singularCochainComplex Zₘ ℤ M).homologyπ 2 (cyclesMap q 2 y) = χ := by
    rw [← ModuleCat.comp_apply, ← homologyπ_naturality, ModuleCat.comp_apply, hy]
    exact β.property
  obtain ⟨u, hu⟩ := ((X.singularCochainComplex Zₘ ℤ M).moduleCat_homologyπ_eq_iff
    (n := 2) (m := 1) (by simp) x (cyclesMap q 2 y)).mp (hx.trans hq.symm)
  refine ⟨y, hy, u, ?_⟩
  rw [ChainComplex.linearYonedaObj_d_apply, ← ModuleCat.comp_apply, cyclesMap_i] at hu
  exact hu

private def labelCochain {M : ModuleCat.{0} ℤ} (n : ℕ)
    (a : ∀ j, (Cₛ (TopCat.of (L j))).X n ⟶ M) : (labelledChains X L).X n ⟶ M :=
  inv (sigmaComparison (eval _ _ n) (fun j => Cₛ (TopCat.of (L j)))) ≫ Sigma.desc a

private lemma side_labelCochain {M : ModuleCat.{0} ℤ} (n : ℕ)
    (a : ∀ j, (Cₛ (TopCat.of (L j))).X n ⟶ M) (j : ι) :
    side L j n ≫ labelCochain L n a = a j := by
  let C (j : ι) := Cₛ (TopCat.of (L j))
  change (eval _ _ n).map (Sigma.ι C j) ≫
    inv (sigmaComparison (eval _ _ n) C) ≫ Sigma.desc a = a j
  rw [map_ι_comp_inv_sigmaComparison_assoc, Sigma.ι_comp_desc]

private lemma side_ext {M : ModuleCat.{0} ℤ} (n : ℕ) {f g : (labelledChains X L).X n ⟶ M}
    (h : ∀ j, side L j n ≫ f = side L j n ≫ g) : f = g := by
  rw [← cancel_epi (sigmaComparison (eval _ _ n) (fun j => Cₛ (TopCat.of (L j))))]
  apply Sigma.hom_ext
  intro j
  simp only [ι_comp_sigmaComparison_assoc]
  exact h j

@[reassoc]
private lemma side_labelledInclusion (j : ι) (n : ℕ) :
    side L j n ≫ (labelledInclusion X L).f n = (inc j).f n := by
  rw [side, ← comp_f, labelledInclusion, Sigma.ι_comp_desc]

private lemma cochain_evaluation {M : ModuleCat.{0} ℤ} {K K' R : Ch} (f : K ⟶ K') (g : K ⟶ R)
    (w : K'.opcycles 2 ⟶ M) (y : (R.linearYonedaObj ℤ M).cycles 2) (u : K.X 1 ⟶ M)
    (h : f.f 2 ≫ K'.pOpcycles 2 ≫ w = g.f 2 ≫ cochain y + K.d 2 1 ≫ u) :
    homologyMap f 2 ≫ K'.homologyι 2 ≫ w =
      homologyMap g 2 ≫ ChainComplex.kronecker ℤ R M 2 ((R.linearYonedaObj ℤ M).homologyπ 2 y) := by
  rw [← cancel_epi (K.homologyπ 2), homologyπ_naturality_assoc, homology_π_ι_assoc,
    cyclesMap_i_assoc, h, Preadditive.comp_add, iCycles_d_assoc, zero_comp, add_zero,
    homologyπ_naturality_assoc, ChainComplex.kronecker_homologyπ]
  change _ = cyclesMap g 2 ≫ R.iCycles 2 ≫ cochain y
  rw [cyclesMap_i_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The absolute and single-brane evaluations extend to one linear evaluation on labelled
polygon classes. Compatible cochain representatives determine the mixed evaluation and its
normalization on the open ends. -/
theorem exists_evaluation {M : ModuleCat.{0} ℤ} {χ : CohomologyTwo M X}
    (β : ∀ j, BackgroundBrane (TopPair.ofSubset (L j)) M χ) :
    ∃ w : PolygonClass X L →ₗ[ℤ] M,
      (∀ z : ↥(H₂ X), w (absolute L z) = (X.singularKronecker ℤ 2 χ).hom z) ∧
      ∀ (j : ι) (z : ↥((TopPair.ofSubset (L j)).singularHomology Zₘ 2)),
        w (disc L j z) = (β j).evaluate z := by
  classical
  obtain ⟨x, hx⟩ := (X.singularCochainComplex Zₘ ℤ M).moduleCat_homologyπ_surjective 2 χ
  choose y hy u hu using fun j => exists_cochain_representatives L j (β j) x hx
  let b := cochain (C := Cₛ X) x
  let a := labelCochain L 1 (fun j => (inc j).f 1 ≫ u j)
  let f := labelledInclusion X L
  let k : (polygonComplex X L).X 2 ⟶ M := sndX f 2 ≫ b + fstX f 2 1 (by simp) ≫ a
  have hab : (labelledChains X L).d 2 1 ≫ a = f.f 2 ≫ b := by
    apply side_ext L 2
    intro j
    have hcomp : inc j ≫ pairQuotient L j = 0 :=
      ((TopPair.ofSubset (L j)).singularChainComplexShortComplex Zₘ).zero
    have hzero : (inc j).f 2 ≫ (pairQuotient L j).f 2 = 0 := by
      rw [← comp_f, hcomp, zero_f]
    change _ = side L j 2 ≫ (labelledInclusion X L).f 2 ≫ b
    rw [side_labelledInclusion_assoc]
    have hbc : b = (Cₛ X).d 2 1 ≫ u j + (pairQuotient L j).f 2 ≫ cochain (y j) :=
      sub_eq_iff_eq_add.mp (hu j).symm
    rw [hbc, Preadditive.comp_add, ← Category.assoc ((inc j).f 2) ((pairQuotient L j).f 2),
      hzero, zero_comp, add_zero]
    change (Sigma.ι (fun j => Cₛ (TopCat.of (L j))) j).f 2 ≫ _ = _
    rw [Hom.comm_assoc, show (Sigma.ι (fun j => Cₛ (TopCat.of (L j))) j).f 1 =
      side L j 1 from rfl, show a = _ from rfl, side_labelCochain,
      (inc j).comm_assoc]
  have hb : (Cₛ X).d 3 2 ≫ b = 0 := ChainComplex.d_comp_linearYonedaObj_iCycles 2 3 x
  have hk : (polygonComplex X L).d 3 2 ≫ k = 0 := by
    change d f 3 2 ≫ (sndX f 2 ≫ b + fstX f 2 1 rfl ≫ a) = 0
    rw [Preadditive.comp_add, d_sndX_assoc f 3 2 rfl, d_fstX_assoc f 3 2 1 rfl rfl,
      Preadditive.add_comp, Preadditive.neg_comp, Category.assoc, Category.assoc,
      Category.assoc, hb, hab, comp_zero, add_zero, add_neg_cancel]
  let w := (polygonComplex X L).descOpcycles k 3 (by simp) hk
  refine ⟨w.hom, ?_, ?_⟩
  · have h := cochain_evaluation (K' := polygonComplex X L) (inr f) (𝟙 _) w x 0 (by
      change inrX f 2 ≫ (polygonComplex X L).pOpcycles 2 ≫
        (polygonComplex X L).descOpcycles k 3 (by simp) hk = 𝟙 _ ≫ b + (Cₛ X).d 2 1 ≫ 0
      rw [p_descOpcycles]
      dsimp only [k]
      rw [Preadditive.comp_add, inrX_sndX_assoc, inrX_fstX_assoc f 2 1 (by simp),
        zero_comp, add_zero, Category.id_comp, comp_zero, add_zero])
    rw [homologyMap_id, Category.id_comp] at h
    intro z
    rw [TopCat.singularKronecker_def, ← hx]
    exact ConcreteCategory.congr_hom h z
  · intro j z
    let P := TopPair.ofSubset (L j)
    let i := inc j
    let q := discComparison L j
    let g := discInclusion L j
    let yj := cochain (C := Cᵣ P) (y j)
    have he : g.f 2 ≫ k = q.f 2 ≫ yj + (homotopyCofiber (inc j)).d 2 1 ≫
        sndX i 1 ≫ u j := by
      have hside : side L j 1 ≫ a = i.f 1 ≫ u j :=
        side_labelCochain L 1 _ j
      have hbc : b = (pairQuotient L j).f 2 ≫ yj + (Cₛ X).d 2 1 ≫ u j := by
        rw [add_comm]
        exact sub_eq_iff_eq_add.mp (hu j).symm
      change (discInclusion L j).f 2 ≫ (sndX f 2 ≫ b + fstX f 2 1 (by simp) ≫ a) = _
      have hd : (homotopyCofiber (inc j)).d 2 1 ≫ sndX i 1 ≫ u j =
          fstX i 2 1 (by simp) ≫ i.f 1 ≫ u j + sndX i 2 ≫ (Cₛ X).d 2 1 ≫ u j := by
        change d i 2 1 ≫ sndX i 1 ≫ u j = _
        rw [d_sndX_assoc i 2 1 (by simp), Preadditive.add_comp, Category.assoc, Category.assoc]
      rw [Preadditive.comp_add, discInclusion_snd_assoc, discInclusion_fst_assoc L j 1,
        hside, hbc, Preadditive.comp_add, discComparison_f, Category.assoc, hd]
      rw [add_assoc, add_comm (sndX (inc j) 2 ≫ (Cₛ X).d 2 1 ≫ u j)]
      rfl
    have h := cochain_evaluation g q w (y j) (sndX i 1 ≫ u j) (by
      change g.f 2 ≫ (polygonComplex X L).pOpcycles 2 ≫
        (polygonComplex X L).descOpcycles k 3 (by simp) hk = _
      rw [p_descOpcycles, he])
    have h' : disc L j ≫ w = P.singularKronecker ℤ 2 (β j).val := by
      rw [TopPair.singularKronecker_def, ← hy j]
      change inv (homologyMap q 2) ≫ (homologyMap g 2 ≫ (polygonComplex X L).homologyι 2) ≫ w = _
      rw [Category.assoc, h, IsIso.inv_hom_id_assoc]
    exact ConcreteCategory.congr_hom h' z

/-- Choose a common evaluation for the labelled branes. Use this choice for every piece in
a gluing, including the normalization at their chord ends. -/
def evaluate {M : ModuleCat.{0} ℤ} {χ : CohomologyTwo M X}
    (β : ∀ j, BackgroundBrane (TopPair.ofSubset (L j)) M χ) : PolygonClass X L →ₗ[ℤ] M :=
  (exists_evaluation L β).choose

/-- The chosen polygon evaluation restricts to the absolute Kronecker pairing. -/
theorem evaluate_absolute {M : ModuleCat.{0} ℤ} {χ : CohomologyTwo M X}
    (β : ∀ j, BackgroundBrane (TopPair.ofSubset (L j)) M χ) (z : ↥(H₂ X)) :
    evaluate L β (absolute L z) = (X.singularKronecker ℤ 2 χ).hom z :=
  (exists_evaluation L β).choose_spec.1 z

/-- The chosen polygon evaluation restricts to the brane evaluation on every disc class. -/
theorem evaluate_disc {M : ModuleCat.{0} ℤ} {χ : CohomologyTwo M X}
    (β : ∀ j, BackgroundBrane (TopPair.ofSubset (L j)) M χ) (j : ι)
    (z : ↥((TopPair.ofSubset (L j)).singularHomology Zₘ 2)) :
    evaluate L β (disc L j z) = (β j).evaluate z :=
  (exists_evaluation L β).choose_spec.2 j z

end PolygonClass

end JainFirst
