module

public import JainFirst.Unconditional.Extraction.StripChain
public import JainFirst.NativeInterface.V2.Rigid
import all JainFirst.NativeInterface.V2.Rigid
import all JainFirst.Unconditional.Extraction.PositiveFaceBuildings
import all JainFirst.Floer.GeometricCounts
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.CurvedAInfinity

/-!
# Native strip convergence, F1: the building of a unary positive face is a two-level chain

Blueprint action `collar-coverage--native-strip-convergence` (target F1 of Agent F).

A positive broken face of the unary problem `Floer.V2.PositiveBroken D ![a, b]
(unaryInputs D a b input) output` is `⟨blk, mid, p, q⟩` with `blk : AInfinityBlock 1`. The inner
rigid polygon carries `blk.length ≠ 0`, and `AInfinityBlock 1 = Σ s : Fin 2, Fin (1 - s + 1)`, so
`blk = unaryBlock` (length one, start zero, tail zero, outer arity one): every unary positive face
is a two-level chain, there is no other shape. The block paths `unaryBlock.innerPath ![a, b]` and
`unaryBlock.outerPath ![a, b]` equal `![a, b]` only propositionally, so the two components are
transported along these equalities (`rigidTransport`, by substitution).

* `unaryFace mid p q`: the unary positive face with intermediate chord `mid`, inner (input side)
  rigid polygon `p : input → mid` and outer (output side) rigid polygon `q : mid → output`, all in
  the unary moduli of `![a, b]`;
* `exists_unaryFace`: every unary positive face is `unaryFace mid p q` for some `mid`, `p`, `q`;
* `positiveFaceData_unaryFace` **(F1)**: the parametrized building `positiveFaceData` of
  `unaryFace mid p q` is literally `stripChainData` of the chain `![output, mid, input]` with the
  levels `faceLevels (orbitRep q) (orbitRep p)` (level `0`: the outer orbit representative,
  `mid → output`; level `1`: the inner one, `input → mid`);
* `positiveFaceBuilding_unaryFace`: hence the face building is the class of the chain building;
* `exists_positiveFaceBuilding_eq_stripChain`: the same for an arbitrary unary positive face.
-/

@[expose] public noncomputable section

open Function Set TauCeti JainFirst.Floer
open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {a b : O}

/-- The block of arity one with inner arity one: length one, start zero. -/
def unaryBlock : AInfinityBlock 1 := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩

/-- The inner path of the unary block is `![a, b]`. -/
theorem unaryBlock_innerPath (a b : O) : (unaryBlock.innerPath ![a, b] : Fin 2 → O) = ![a, b] := by
  funext i
  fin_cases i <;> rfl

/-- The outer path of the unary block is `![a, b]`. -/
theorem unaryBlock_outerPath (a b : O) : (unaryBlock.outerPath ![a, b] : Fin 2 → O) = ![a, b] := by
  funext i
  fin_cases i <;> rfl

/-- Two generators with the same chord over equal labels are heterogeneously equal. -/
theorem heq_generator {A B A' B' : O} (hA : A = A') (hB : B = B') {g : D.Generators A B}
    {g' : D.Generators A' B'} (h : g.val = g'.val) : HEq g g' := by
  subst hA hB
  exact heq_of_eq (Subtype.ext h)

/-- Two unary input tuples with the same chords over equal label paths are heterogeneously
equal. -/
theorem heq_tuple {X X' : Fin 2 → O} (hX : X = X')
    {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {x' : ∀ i : Fin 1, D.Generators (X' i.castSucc) (X' i.succ)}
    (h : ∀ i, (x i).val = (x' i).val) : HEq x x' := by
  subst hX
  exact heq_of_eq (funext fun i ↦ Subtype.ext (h i))

theorem unaryInputs_val (input : D.Generators a b) (i : Fin 1) :
    (unaryInputs D a b input i).val = input.val := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

/-- The inner tuple of the unary block is the unary input tuple. -/
theorem unaryBlock_innerTuple_heq (input : D.Generators a b) :
    HEq (unaryBlock.innerTuple ![a, b] (unaryInputs D a b input) :
        ∀ i : Fin 1, D.Generators ((unaryBlock.innerPath ![a, b] : Fin 2 → O) i.castSucc)
          ((unaryBlock.innerPath ![a, b] : Fin 2 → O) i.succ))
      (unaryInputs D a b input) := by
  refine heq_tuple (unaryBlock_innerPath a b) fun i ↦ ?_
  have h := congrFun (AInfinityBlock.map_innerTuple (H := D.Generators) unaryBlock ![a, b]
    (fun A B (c : D.Generators A B) ↦ (c.val : C(ChordInterval, M)))
    (unaryInputs D a b input)) i
  refine h.trans ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

/-- The replaced tuple of the unary block is the unary input tuple of the intermediate chord. -/
theorem unaryBlock_replaceTuple_heq (input mid : D.Generators a b) :
    HEq (unaryBlock.replaceTuple ![a, b] (unaryInputs D a b input) mid :
        ∀ i : Fin 1, D.Generators ((unaryBlock.outerPath ![a, b] : Fin 2 → O) i.castSucc)
          ((unaryBlock.outerPath ![a, b] : Fin 2 → O) i.succ))
      (unaryInputs D a b mid) := by
  refine heq_tuple (unaryBlock_outerPath a b) fun i ↦ ?_
  have h := congrFun (AInfinityBlock.map_replaceTuple (H := D.Generators) unaryBlock ![a, b]
    (fun A B (c : D.Generators A B) ↦ (c.val : C(ChordInterval, M)))
    (unaryInputs D a b input) mid) i
  refine h.trans ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp [AInfinityBlock.replaceInputs, unaryBlock, unaryInputs_val]

/-- The output of the unary block is the original output. -/
theorem unaryBlock_outerOutput_heq (output : D.Generators a b) :
    HEq (unaryBlock.outerOutput ![a, b] output :
        D.Generators ((unaryBlock.outerPath ![a, b] : Fin 2 → O) 0)
          ((unaryBlock.outerPath ![a, b] : Fin 2 → O) (Fin.last 1))) output :=
  heq_generator (congrFun (unaryBlock_outerPath a b) 0)
    (congrFun (unaryBlock_outerPath a b) (Fin.last 1))
    (AInfinityBlock.map_outerOutput (H := D.Generators) unaryBlock ![a, b]
      (fun A B (c : D.Generators A B) ↦ (c.val : C(ChordInterval, M))) output)

/-- Transport of a unary rigid polygon along an equality of label paths and heterogeneous
equalities of the chords. -/
def rigidTransport {X X' : Fin 2 → O} (hX : X = X')
    {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {x' : ∀ i : Fin 1, D.Generators (X' i.castSucc) (X' i.succ)} (hx : HEq x x')
    {z : D.Generators (X 0) (X (Fin.last 1))} {z' : D.Generators (X' 0) (X' (Fin.last 1))}
    (hz : HEq z z') (p : D.Rigid X x z) : D.Rigid X' x' z' := by
  subst hX
  cases hx
  cases hz
  exact p

/-- Transporting back and forth is the identity. -/
theorem rigidTransport_rigidTransport {X X' : Fin 2 → O} (hX : X = X') (hX' : X' = X)
    {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {x' : ∀ i : Fin 1, D.Generators (X' i.castSucc) (X' i.succ)} (hx : HEq x x')
    (hx' : HEq x' x)
    {z : D.Generators (X 0) (X (Fin.last 1))} {z' : D.Generators (X' 0) (X' (Fin.last 1))}
    (hz : HEq z z') (hz' : HEq z' z) (p : D.Rigid X x z) :
    rigidTransport hX' hx' hz' (rigidTransport hX hx hz p) = p := by
  subst hX
  cases hx
  cases hz
  rfl

/-- The main component of the orbit representative does not see the transport. -/
theorem configComponent_orbitRep_rigidTransport {X X' : Fin 2 → O} (hX : X = X')
    {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {x' : ∀ i : Fin 1, D.Generators (X' i.castSucc) (X' i.succ)} (hx : HEq x x')
    {z : D.Generators (X 0) (X (Fin.last 1))} {z' : D.Generators (X' 0) (X' (Fin.last 1))}
    (hz : HEq z z') (p : D.Rigid X x z) :
    configComponent D J (orbitRep D (rigidPoint D X' x' z' (rigidTransport hX hx hz p))) =
      configComponent D J (orbitRep D (rigidPoint D X x z p)) := by
  subst hX
  cases hx
  cases hz
  rfl

variable {input output : D.Generators a b}

/-- **The unary positive face** with intermediate chord `mid`, inner rigid polygon
`p : input → mid` and outer rigid polygon `q : mid → output`. -/
def unaryFace (mid : D.Generators a b) (p : D.Rigid ![a, b] (unaryInputs D a b input) mid)
    (q : D.Rigid ![a, b] (unaryInputs D a b mid) output) :
    Floer.V2.PositiveBroken D ![a, b] (unaryInputs D a b input) output :=
  ⟨unaryBlock, mid,
    ⟨rigidTransport (unaryBlock_innerPath a b).symm (unaryBlock_innerTuple_heq input).symm
      HEq.rfl p, by decide⟩,
    ⟨rigidTransport (unaryBlock_outerPath a b).symm (unaryBlock_replaceTuple_heq input mid).symm
      (unaryBlock_outerOutput_heq output).symm q, by decide⟩⟩

/-- **Every unary positive face is a `unaryFace`.** The inner arity `blk.length` is nonzero, so
the block is `unaryBlock`. -/
theorem exists_unaryFace (f : Floer.V2.PositiveBroken D ![a, b] (unaryInputs D a b input) output) :
    ∃ (mid : D.Generators a b) (p : D.Rigid ![a, b] (unaryInputs D a b input) mid)
      (q : D.Rigid ![a, b] (unaryInputs D a b mid) output), f = unaryFace mid p q := by
  obtain ⟨⟨⟨l, hl⟩, ⟨s, hs⟩⟩, mid, ⟨p, hp⟩, ⟨q, hq⟩⟩ := f
  have hl1 : l = 1 := by
    change l ≠ 0 at hp
    omega
  subst hl1
  have hs0 : s = 0 := by
    change s < 1 - 1 + 1 at hs
    omega
  subst hs0
  refine ⟨mid, rigidTransport (unaryBlock_innerPath a b) (unaryBlock_innerTuple_heq input)
      HEq.rfl p,
    rigidTransport (unaryBlock_outerPath a b) (unaryBlock_replaceTuple_heq input mid)
      (unaryBlock_outerOutput_heq output) q, ?_⟩
  unfold unaryFace
  rw [rigidTransport_rigidTransport, rigidTransport_rigidTransport]
  rfl

/-- The two levels of the chain of a unary face: level `0` is the outer level `mid → output`,
level `1` the inner level `input → mid`. -/
def faceLevels {mid : D.Generators a b}
    (outer : D.Configurations ![a, b] (unaryInputs D a b mid) output)
    (inner : D.Configurations ![a, b] (unaryInputs D a b input) mid) :
    ChainLevels D (N := 1) ![output, mid, input] :=
  Fin.cons outer (Fin.cons inner finZeroElim)

theorem faceLevels_zero {mid : D.Generators a b}
    (outer : D.Configurations ![a, b] (unaryInputs D a b mid) output)
    (inner : D.Configurations ![a, b] (unaryInputs D a b input) mid) :
    faceLevels outer inner 0 = outer := rfl

theorem faceLevels_one {mid : D.Generators a b}
    (outer : D.Configurations ![a, b] (unaryInputs D a b mid) output)
    (inner : D.Configurations ![a, b] (unaryInputs D a b input) mid) :
    faceLevels outer inner 1 = inner := rfl

variable (D J)

/-- **(F1) Building identification, parametrized form.** The parametrized building of the
unary face `unaryFace mid p q` is literally the chain building data of the chain
`![output, mid, input]` whose levels are the orbit representatives of `q` (level `0`) and of `p`
(level `1`). -/
theorem positiveFaceData_unaryFace (mid : D.Generators a b)
    (p : D.Rigid ![a, b] (unaryInputs D a b input) mid)
    (q : D.Rigid ![a, b] (unaryInputs D a b mid) output) :
    positiveFaceData D J ![a, b] (unaryInputs D a b input) output (unaryFace mid p q) =
      stripChainData D J (N := 1) ![output, mid, input]
        (faceLevels (orbitRep D (rigidPoint D _ _ _ q)) (orbitRep D (rigidPoint D _ _ _ p))) := by
  unfold positiveFaceData stripChainData
  congr 1
  · funext v
    fin_cases v
    · exact configComponent_orbitRep_rigidTransport (J := J) (unaryBlock_outerPath a b).symm
        (unaryBlock_replaceTuple_heq input mid).symm (unaryBlock_outerOutput_heq output).symm q
    · exact configComponent_orbitRep_rigidTransport (J := J) (unaryBlock_innerPath a b).symm
        (unaryBlock_innerTuple_heq input).symm HEq.rfl p
  · funext e
    fin_cases e
    rfl

/-- **(F1) Building identification.** The full building of the unary face `unaryFace mid p q` is
the class of the two-level chain building of its orbit representatives. -/
theorem positiveFaceBuilding_unaryFace (hU : UnaryComponentStable D J) (mid : D.Generators a b)
    (p : D.Rigid ![a, b] (unaryInputs D a b input) mid)
    (q : D.Rigid ![a, b] (unaryInputs D a b mid) output) :
    positiveFaceBuilding D J ![a, b] (unaryInputs D a b input) output hU (unaryFace mid p q) =
      Quotient.mk _ (stripChainBuilding D J hU (N := 1) ![output, mid, input]
        (faceLevels (orbitRep D (rigidPoint D _ _ _ q)) (orbitRep D (rigidPoint D _ _ _ p)))) := by
  unfold positiveFaceBuilding stripChainBuilding
  exact congrArg (Quotient.mk _) (Subtype.ext (positiveFaceData_unaryFace D J mid p q))

/-- **(F1) for an arbitrary unary positive face.** -/
theorem exists_positiveFaceBuilding_eq_stripChain (hU : UnaryComponentStable D J)
    (f : Floer.V2.PositiveBroken D ![a, b] (unaryInputs D a b input) output) :
    ∃ (mid : D.Generators a b) (p : D.Rigid ![a, b] (unaryInputs D a b input) mid)
      (q : D.Rigid ![a, b] (unaryInputs D a b mid) output), f = unaryFace mid p q ∧
      positiveFaceBuilding D J ![a, b] (unaryInputs D a b input) output hU f =
        Quotient.mk _ (stripChainBuilding D J hU (N := 1) ![output, mid, input]
          (faceLevels (orbitRep D (rigidPoint D _ _ _ q)) (orbitRep D (rigidPoint D _ _ _ p)))) := by
  obtain ⟨mid, p, q, rfl⟩ := exists_unaryFace f
  exact ⟨mid, p, q, rfl, positiveFaceBuilding_unaryFace D J hU mid p q⟩

end JainFirst.Unconditional.NativeStripConvergence
