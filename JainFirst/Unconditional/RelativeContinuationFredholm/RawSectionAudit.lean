module

public import JainFirst.Unconditional.RelativeContinuationFredholm.RawSection
import all JainFirst.Unconditional.RelativeContinuationFredholm.RawSection
public import Lean

/-! Exhaustive actual-origin audit of the literal retained state derivative.
Includes every public, private and generated declaration and recursively checks
only the standard three axioms. Required heads, kinds, and full elaborated types
are emitted for independent contract review. -/

open Lean Elab Command

-- BEGIN RELATIVE_FREDHOLM_EXPR_DAG
/-! A complete, canonical structural representation of closed Lean expressions.
The pointer cache is only a retained identity optimization. Exact constructor rows,
including every metadata/source field, determine sharing and output. No printer,
normalization, truncation or omitted proof is used. -/
open Lean Elab Command

namespace JainFirst.Unconditional.RelativeContinuationFredholm.AuditExpr

private inductive Value where
  | expr (value : Expr)
  | level (value : Level)
  | name (value : Name)
  | string (value : String)
  | substring (value : Substring.Raw)
  | source (value : SourceInfo)
  | syntax (value : Syntax)
  | preresolved (value : Syntax.Preresolved)
  | datum (value : DataValue)
  | metadata (value : MData)

private inductive Task where
  | visit (value : Value)
  | build (value : Value) (children : Nat)

private def spend (remaining cost : Nat) : Except String Nat := do
  if cost > remaining then
    throw "Expr DAG work budget exhausted"
  return remaining - cost

private def children : Value → Array Value
  | .string _ => #[]
  | .name .anonymous => #[]
  | .name (.str pre s) => #[.name pre, .string s]
  | .name (.num pre _) => #[.name pre]
  | .level .zero => #[]
  | .level (.succ a) => #[.level a]
  | .level (.max a b) => #[.level a, .level b]
  | .level (.imax a b) => #[.level a, .level b]
  | .level (.param n) => #[.name n]
  | .level (.mvar n) => #[.name n.name]
  | .substring s => #[.string s.str]
  | .source .none => #[]
  | .source (.original leading _ trailing _) => #[.substring leading, .substring trailing]
  | .source (.synthetic _ _ _) => #[]
  | .syntax .missing => #[]
  | .syntax (.node info kind args) => #[.source info, .name kind] ++ args.map Value.syntax
  | .syntax (.atom info val) => #[.source info, .string val]
  | .syntax (.ident info rawVal val preresolved) => #[.source info, .substring rawVal, .name val] ++ preresolved.toArray.map Value.preresolved
  | .preresolved (.namespace n) => #[.name n]
  | .preresolved (.decl n fields) => #[.name n] ++ fields.toArray.map Value.string
  | .datum (.ofString s) => #[.string s]
  | .datum (.ofBool _) => #[]
  | .datum (.ofName n) => #[.name n]
  | .datum (.ofNat _) => #[]
  | .datum (.ofInt _) => #[]
  | .datum (.ofSyntax s) => #[.syntax s]
  | .metadata m => m.entries.toArray.foldl (fun acc entry ↦
      (acc.push (.name entry.1)).push (.datum entry.2)) #[]
  | .expr (.bvar _) => #[]
  | .expr (.fvar n) => #[.name n.name]
  | .expr (.mvar n) => #[.name n.name]
  | .expr (.sort l) => #[.level l]
  | .expr (.const n levels) => #[.name n] ++ levels.toArray.map Value.level
  | .expr (.app fn arg) => #[.expr fn, .expr arg]
  | .expr (.lam n ty body _) => #[.name n, .expr ty, .expr body]
  | .expr (.forallE n ty body _) => #[.name n, .expr ty, .expr body]
  | .expr (.letE n ty value body _) => #[.name n, .expr ty, .expr value, .expr body]
  | .expr (.lit (.natVal _)) => #[]
  | .expr (.lit (.strVal s)) => #[.string s]
  | .expr (.mdata m e) => #[.metadata m, .expr e]
  | .expr (.proj n _ e) => #[.name n, .expr e]

private def binderString : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

private def binderInfo (j : Json) : Except String BinderInfo := do
  match ← j.getStr? with
  | "default" => return .default
  | "implicit" => return .implicit
  | "strictImplicit" => return .strictImplicit
  | "instImplicit" => return .instImplicit
  | _ => throw "Unknown Expr DAG binder annotation"

private def natString (j : Json) : Except String Nat := do
  let s ← j.getStr?
  let some n := s.toNat? | throw "Invalid Expr DAG natural payload"
  unless toString n == s do throw "Noncanonical Expr DAG natural payload"
  return n

private def intString (j : Json) : Except String Int := do
  let s ← j.getStr?
  let some n := s.toInt? | throw "Invalid Expr DAG integer payload"
  unless toString n == s do throw "Noncanonical Expr DAG integer payload"
  return n

private def childRef (ids : Array Nat) (i : Nat) : Except String Json := do
  let some id := ids[i]? | throw "Expr DAG child reconstruction underflow"
  return toJson id

private def refsFrom (ids : Array Nat) (start : Nat) : Json :=
  .arr ((ids.extract start ids.size).map toJson)

private def metadataPairs (ids : Array Nat) : Except String Json := do
  unless ids.size % 2 == 0 do throw "Expr DAG metadata has an odd child count"
  let mut pairs : Array Json := #[]
  for i in [:ids.size / 2] do
    pairs := pairs.push (.arr #[← childRef ids (2 * i), ← childRef ids (2 * i + 1)])
  return .arr pairs

private def row (value : Value) (ids : Array Nat) : Except String Json := do
  unless ids.size == (children value).size do
    throw "Expr DAG constructor child count mismatch"
  let r := childRef ids
  match value with
  | .string s =>
      return .arr #[.str "string", .str s]
  | .name .anonymous =>
      return .arr #[.str "name.anonymous"]
  | .name (.str _ _) =>
      return .arr #[.str "name.str", ← r 0, ← r 1]
  | .name (.num _ n) =>
      return .arr #[.str "name.num", ← r 0, .str (toString n)]
  | .level .zero =>
      return .arr #[.str "level.zero"]
  | .level (.succ _) =>
      return .arr #[.str "level.succ", ← r 0]
  | .level (.max _ _) =>
      return .arr #[.str "level.max", ← r 0, ← r 1]
  | .level (.imax _ _) =>
      return .arr #[.str "level.imax", ← r 0, ← r 1]
  | .level (.param _) =>
      return .arr #[.str "level.param", ← r 0]
  | .level (.mvar _) =>
      return .arr #[.str "level.mvar", ← r 0]
  | .substring s =>
      return .arr #[.str "substring.raw", ← r 0, .str (toString s.startPos.byteIdx), .str (toString s.stopPos.byteIdx)]
  | .source .none =>
      return .arr #[.str "source.none"]
  | .source (.original _ pos _ endPos) =>
      return .arr #[.str "source.original", ← r 0, .str (toString pos.byteIdx), ← r 1, .str (toString endPos.byteIdx)]
  | .source (.synthetic pos endPos canonical) =>
      return .arr #[.str "source.synthetic", .str (toString pos.byteIdx), .str (toString endPos.byteIdx), .bool canonical]
  | .syntax .missing =>
      return .arr #[.str "syntax.missing"]
  | .syntax (.node _ _ _) =>
      return .arr #[.str "syntax.node", ← r 0, ← r 1, refsFrom ids 2]
  | .syntax (.atom _ _) =>
      return .arr #[.str "syntax.atom", ← r 0, ← r 1]
  | .syntax (.ident _ _ _ _) =>
      return .arr #[.str "syntax.ident", ← r 0, ← r 1, ← r 2, refsFrom ids 3]
  | .preresolved (.namespace _) =>
      return .arr #[.str "preresolved.namespace", ← r 0]
  | .preresolved (.decl _ _) =>
      return .arr #[.str "preresolved.decl", ← r 0, refsFrom ids 1]
  | .datum (.ofString _) =>
      return .arr #[.str "data.string", ← r 0]
  | .datum (.ofBool b) =>
      return .arr #[.str "data.bool", .bool b]
  | .datum (.ofName _) =>
      return .arr #[.str "data.name", ← r 0]
  | .datum (.ofNat n) =>
      return .arr #[.str "data.nat", .str (toString n)]
  | .datum (.ofInt n) =>
      return .arr #[.str "data.int", .str (toString n)]
  | .datum (.ofSyntax _) =>
      return .arr #[.str "data.syntax", ← r 0]
  | .metadata _ =>
      return .arr #[.str "metadata", ← metadataPairs ids]
  | .expr (.bvar n) =>
      return .arr #[.str "expr.bvar", .str (toString n)]
  | .expr (.fvar _) =>
      return .arr #[.str "expr.fvar", ← r 0]
  | .expr (.mvar _) =>
      return .arr #[.str "expr.mvar", ← r 0]
  | .expr (.sort _) =>
      return .arr #[.str "expr.sort", ← r 0]
  | .expr (.const _ _) =>
      return .arr #[.str "expr.const", ← r 0, refsFrom ids 1]
  | .expr (.app _ _) =>
      return .arr #[.str "expr.app", ← r 0, ← r 1]
  | .expr (.lam _ _ _ bi) =>
      return .arr #[.str "expr.lam", ← r 0, ← r 1, ← r 2, .str (binderString bi)]
  | .expr (.forallE _ _ _ bi) =>
      return .arr #[.str "expr.forallE", ← r 0, ← r 1, ← r 2, .str (binderString bi)]
  | .expr (.letE _ _ _ _ nondep) =>
      return .arr #[.str "expr.letE", ← r 0, ← r 1, ← r 2, ← r 3, .bool nondep]
  | .expr (.lit (.natVal n)) =>
      return .arr #[.str "expr.litNat", .str (toString n)]
  | .expr (.lit (.strVal _)) =>
      return .arr #[.str "expr.litStr", ← r 0]
  | .expr (.mdata _ _) =>
      return .arr #[.str "expr.mdata", ← r 0, ← r 1]
  | .expr (.proj _ index _) =>
      return .arr #[.str "expr.proj", ← r 0, .str (toString index), ← r 1]

private def validateValue : Value → Except String Unit
  | .expr (.fvar _) => throw "Expr DAG contains a free variable"
  | .expr (.mvar _) => throw "Expr DAG contains an expression metavariable"
  | .level (.mvar _) => throw "Expr DAG contains a universe metavariable"
  | .expr (.const n _) =>
      if n == Name.str Name.anonymous "sorryAx" then
        throw "Expr DAG contains sorryAx"
      else pure ()
  | _ => pure ()

private def closedRoot (e : Expr) : Except String Unit := do
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then
    throw "Expr DAG root is not closed"

-- Cache entries retain the original objects, preventing address reuse.
-- A typed pointer match is checked on every cache hit. Pointer values never
-- enter the serialized representation; exact row keys do the interning.
private unsafe def identityKey : Value → Nat × Nat
  | .expr value => (0, (ptrAddrUnsafe value).toNat)
  | .level value => (1, (ptrAddrUnsafe value).toNat)
  | .name value => (2, (ptrAddrUnsafe value).toNat)
  | .string value => (3, (ptrAddrUnsafe value).toNat)
  | .substring value => (4, (ptrAddrUnsafe value).toNat)
  | .source value => (5, (ptrAddrUnsafe value).toNat)
  | .syntax value => (6, (ptrAddrUnsafe value).toNat)
  | .preresolved value => (7, (ptrAddrUnsafe value).toNat)
  | .datum value => (8, (ptrAddrUnsafe value).toNat)
  | .metadata value => (9, (ptrAddrUnsafe value).toNat)

private unsafe def sameIdentity : Value → Value → Bool
  | .expr a, .expr b => ptrEq a b
  | .level a, .level b => ptrEq a b
  | .name a, .name b => ptrEq a b
  | .string a, .string b => ptrEq a b
  | .substring a, .substring b => ptrEq a b
  | .source a, .source b => ptrEq a b
  | .syntax a, .syntax b => ptrEq a b
  | .preresolved a, .preresolved b => ptrEq a b
  | .datum a, .datum b => ptrEq a b
  | .metadata a, .metadata b => ptrEq a b
  | _, _ => false

private unsafe def encodeDag (e : Expr) (budget : Nat) : Except String (Json × Nat) := do
  closedRoot e
  let mut remaining := budget
  let mut tasks : List Task := [.visit (.expr e)]
  let mut values : List Nat := []
  let mut nodes : Array Json := #[]
  let mut intern : Std.HashMap String Nat := {}
  let mut memo : Std.HashMap (Nat × Nat) (Value × Nat) := {}
  let mut active : Std.HashSet (Nat × Nat) := {}
  while !tasks.isEmpty do
    remaining ← spend remaining 1
    let task :: rest := tasks | throw "Expr DAG has an empty active task stack"
    tasks := rest
    match task with
    | .visit value =>
        validateValue value
        let key := identityKey value
        match memo.get? key with
        | some (original, id) =>
            unless sameIdentity original value && id < nodes.size do
              throw "Expr DAG pointer cache identity mismatch"
            values := id :: values
        | none =>
            if active.contains key then throw "Expr DAG input contains a cycle"
            active := active.insert key
            let cs := children value
            tasks := .build value cs.size :: tasks
            for child in cs.reverse do
              tasks := .visit child :: tasks
    | .build value count =>
        let mut ids : List Nat := []
        for _ in [:count] do
          let id :: rest := values | throw "Expr DAG value stack underflow"
          values := rest
          ids := id :: ids
        let encoded ← row value ids.toArray
        let exactKey := encoded.compress
        let mut id := 0
        match intern.get? exactKey with
        | some existing => id := existing
        | none =>
            id := nodes.size
            nodes := nodes.push encoded
            intern := intern.insert exactKey id
        let key := identityKey value
        unless active.contains key do throw "Expr DAG build has no active visit"
        active := active.erase key
        memo := memo.insert key (value, id)
        values := id :: values
  let [root] := values | throw "Expr DAG did not reconstruct exactly one root"
  unless active.isEmpty && root < nodes.size do
    throw "Expr DAG retained an active visit or missing root"
  return (Json.mkObj [("schema", .str "lean-expr-dag-v1"), ("root", toJson root),
    ("nodes", .arr nodes), ("roundtrip", .bool true)], remaining)

private def reference (values : Array Value) (j : Json) : Except String Value := do
  let id ← j.getNat?
  let some value := values[id]? | throw "Expr DAG reference is not strictly backward"
  return value

private def exprRef (values : Array Value) (j : Json) : Except String Expr := do
  match ← reference values j with
  | .expr value => return value
  | _ => throw "Expr DAG reference has wrong category: expr"

private def levelRef (values : Array Value) (j : Json) : Except String Level := do
  match ← reference values j with
  | .level value => return value
  | _ => throw "Expr DAG reference has wrong category: level"

private def nameRef (values : Array Value) (j : Json) : Except String Name := do
  match ← reference values j with
  | .name value => return value
  | _ => throw "Expr DAG reference has wrong category: name"

private def stringRef (values : Array Value) (j : Json) : Except String String := do
  match ← reference values j with
  | .string value => return value
  | _ => throw "Expr DAG reference has wrong category: string"

private def substringRef (values : Array Value) (j : Json) : Except String Substring.Raw := do
  match ← reference values j with
  | .substring value => return value
  | _ => throw "Expr DAG reference has wrong category: substring"

private def sourceRef (values : Array Value) (j : Json) : Except String SourceInfo := do
  match ← reference values j with
  | .source value => return value
  | _ => throw "Expr DAG reference has wrong category: source"

private def syntaxRef (values : Array Value) (j : Json) : Except String Syntax := do
  match ← reference values j with
  | .syntax value => return value
  | _ => throw "Expr DAG reference has wrong category: syntax"

private def preresolvedRef (values : Array Value) (j : Json) : Except String Syntax.Preresolved := do
  match ← reference values j with
  | .preresolved value => return value
  | _ => throw "Expr DAG reference has wrong category: preresolved"

private def datumRef (values : Array Value) (j : Json) : Except String DataValue := do
  match ← reference values j with
  | .datum value => return value
  | _ => throw "Expr DAG reference has wrong category: datum"

private def metadataRef (values : Array Value) (j : Json) : Except String MData := do
  match ← reference values j with
  | .metadata value => return value
  | _ => throw "Expr DAG reference has wrong category: metadata"

private def referenceArray {α : Type} (values : Array Value) (j : Json)
    (read : Array Value → Json → Except String α) : Except String (Array α) := do
  let entries ← j.getArr?
  let mut result : Array α := #[]
  for entry in entries do
    result := result.push (← read values entry)
  return result

private def decodeRow (values : Array Value) (j : Json) : Except String Value := do
  let fields ← j.getArr?
  let arg := j.getArrVal?
  let tag ← (← arg 0).getStr?
  match tag with
  | "string" => do
      unless fields.size == 2 do throw "Wrong Expr DAG row arity: string"
      return .string (← (← arg 1).getStr?)
  | "name.anonymous" => do
      unless fields.size == 1 do throw "Wrong Expr DAG row arity: name.anonymous"
      return .name .anonymous
  | "name.str" => do
      unless fields.size == 3 do throw "Wrong Expr DAG row arity: name.str"
      return .name (.str (← nameRef values (← arg 1)) (← stringRef values (← arg 2)))
  | "name.num" => do
      unless fields.size == 3 do throw "Wrong Expr DAG row arity: name.num"
      return .name (.num (← nameRef values (← arg 1)) (← natString (← arg 2)))
  | "level.zero" => do
      unless fields.size == 1 do throw "Wrong Expr DAG row arity: level.zero"
      return .level .zero
  | "level.succ" => do
      unless fields.size == 2 do throw "Wrong Expr DAG row arity: level.succ"
      return .level (.succ (← levelRef values (← arg 1)))
  | "level.max" => do
      unless fields.size == 3 do throw "Wrong Expr DAG row arity: level.max"
      return .level (.max (← levelRef values (← arg 1)) (← levelRef values (← arg 2)))
  | "level.imax" => do
      unless fields.size == 3 do throw "Wrong Expr DAG row arity: level.imax"
      return .level (.imax (← levelRef values (← arg 1)) (← levelRef values (← arg 2)))
  | "level.param" => do
      unless fields.size == 2 do throw "Wrong Expr DAG row arity: level.param"
      return .level (.param (← nameRef values (← arg 1)))
  | "level.mvar" => do
      unless fields.size == 2 do throw "Wrong Expr DAG row arity: level.mvar"
      return .level (.mvar ⟨← nameRef values (← arg 1)⟩)
  | "substring.raw" => do
      unless fields.size == 4 do throw "Wrong Expr DAG row arity: substring.raw"
      return .substring { str := (← stringRef values (← arg 1)),
        startPos := ⟨← natString (← arg 2)⟩, stopPos := ⟨← natString (← arg 3)⟩ }
  | "source.none" => do
      unless fields.size == 1 do throw "Wrong Expr DAG row arity: source.none"
      return .source .none
  | "source.original" => do
      unless fields.size == 5 do throw "Wrong Expr DAG row arity: source.original"
      return .source (.original (← substringRef values (← arg 1))
        ⟨← natString (← arg 2)⟩ (← substringRef values (← arg 3))
        ⟨← natString (← arg 4)⟩)
  | "source.synthetic" => do
      unless fields.size == 4 do throw "Wrong Expr DAG row arity: source.synthetic"
      return .source (.synthetic ⟨← natString (← arg 1)⟩
        ⟨← natString (← arg 2)⟩ (← (← arg 3).getBool?))
  | "syntax.missing" => do
      unless fields.size == 1 do throw "Wrong Expr DAG row arity: syntax.missing"
      return Value.syntax .missing
  | "syntax.node" => do
      unless fields.size == 4 do throw "Wrong Expr DAG row arity: syntax.node"
      return Value.syntax (.node (← sourceRef values (← arg 1)) (← nameRef values (← arg 2))
        (← referenceArray values (← arg 3) syntaxRef))
  | "syntax.atom" => do
      unless fields.size == 3 do throw "Wrong Expr DAG row arity: syntax.atom"
      return Value.syntax (.atom (← sourceRef values (← arg 1)) (← stringRef values (← arg 2)))
  | "syntax.ident" => do
      unless fields.size == 5 do throw "Wrong Expr DAG row arity: syntax.ident"
      return Value.syntax (.ident (← sourceRef values (← arg 1)) (← substringRef values (← arg 2))
        (← nameRef values (← arg 3)) (← referenceArray values (← arg 4) preresolvedRef).toList)
  | "preresolved.namespace" => do
      unless fields.size == 2 do throw "Wrong Expr DAG row arity: preresolved.namespace"
      return .preresolved (Syntax.Preresolved.«namespace» (← nameRef values (← arg 1)))
  | "preresolved.decl" => do
      unless fields.size == 3 do throw "Wrong Expr DAG row arity: preresolved.decl"
      return .preresolved (.decl (← nameRef values (← arg 1))
        (← referenceArray values (← arg 2) stringRef).toList)
  | "data.string" => do
      unless fields.size == 2 do throw "Wrong Expr DAG row arity: data.string"
      return .datum (.ofString (← stringRef values (← arg 1)))
  | "data.bool" => do
      unless fields.size == 2 do throw "Wrong Expr DAG row arity: data.bool"
      return .datum (.ofBool (← (← arg 1).getBool?))
  | "data.name" => do
      unless fields.size == 2 do throw "Wrong Expr DAG row arity: data.name"
      return .datum (.ofName (← nameRef values (← arg 1)))
  | "data.nat" => do
      unless fields.size == 2 do throw "Wrong Expr DAG row arity: data.nat"
      return .datum (.ofNat (← natString (← arg 1)))
  | "data.int" => do
      unless fields.size == 2 do throw "Wrong Expr DAG row arity: data.int"
      return .datum (.ofInt (← intString (← arg 1)))
  | "data.syntax" => do
      unless fields.size == 2 do throw "Wrong Expr DAG row arity: data.syntax"
      return .datum (.ofSyntax (← syntaxRef values (← arg 1)))
  | "metadata" => do
      unless fields.size == 2 do throw "Wrong Expr DAG row arity: metadata"
      let entries ← (← arg 1).getArr?
      let mut result : Array (Name × DataValue) := #[]
      for entry in entries do
        let pair ← entry.getArr?
        unless pair.size == 2 do throw "Metadata pair has wrong arity"
        result := result.push (← nameRef values (← entry.getArrVal? 0),
          ← datumRef values (← entry.getArrVal? 1))
      return .metadata ⟨result.toList⟩
  | "expr.bvar" => do
      unless fields.size == 2 do throw "Wrong Expr DAG row arity: expr.bvar"
      return .expr (.bvar (← natString (← arg 1)))
  | "expr.fvar" => do
      unless fields.size == 2 do throw "Wrong Expr DAG row arity: expr.fvar"
      return .expr (.fvar ⟨← nameRef values (← arg 1)⟩)
  | "expr.mvar" => do
      unless fields.size == 2 do throw "Wrong Expr DAG row arity: expr.mvar"
      return .expr (.mvar ⟨← nameRef values (← arg 1)⟩)
  | "expr.sort" => do
      unless fields.size == 2 do throw "Wrong Expr DAG row arity: expr.sort"
      return .expr (.sort (← levelRef values (← arg 1)))
  | "expr.const" => do
      unless fields.size == 3 do throw "Wrong Expr DAG row arity: expr.const"
      return .expr (.const (← nameRef values (← arg 1))
        (← referenceArray values (← arg 2) levelRef).toList)
  | "expr.app" => do
      unless fields.size == 3 do throw "Wrong Expr DAG row arity: expr.app"
      return .expr (.app (← exprRef values (← arg 1)) (← exprRef values (← arg 2)))
  | "expr.lam" => do
      unless fields.size == 5 do throw "Wrong Expr DAG row arity: expr.lam"
      return .expr (.lam (← nameRef values (← arg 1)) (← exprRef values (← arg 2))
        (← exprRef values (← arg 3)) (← binderInfo (← arg 4)))
  | "expr.forallE" => do
      unless fields.size == 5 do throw "Wrong Expr DAG row arity: expr.forallE"
      return .expr (.forallE (← nameRef values (← arg 1)) (← exprRef values (← arg 2))
        (← exprRef values (← arg 3)) (← binderInfo (← arg 4)))
  | "expr.letE" => do
      unless fields.size == 6 do throw "Wrong Expr DAG row arity: expr.letE"
      return .expr (.letE (← nameRef values (← arg 1)) (← exprRef values (← arg 2))
        (← exprRef values (← arg 3)) (← exprRef values (← arg 4)) (← (← arg 5).getBool?))
  | "expr.litNat" => do
      unless fields.size == 2 do throw "Wrong Expr DAG row arity: expr.litNat"
      return .expr (.lit (.natVal (← natString (← arg 1))))
  | "expr.litStr" => do
      unless fields.size == 2 do throw "Wrong Expr DAG row arity: expr.litStr"
      return .expr (.lit (.strVal (← stringRef values (← arg 1))))
  | "expr.mdata" => do
      unless fields.size == 3 do throw "Wrong Expr DAG row arity: expr.mdata"
      return .expr (.mdata (← metadataRef values (← arg 1)) (← exprRef values (← arg 2)))
  | "expr.proj" => do
      unless fields.size == 4 do throw "Wrong Expr DAG row arity: expr.proj"
      return .expr (.proj (← nameRef values (← arg 1)) (← natString (← arg 2))
        (← exprRef values (← arg 3)))
  | _ => throw "Unknown Expr DAG constructor tag"

private def decodeDag (j : Json) (budget : Nat) : Except String (Expr × Nat) := do
  let fields ← j.getObj?
  let keys := fields.foldl (init := #[]) fun names name _ ↦ names.push name
  unless keys.size == 4 &&
      keys.all (fun key ↦ (#["schema", "root", "nodes", "roundtrip"] : Array String).contains key) do
    throw "Wrong Expr DAG envelope fields"
  unless (← (← j.getObjVal? "schema").getStr?) == "lean-expr-dag-v1" do
    throw "Wrong Expr DAG schema"
  unless (← (← j.getObjVal? "roundtrip").getBool?) do
    throw "Expr DAG is not a complete roundtrip record"
  let nodes ← (← j.getObjVal? "nodes").getArr?
  let root ← (← j.getObjVal? "root").getNat?
  let mut remaining := budget
  let mut values : Array Value := #[]
  let mut seen : Std.HashSet String := {}
  for encoded in nodes do
    remaining ← spend remaining 1
    let exactKey := encoded.compress
    if seen.contains exactKey then throw "Expr DAG contains a duplicate row"
    seen := seen.insert exactKey
    let value ← decodeRow values encoded
    validateValue value
    remaining ← spend remaining (children value).size
    values := values.push value
  let some (.expr e) := values[root]? | throw "Expr DAG root is not an expression"
  closedRoot e
  return (e, remaining)

/-- Reject lexical forms which Lean's JSON parser would normalize lossily.
Semantic numbers are strings in this grammar, so every JSON number is a
canonical nonnegative node index. Unicode escape pairs remain fully supported. -/
private def validateWire (text : String) : Except String Unit := do
  let bytes := text.toUTF8
  let byte (i : Nat) : Except String Nat := do
    let some b := bytes[i]? | throw "Incomplete Expr DAG JSON escape"
    return b.toNat
  let hex4 (start : Nat) : Except String Nat := do
    let mut value := 0
    for offset in [:4] do
      let c ← byte (start + offset)
      let digit ← if 48 ≤ c && c ≤ 57 then pure (c - 48)
        else if 65 ≤ c && c ≤ 70 then pure (c - 55)
        else if 97 ≤ c && c ≤ 102 then pure (c - 87)
        else throw "Invalid Expr DAG Unicode escape"
      value := 16 * value + digit
    return value
  let mut i := 0
  let mut quoted := false
  while i < bytes.size do
    let c ← byte i
    if quoted then
      if c == 34 then
        quoted := false
        i := i + 1
      else if c == 92 then
        let escape ← byte (i + 1)
        if escape == 117 then
          let code ← hex4 (i + 2)
          i := i + 6
          if 55296 ≤ code && code ≤ 56319 then
            unless i + 6 ≤ bytes.size do throw "Unpaired Expr DAG high surrogate"
            let slash ← byte i
            let marker ← byte (i + 1)
            unless slash == 92 && marker == 117 do
              throw "Unpaired Expr DAG high surrogate"
            let low ← hex4 (i + 2)
            unless 56320 ≤ low && low ≤ 57343 do
              throw "Invalid Expr DAG surrogate pair"
            i := i + 6
          else if 56320 ≤ code && code ≤ 57343 then
            throw "Unpaired Expr DAG low surrogate"
        else
          unless (#[34, 92, 47, 98, 102, 110, 114, 116] : Array Nat).contains escape do
            throw "Invalid Expr DAG JSON escape"
          i := i + 2
      else
        if c < 32 then throw "Unescaped Expr DAG JSON control character"
        i := i + 1
    else if c == 34 then
      quoted := true
      i := i + 1
    else if c == 45 then
      throw "Negative Expr DAG numeric node index"
    else if 48 ≤ c && c ≤ 57 then
      let start := i
      i := i + 1
      while i < bytes.size do
        let next ← byte i
        if 48 ≤ next && next ≤ 57 then
          i := i + 1
        else
          break
      if c == 48 && i != start + 1 then
        throw "Leading zero in Expr DAG numeric node index"
      if i < bytes.size then
        let next ← byte i
        unless (#[9, 10, 13, 32, 44, 93, 125] : Array Nat).contains next do
          throw "Noncanonical Expr DAG numeric node index"
    else
      i := i + 1
  if quoted then throw "Unterminated Expr DAG JSON string"

/-- Decode the complete graph and verify canonical reconstruction without expansion. -/
public unsafe def decodeClosedExpr (text : String) (maxWork : Nat := 1000000) :
    Except String Expr := do
  if maxWork > 1000000 then throw "Expr DAG maximum work limit cannot be increased"
  validateWire text
  let json ← Json.parse text
  let (e, remaining) ← decodeDag json maxWork
  let (rebuilt, _) ← encodeDag e remaining
  unless rebuilt.compress == json.compress do
    throw "Expr DAG has noncanonical order, unreachable data or changed fields"
  return e

/-- Return complete canonical structural data only after a mandatory lossless roundtrip.
One shared work budget covers both encodings and the complete reconstruction. -/
public unsafe def encodeClosedExpr (expr : Expr) (maxWork : Nat := 1000000) :
    CommandElabM String := do
  let result : Except String String := do
    if maxWork > 1000000 then throw "Expr DAG maximum work limit cannot be increased"
    let (json, remaining) ← encodeDag expr maxWork
    let text := json.compress
    validateWire text
    let parsed ← Json.parse text
    let (decoded, remaining) ← decodeDag parsed remaining
    let (reencoded, _) ← encodeDag decoded remaining
    unless Expr.equal expr decoded && reencoded.compress == text do
      throw "Expr DAG roundtrip changed the original expression"
    return text
  match result with
  | .ok text => pure text
  | .error message => throwError "{message}"

end JainFirst.Unconditional.RelativeContinuationFredholm.AuditExpr
-- END RELATIVE_FREDHOLM_EXPR_DAG

run_cmd do
  let stdout ← IO.FS.Handle.mk "/dev/stdout" .append
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.RelativeContinuationFredholm.RawSection, #[
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.statePrincipal, "definition"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.statePotential, "definition"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.stateOperator, "definition"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.stateSection, "definition"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.stateSection_hasFDerivAt, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.statePrincipal_smooth, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.statePotential_readout, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.statePotential_smooth, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.exists_stateCoefficient_bound, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.stateOperator_ae, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.exists_exactStateOperator, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.stateOperator_isFredholm_of_signedEnds, "theorem")])]
  unless scopes.size == 1 do
    throwError "Raw section must audit exactly one implementation origin"
  let kindOf : ConstantInfo → String := fun info ↦
    match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owners := scopes.map Prod.fst
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.RelativeContinuationFredholm." then
      unless owners.contains imp.module do
        throwError m!"Imported raw section source missing from origin inventory: {imp.module}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated raw section origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing raw section implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Raw section origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Raw section origin must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty raw section actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated raw section required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported raw section public head: {name}"
      if isPrivateName name then
        throwError m!"Required raw section head is private: {name}"
      unless names.contains name do
        throwError m!"Required raw section head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing raw section declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating raw section declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive raw section axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let requiredType ← if requiredNames.contains name then do
        pure (toJson (← JainFirst.Unconditional.RelativeContinuationFredholm.AuditExpr.encodeClosedExpr info.type 1000000))
      else
        pure Json.null
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("required_type", requiredType),
        ("axioms", toJson (axioms.map Name.toString))]
      stdout.putStrLn s!"RELATIVE_RAW_SECTION_AXIOMS {row.compress}"
      stdout.flush
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    stdout.putStrLn s!"RELATIVE_RAW_SECTION_ORIGIN {originSummary.compress}"
    stdout.flush
  unless checkedPublic.size == 12 do
    throwError "Raw section must audit exactly 12 required public heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  stdout.putStrLn s!"RELATIVE_RAW_SECTION_SUMMARY {summary.compress}"
  stdout.flush
