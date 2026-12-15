import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic

/-! Four-term projective residue checks. The kernel verifies each table row. -/
namespace JSP546.FourSieve

def char (q l c z : Nat) := (((c^(l-1)%q)*z%q)^((q-1)/l))%q

def pair (x y : Nat) : Bool := x == 0 || y == 0 || x == y

def good (q l c0 c1 c2 c3 z t : Nat) : Bool :=
  let x := char q l c0 z
  let y := char q l c1 (z+t)
  let u := char q l c2 (z+2*t)
  let v := char q l c3 (z+3*t)
  pair x y && pair x u && pair x v && pair y u && pair y v

def target (j q z t : Nat) : Bool :=
  if j < 4 then (z+j*t)%q == 0 else if j = 4 then t == 0 else false

def check (q l c0 c1 c2 c3 j : Nat) : Bool :=
  (!good q l c0 c1 c2 c3 1 0 || target j q 1 0) &&
  (List.range q).all fun z => !good q l c0 c1 c2 c3 z 1 || target j q z 1


structure Quad where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def Quad.get (u : Quad) (i : ℕ) : ℕ :=
  match i with
  | 0 => u.a
  | 1 => u.b
  | 2 => u.c
  | 3 => u.d
  | _ => 1

def row (l r s : ℕ) : Quad :=
  let t := 2^(l-1)
  let w := 3^(l-1)
  let v : Quad := match r with
    | 0 => ⟨2,1,t,1⟩
    | 1 => ⟨1,2,1,t⟩
    | 2 => ⟨t,1,2,1⟩
    | 3 => ⟨1,t,1,2⟩
    | _ => ⟨1,1,1,1⟩
  ⟨v.a*(if s = 0 then 3 else if s = 1 then w else 1), v.b, v.c,
    v.d*(if s = 0 then w else if s = 1 then 3 else 1)⟩

def product : List ℕ → ℕ
  | [] => 1
  | q :: qs => q * product qs

def valid (l : ℕ) (u : Quad) (j : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs => decide (q.Prime ∧ l ∣ q-1 ∧ ¬q ∣ u.get j ∧ q.Coprime (product qs)) &&
              check q l u.a u.b u.c u.d j && valid l u j qs

def bound (l : ℕ) := if l = 5 then 2^100 else 2^67

def cert (l : ℕ) (u : Quad) (j : ℕ) (qs : List ℕ) : Bool :=
  valid l u j qs &&
    decide ((if j < 4 then 3*bound l else if j = 4 then bound l else 2) ≤
      (product qs)^(if j < 4 then l else 1))

def witness (l r s : ℕ) : ℕ × List ℕ :=
  match l with
  | 5 => match r, s with
    | 0, 2 => (2, [11, 31, 41, 71, 101])
    | 1, 0 => (3, [11, 31, 41, 61, 101])
    | 2, 1 => (0, [11, 31, 41, 61, 101])
    | 3, 2 => (1, [11, 31, 41, 71, 101])
    | 4, 2 => (4, [11, 31, 61, 71, 101, 131, 181, 191, 271, 311, 331, 541, 631, 751])
    | _, _ => (5, [11])
  | 7 => match r, s with
    | 0, 2 => (2, [29, 43])
    | 1, 0 => (3, [29, 43])
    | 2, 1 => (0, [29, 43])
    | 3, 2 => (1, [29, 43])
    | 4, 2 => (4, [29, 43, 71, 113, 127, 197, 211, 239, 281, 337])
    | _, _ => (5, [29])
  | 11 => match r, s with
    | 0, 2 => (2, [23, 67])
    | 1, 0 => (3, [23, 67])
    | 2, 1 => (0, [23, 67])
    | 3, 2 => (1, [23, 67])
    | 4, 2 => (4, [23, 67, 89, 199, 353, 397, 419, 463, 661])
    | _, _ => (5, [23])
  | 13 => match r, s with
    | 0, 2 => (2, [53])
    | 1, 0 => (3, [53])
    | 2, 1 => (0, [53])
    | 3, 2 => (1, [53])
    | 4, 2 => (4, [53, 79, 131, 157, 313, 443, 521, 599, 677])
    | _, _ => (5, [53])
  | 17 => match r, s with
    | 0, 2 => (2, [103])
    | 1, 0 => (3, [103])
    | 2, 1 => (0, [103])
    | 3, 2 => (1, [103])
    | _, _ => (5, [103])
  | 19 => match r, s with
    | 0, 2 => (2, [191])
    | 1, 0 => (3, [191])
    | 2, 1 => (0, [191])
    | 3, 2 => (1, [191])
    | _, _ => (5, [191])
  | 23 => match r, s with
    | 0, 2 => (2, [47])
    | 1, 0 => (3, [47])
    | 2, 1 => (0, [47])
    | 3, 2 => (1, [47])
    | _, _ => (5, [47])
  | 29 => match r, s with
    | 0, 2 => (2, [59])
    | 1, 0 => (3, [59])
    | 2, 1 => (0, [59])
    | 3, 2 => (1, [59])
    | _, _ => (5, [59])
  | 31 => match r, s with
    | 0, 2 => (2, [311])
    | 1, 0 => (3, [311])
    | 2, 1 => (0, [311])
    | 3, 2 => (1, [311])
    | _, _ => (5, [311])
  | 37 => match r, s with
    | 0, 2 => (2, [149])
    | 1, 0 => (3, [149])
    | 2, 1 => (0, [149])
    | 3, 2 => (1, [149])
    | _, _ => (5, [149])
  | 41 => match r, s with
    | 0, 2 => (2, [83])
    | 1, 0 => (3, [83])
    | 2, 1 => (0, [83])
    | 3, 2 => (1, [83])
    | _, _ => (5, [83])
  | _ => (5, [])

def covered (l : ℕ) : Bool :=
  (List.range 5).all fun r => (List.range 3).all fun s =>
    let e := witness l r s
    decide (17 ≤ l ∧ r = 4 ∧ s = 2) || cert l (row l r s) e.1 e.2

set_option maxHeartbeats 50000000
set_option maxRecDepth 8000
theorem cover5 : covered 5 = true := by decide +kernel
theorem cover7 : covered 7 = true := by decide +kernel
theorem cover11 : covered 11 = true := by decide +kernel
theorem cover13 : covered 13 = true := by decide +kernel
theorem cover17 : covered 17 = true := by decide +kernel
theorem cover19 : covered 19 = true := by decide +kernel
theorem cover23 : covered 23 = true := by decide +kernel
theorem cover29 : covered 29 = true := by decide +kernel
theorem cover31 : covered 31 = true := by decide +kernel
theorem cover37 : covered 37 = true := by decide +kernel
theorem cover41 : covered 41 = true := by decide +kernel
end JSP546.FourSieve
