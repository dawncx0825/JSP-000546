import JSP546.FourCertificates
import JSP546.PeakCoeffs

namespace JSP546.FiveSieve
open FourSieve

def good5 (q l : ℕ) (c : ℕ → ℕ) (z t : ℕ) : Bool :=
  let x := char q l (c 0) z
  let y := char q l (c 1) (z+t)
  let u := char q l (c 2) (z+2*t)
  let v := char q l (c 3) (z+3*t)
  let w := char q l (c 4) (z+4*t)
  pair x y && pair x u && pair x v && pair x w && pair y u && pair y v &&
    pair y w && pair u v && pair u w && pair v w

def target5 (j q z t : Nat) : Bool :=
  if j < 5 then (z+j*t)%q == 0 else if j = 5 then t == 0 else false

def check5 (q l : ℕ) (c : ℕ → ℕ) (j : ℕ) : Bool :=
  (!good5 q l c 1 0 || target5 j q 1 0) &&
  (List.range q).all fun z => !good5 q l c z 1 || target5 j q z 1

def row5 (l r s i : ℕ) := 2^(peakExp 4 l 2 r i) * 3^(peakExp 4 l 3 s i)

def valid5 (l : ℕ) (c : ℕ → ℕ) (j : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs => decide (q.Prime ∧ l ∣ q-1 ∧ ¬q ∣ c j ∧ q.Coprime (product qs)) &&
              check5 q l c j && valid5 l c j qs

def cert5 (l : ℕ) (c : ℕ → ℕ) (j : ℕ) (qs : List ℕ) : Bool :=
  valid5 l c j qs &&
    decide ((if j < 5 then 4*bound l else if j = 5 then bound l else 2) ≤
      (product qs)^(if j < 5 then l else 1))

def witness5 (l r s : ℕ) : ℕ × List ℕ :=
  match l with
  | 5 => match r, s with
    | 0, 0 => (0, [11, 31, 61, 71])
    | 0, 4 => (4, [11, 31, 61, 71])
    | 1, 1 => (1, [11, 31, 41, 61, 71])
    | 2, 1 => (6, [31])
    | 2, 2 => (2, [11, 31, 41, 61, 71])
    | 2, 3 => (6, [31])
    | 2, 5 => (2, [11, 31, 41, 61, 71])
    | 3, 3 => (3, [11, 31, 41, 61, 71])
    | 4, 0 => (0, [11, 31, 61, 71])
    | 4, 4 => (4, [11, 31, 61, 71])
    | 5, 2 => (5, [11, 31, 41, 61, 71, 101, 131, 181, 191, 211, 271, 281, 311, 331, 401])
    | 5, 5 => (5, [11, 31, 41, 61, 71, 101, 131, 181, 191, 211, 271, 281, 311, 331, 401])
    | _, _ => (6, [11])
  | 7 => match r, s with
    | 0, 0 => (0, [29, 43])
    | 1, 1 => (1, [29, 43])
    | 2, 2 => (2, [29, 43])
    | 2, 5 => (2, [29, 43])
    | 3, 3 => (3, [29, 43])
    | 4, 4 => (4, [29, 43])
    | 5, 2 => (5, [29, 43, 71, 113, 127, 197, 211, 239, 281, 337])
    | 5, 5 => (5, [29, 43, 71, 113, 127, 197, 211, 239, 281, 337])
    | _, _ => (6, [29])
  | 11 => match r, s with
    | 0, 0 => (0, [23, 67])
    | 1, 1 => (1, [23, 67])
    | 2, 2 => (2, [23, 67])
    | 2, 5 => (2, [23, 67])
    | 3, 3 => (3, [23, 67])
    | 4, 4 => (4, [23, 67])
    | 5, 2 => (5, [23, 67, 89, 199, 353, 397, 419, 463, 617])
    | 5, 5 => (5, [23, 67, 89, 199, 353, 397, 419, 463, 617])
    | _, _ => (6, [23])
  | 13 => match r, s with
    | 0, 0 => (0, [53])
    | 1, 1 => (1, [53])
    | 2, 0 => (6, [79])
    | 2, 2 => (2, [53])
    | 2, 4 => (6, [79])
    | 2, 5 => (2, [53])
    | 3, 3 => (3, [53])
    | 4, 4 => (4, [53])
    | 5, 2 => (5, [53, 79, 131, 157, 313, 443, 521, 547, 599])
    | 5, 5 => (5, [53, 79, 131, 157, 313, 443, 521, 547, 599])
    | _, _ => (6, [53])
  | 17 => match r, s with
    | 0, 0 => (0, [103])
    | 1, 1 => (1, [103])
    | 2, 2 => (2, [103])
    | 2, 5 => (2, [103])
    | 3, 3 => (3, [103])
    | 4, 4 => (4, [103])
    | 5, 2 => (5, [])
    | 5, 5 => (5, [])
    | _, _ => (6, [103])
  | 19 => match r, s with
    | 0, 0 => (0, [191])
    | 1, 1 => (1, [191])
    | 2, 2 => (2, [191])
    | 2, 5 => (2, [191])
    | 3, 3 => (3, [191])
    | 4, 4 => (4, [191])
    | 5, 2 => (5, [])
    | 5, 5 => (5, [])
    | _, _ => (6, [191])
  | 23 => match r, s with
    | 0, 0 => (0, [47])
    | 1, 1 => (1, [47])
    | 2, 2 => (2, [47])
    | 2, 5 => (2, [47])
    | 3, 3 => (3, [47])
    | 4, 4 => (4, [47])
    | 5, 2 => (5, [])
    | 5, 5 => (5, [])
    | _, _ => (6, [47])
  | 29 => match r, s with
    | 0, 0 => (0, [59])
    | 1, 1 => (1, [59])
    | 2, 2 => (2, [59])
    | 2, 5 => (2, [59])
    | 3, 3 => (3, [59])
    | 4, 4 => (4, [59])
    | 5, 2 => (5, [])
    | 5, 5 => (5, [])
    | _, _ => (6, [59])
  | 31 => match r, s with
    | 0, 0 => (0, [311])
    | 1, 1 => (1, [311])
    | 2, 2 => (2, [311])
    | 2, 5 => (2, [311])
    | 3, 3 => (3, [311])
    | 4, 4 => (4, [311])
    | 5, 2 => (5, [])
    | 5, 5 => (5, [])
    | _, _ => (6, [311])
  | 37 => match r, s with
    | 0, 0 => (0, [149])
    | 1, 1 => (1, [149])
    | 2, 2 => (2, [149])
    | 2, 5 => (2, [149])
    | 3, 3 => (3, [149])
    | 4, 4 => (4, [149])
    | 5, 2 => (5, [])
    | 5, 5 => (5, [])
    | _, _ => (6, [149])
  | 41 => match r, s with
    | 0, 0 => (0, [83])
    | 1, 1 => (1, [83])
    | 2, 2 => (2, [83])
    | 2, 5 => (2, [83])
    | 3, 3 => (3, [83])
    | 4, 4 => (4, [83])
    | 5, 2 => (5, [])
    | 5, 5 => (5, [])
    | _, _ => (6, [83])
  | _ => (6, [])

def covered5 (l : ℕ) : Bool :=
  (List.range 6).all fun r => (List.range 6).all fun s =>
    let e := witness5 l r s
    let c := row5 l r s
    decide (17 ≤ l ∧ c 2 = 1 ∧ c 3 = 1) || cert5 l c e.1 e.2

set_option maxHeartbeats 50000000
set_option maxRecDepth 8000
theorem cover5 : covered5 5 = true := by decide +kernel
theorem cover7 : covered5 7 = true := by decide +kernel
theorem cover11 : covered5 11 = true := by decide +kernel
theorem cover13 : covered5 13 = true := by decide +kernel
theorem cover17 : covered5 17 = true := by decide +kernel
theorem cover19 : covered5 19 = true := by decide +kernel
theorem cover23 : covered5 23 = true := by decide +kernel
theorem cover29 : covered5 29 = true := by decide +kernel
theorem cover31 : covered5 31 = true := by decide +kernel
theorem cover37 : covered5 37 = true := by decide +kernel
theorem cover41 : covered5 41 = true := by decide +kernel
end JSP546.FiveSieve
