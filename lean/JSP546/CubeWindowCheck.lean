import JSP546.CubeWindow
namespace JSP546.CubeMap

def possible13 (c : ℕ → ℕ) : Prop :=
  ∃ a d : Fin 13, (a.val≠0 ∨ d.val≠0) ∧
    ∀ i : Fin 8, ∃ x : Fin 13, (a.val+i.val*d.val)%13 = c i.val*x.val^3%13

instance (c : ℕ → ℕ) : Decidable (possible13 c) := by unfold possible13; infer_instance

def base (r s t : List ℕ) (i : ℕ) :=
  (r[i]?.getD 0)*(s[i]?.getD 0)*(t[i]?.getD 0)

def finalRow (r : List ℕ) : Bool :=
  (rows 3).all fun s =>
  (rows 5).all fun t =>
  bits 7 (base r s t) 8 == 0 || (rows 7).all fun v =>
    let c := cell r s t v
    bits 7 c 8 == 0 || bits 9 c 8 == 0 || slopes.any (fit c) || !decide (possible13 c)

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000000
theorem tested : (rows 2).all finalRow = true := by decide +kernel
#print axioms tested
end JSP546.CubeMap
