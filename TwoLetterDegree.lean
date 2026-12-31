/-
Numerical part of the circular proof for identities on two letters.
A step records charged degree, number of saved positions, number of
removed positions, and number of marked links consumed. The existence
of a shortest available pair, the polynomial divisibilities, and path
determinacy are separate mathematical inputs.
-/
import Std

namespace TwoLetterDegree

inductive Step : Int → Int → Int → Int → Prop where
  | adjacent {c q} (hc : 0 ≤ c) (hq : 0 ≤ q)
      (failed : q = 0 → 1 ≤ c) : Step c 1 2 q
  | two {c q left right}
      (cl : 0 ≤ left) (cr : 0 ≤ right)
      (miss : 2 ≤ q + left + right)
      (charged : 4 + left + right ≤ c) : Step c 1 3 q
  | long {c q d} (hd : 3 ≤ d) (hq : 0 ≤ q)
      (pairs : 4*(d+1)*(d-1)+2 ≤ 2*c+d*(d+1)) : Step c 1 (d+1) q
  | loops {c q} (hc : 0 ≤ c) (hq : 0 ≤ q) : Step c 2 3 q
  | parallel {c q} (hc : 1 ≤ c) (hq : 0 ≤ q) : Step c 2 4 q
  | lastParallel {c} (hc : 0 ≤ c) : Step c 2 4 1

theorem localInequality {c t l q : Int} (step : Step c t l q) :
    5*l + 1 ≤ c + 10*t + q := by
  cases step with
  | long hd hq pairs =>
    rename_i d
    have h := Int.mul_nonneg (show 0 ≤ d-3 by omega) (show 0 ≤ 3*d-2 by omega)
    grind
  | _ => omega

-- A run begins with active degree a, m active positions and h marked links.
-- It uses N distinct labels on these positions.
inductive Run : Int → Int → Int → Int → Prop where
  | stop {a m h} (ha : 0 ≤ a) (hh : 1 ≤ h)
      (fin : m ≤ 3 ∨ m*(m-1) ≤ 2*a) : Run a m h m
  | cons {a m h N c t l q : Int} (step : Step c t l q)
      (rest : Run (a-c) (m-l) (h+1-q) (N-l+t)) : Run a m h N

theorem degreeOfRun {a m h N : Int} (run : Run a m h N) :
    10*N + 1 ≤ a + 5*m + 15 + h := by
  induction run with
  | @stop a m h ha hh fin =>
    rcases fin with hm | hn
    · omega
    · have hq : (m-5)*(m-6) ≥ 0 := by
        by_cases h6 : 6 ≤ m
        · exact Int.mul_nonneg (by omega) (by omega)
        · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      grind
  | cons step _ ih =>
    have := localInequality step
    omega

theorem weighted {a b n N : Int} (run : Run a (b+1) 1 N) (needs : n < N) :
    10*(n-1) ≤ a + 5*b := by
  have := degreeOfRun run
  omega

theorem total {a b n N M : Int} (xy : Run a (b+1) 1 N) (yx : Run b (a+1) 1 M)
    (sx : n < N) (sy : n < M) : 10*(n-1) ≤ 3*(a+b) := by
  have := weighted xy sx
  have := weighted yx sy
  omega

#print axioms total

-- The plain noncrossing-matching argument records twice the active degree A,
-- the number t of identifications and Q = original length minus twice t.
inductive Simple : Int → Int → Int → Prop where
  | stop {A r : Int} (pairs : r*(r-1) ≤ A) : Simple A 0 r
  | cons {A t Q u : Int} (prev : Simple A t Q) :
      Simple (A + 3*u*u + 5*u) (t+1) (Q+u)

private theorem sq (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem slopes {A t Q : Int} (s : Simple A t Q) (p L : Int) :
    6*p*L*(Q-3) ≤ 3*(A-5*Q+9)*L*L + (t+3)*p*p := by
  induction s with
  | @stop A r pairs =>
    have h := Int.mul_le_mul_of_nonneg_right pairs (sq L)
    have hh := sq ((r-3)*L - p)
    grind
  | @cons A t Q u _ ih =>
    have h := sq (3*u*L - p)
    grind

theorem quadratic {a n s t Q : Int}
    (run : Simple (2*a) t Q) (ht : t ≤ s) (hs : 0 ≤ s)
    (small : s ≤ n-2) (size : n-s+1 ≤ Q) :
    3*(n-s-2)*(n-s-2) ≤ (2*a - 5*(n-s+1) + 9)*(s+3) := by
  let L := s+3
  let p := 3*(n-s-2)
  have hl : 0 < L := by unfold L; omega
  have hp : 0 ≤ p := by unfold p; omega
  have h := slopes run p L
  have ha := Int.mul_le_mul_of_nonneg_right ht (sq p)
  have hb := Int.mul_le_mul_of_nonneg_right size (sq L)
  have hc := Int.mul_le_mul_of_nonneg_right size (Int.mul_nonneg hp (Int.le_of_lt hl))
  apply Int.le_of_mul_le_mul_left (a := L) _ hl
  have pp : p = 3*(n-s-2) := rfl
  have ll : L = s+3 := rfl
  grind

#print axioms quadratic
end TwoLetterDegree
