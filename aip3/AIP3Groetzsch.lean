import Mathlib.Tactic.LinearCombination

/-! eng: the level-3 all-triples affine integer system for 3-colouring the Groetzsch graph has no
integer solution. A partial colouring is coded in base 4: digit `i` of `n` is `0` when vertex `i` is
uncoloured and `c + 1` when it has colour `c`. `x n` is the integer variable of the partial map `n`.
The system: `x 0 = 1` (empty map), and for every proper partial map `n` on at most 2 vertices and every
uncoloured vertex `v`, the sum of `x` over the proper extensions of `n` at `v` equals `x n`.
Groetzsch graph: outer cycle 0-1-2-3-4, vertex 5+i adjacent to the cycle neighbours of i, hub 10.
Proof: 160 equations of the system add up to `2 * K = 1` (an F_2 certificate). -/

namespace EngAIP3

def E : List (ℕ × ℕ) := [(0, 1), (0, 4), (0, 6), (0, 9), (1, 2), (1, 5), (1, 7), (2, 3), (2, 6), (2, 8), (3, 4), (3, 7), (3, 9), (4, 5), (4, 8), (5, 10), (6, 10), (7, 10), (8, 10), (9, 10)]

/-- the digit of vertex `i` in the code `n` -/
def dig (n i : ℕ) : ℕ := n / 4 ^ i % 4

/-- no edge has both ends coloured with the same colour -/
def proper (n : ℕ) : Bool := E.all fun e => dig n e.1 == 0 || dig n e.1 != dig n e.2

/-- the number of coloured vertices -/
def ncol (n : ℕ) : ℕ := ((List.range 11).filter fun i => dig n i != 0).length

/-- the extension equations -/
def Eqs (x : ℕ → ℤ) : Prop :=
  ∀ n, n < 4 ^ 11 → ncol n ≤ 2 → proper n = true → ∀ v, v < 11 → dig n v = 0 →
    ((List.range 3).map fun c =>
      if proper (n + (c + 1) * 4 ^ v) = true then x (n + (c + 1) * 4 ^ v) else 0).sum = x n

def Solves (x : ℕ → ℤ) : Prop := x 0 = 1 ∧ Eqs x

theorem edges_count : E.length = 20 := by decide

theorem sum3 (x : ℕ → ℤ) (n v : ℕ) :
    ((List.range 3).map fun c =>
      if proper (n + (c + 1) * 4 ^ v) = true then x (n + (c + 1) * 4 ^ v) else 0).sum =
    (if proper (n + 1 * 4 ^ v) = true then x (n + 1 * 4 ^ v) else 0) +
      ((if proper (n + 2 * 4 ^ v) = true then x (n + 2 * 4 ^ v) else 0) +
        ((if proper (n + 3 * 4 ^ v) = true then x (n + 3 * 4 ^ v) else 0) + 0)) := rfl

theorem grp1 (x : ℕ → ℤ) (h : Eqs x) :
    (-3) * x 0 + (-2) * x 2 + (-2) * x 3 + (1) * x 4 + (1) * x 8 + (1) * x 12 + (1) * x 16 + (1) * x 17 + (1) * x 32 + (1) * x 33 + (1) * x 48 + (1) * x 49 + (1) * x 258 + (1) * x 259 + (1) * x 515 + (1) * x 770 + (1) * x 4098 + (1) * x 4099 + (1) * x 8195 + (1) * x 12290 + (1) * x 262146 + (1) * x 262147 + (1) * x 524291 + (1) * x 786434 = 0 := by
  have e1 := h 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e1
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e1
  rw [if_pos (show (proper 1 = true) by decide +kernel), if_pos (show (proper 2 = true) by decide +kernel), if_pos (show (proper 3 = true) by decide +kernel)] at e1
  have e2 := h 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e2
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e2
  rw [if_pos (show (proper 4 = true) by decide +kernel), if_pos (show (proper 8 = true) by decide +kernel), if_pos (show (proper 12 = true) by decide +kernel)] at e2
  have e3 := h 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e3
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e3
  rw [if_pos (show (proper 16 = true) by decide +kernel), if_pos (show (proper 32 = true) by decide +kernel), if_pos (show (proper 48 = true) by decide +kernel)] at e3
  have e4 := h 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e4
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e4
  rw [if_pos (show (proper 17 = true) by decide +kernel), if_pos (show (proper 33 = true) by decide +kernel), if_pos (show (proper 49 = true) by decide +kernel)] at e4
  have e5 := h 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) 4 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e5
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e5
  rw [if_pos (show (proper 258 = true) by decide +kernel), if_neg (show ¬(proper 514 = true) by decide +kernel), if_pos (show (proper 770 = true) by decide +kernel)] at e5
  have e6 := h 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) 4 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e6
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e6
  rw [if_pos (show (proper 259 = true) by decide +kernel), if_pos (show (proper 515 = true) by decide +kernel), if_neg (show ¬(proper 771 = true) by decide +kernel)] at e6
  have e7 := h 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) 6 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e7
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e7
  rw [if_pos (show (proper 4098 = true) by decide +kernel), if_neg (show ¬(proper 8194 = true) by decide +kernel), if_pos (show (proper 12290 = true) by decide +kernel)] at e7
  have e8 := h 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) 6 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e8
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e8
  rw [if_pos (show (proper 4099 = true) by decide +kernel), if_pos (show (proper 8195 = true) by decide +kernel), if_neg (show ¬(proper 12291 = true) by decide +kernel)] at e8
  have e9 := h 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) 9 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e9
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e9
  rw [if_pos (show (proper 262146 = true) by decide +kernel), if_neg (show ¬(proper 524290 = true) by decide +kernel), if_pos (show (proper 786434 = true) by decide +kernel)] at e9
  have e10 := h 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) 9 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e10
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e10
  rw [if_pos (show (proper 262147 = true) by decide +kernel), if_pos (show (proper 524291 = true) by decide +kernel), if_neg (show ¬(proper 786435 = true) by decide +kernel)] at e10
  linear_combination e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10

theorem grp2 (x : ℕ → ℤ) (h : Eqs x) :
    (-1) * x 4 + (-3) * x 8 + (-3) * x 12 + (-2) * x 16 + (1) * x 17 + (1) * x 18 + (1) * x 19 + (2) * x 24 + (2) * x 28 + (-1) * x 32 + (1) * x 33 + (1) * x 34 + (1) * x 35 + (1) * x 44 + (1) * x 56 + (1) * x 68 + (1) * x 132 + (1) * x 196 + (1) * x 1032 + (1) * x 1036 + (1) * x 2060 + (1) * x 3080 + (1) * x 16392 + (1) * x 16396 + (1) * x 32780 + (1) * x 49160 = 0 := by
  have e1 := h 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e1
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e1
  rw [if_pos (show (proper 24 = true) by decide +kernel), if_neg (show ¬(proper 40 = true) by decide +kernel), if_pos (show (proper 56 = true) by decide +kernel)] at e1
  have e2 := h 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e2
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e2
  rw [if_pos (show (proper 28 = true) by decide +kernel), if_pos (show (proper 44 = true) by decide +kernel), if_neg (show ¬(proper 60 = true) by decide +kernel)] at e2
  have e3 := h 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) 3 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e3
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e3
  rw [if_pos (show (proper 68 = true) by decide +kernel), if_pos (show (proper 132 = true) by decide +kernel), if_pos (show (proper 196 = true) by decide +kernel)] at e3
  have e4 := h 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) 5 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e4
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e4
  rw [if_pos (show (proper 1032 = true) by decide +kernel), if_neg (show ¬(proper 2056 = true) by decide +kernel), if_pos (show (proper 3080 = true) by decide +kernel)] at e4
  have e5 := h 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) 5 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e5
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e5
  rw [if_pos (show (proper 1036 = true) by decide +kernel), if_pos (show (proper 2060 = true) by decide +kernel), if_neg (show ¬(proper 3084 = true) by decide +kernel)] at e5
  have e6 := h 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) 7 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e6
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e6
  rw [if_pos (show (proper 16392 = true) by decide +kernel), if_neg (show ¬(proper 32776 = true) by decide +kernel), if_pos (show (proper 49160 = true) by decide +kernel)] at e6
  have e7 := h 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) 7 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e7
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e7
  rw [if_pos (show (proper 16396 = true) by decide +kernel), if_pos (show (proper 32780 = true) by decide +kernel), if_neg (show ¬(proper 49164 = true) by decide +kernel)] at e7
  have e8 := h 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e8
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e8
  rw [if_pos (show (proper 17 = true) by decide +kernel), if_pos (show (proper 18 = true) by decide +kernel), if_pos (show (proper 19 = true) by decide +kernel)] at e8
  have e9 := h 32 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e9
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e9
  rw [if_pos (show (proper 33 = true) by decide +kernel), if_pos (show (proper 34 = true) by decide +kernel), if_pos (show (proper 35 = true) by decide +kernel)] at e9
  have e10 := h 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e10
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e10
  rw [if_neg (show ¬(proper 20 = true) by decide +kernel), if_pos (show (proper 24 = true) by decide +kernel), if_pos (show (proper 28 = true) by decide +kernel)] at e10
  linear_combination e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10

theorem grp3 (x : ℕ → ℤ) (h : Eqs x) :
    (-1) * x 16 + (-4) * x 32 + (1) * x 36 + (1) * x 44 + (-3) * x 48 + (-1) * x 64 + (1) * x 68 + (1) * x 72 + (1) * x 76 + (1) * x 96 + (1) * x 112 + (-1) * x 128 + (1) * x 132 + (1) * x 136 + (1) * x 140 + (1) * x 176 + (1) * x 224 + (1) * x 272 + (1) * x 528 + (1) * x 784 + (1) * x 4128 + (1) * x 4144 + (1) * x 8240 + (1) * x 12320 + (1) * x 65568 + (1) * x 65584 + (1) * x 131120 + (1) * x 196640 = 0 := by
  have e1 := h 32 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e1
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e1
  rw [if_pos (show (proper 36 = true) by decide +kernel), if_neg (show ¬(proper 40 = true) by decide +kernel), if_pos (show (proper 44 = true) by decide +kernel)] at e1
  have e2 := h 32 (by decide +kernel) (by decide +kernel) (by decide +kernel) 3 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e2
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e2
  rw [if_pos (show (proper 96 = true) by decide +kernel), if_neg (show ¬(proper 160 = true) by decide +kernel), if_pos (show (proper 224 = true) by decide +kernel)] at e2
  have e3 := h 48 (by decide +kernel) (by decide +kernel) (by decide +kernel) 3 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e3
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e3
  rw [if_pos (show (proper 112 = true) by decide +kernel), if_pos (show (proper 176 = true) by decide +kernel), if_neg (show ¬(proper 240 = true) by decide +kernel)] at e3
  have e4 := h 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) 4 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e4
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e4
  rw [if_pos (show (proper 272 = true) by decide +kernel), if_pos (show (proper 528 = true) by decide +kernel), if_pos (show (proper 784 = true) by decide +kernel)] at e4
  have e5 := h 32 (by decide +kernel) (by decide +kernel) (by decide +kernel) 6 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e5
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e5
  rw [if_pos (show (proper 4128 = true) by decide +kernel), if_neg (show ¬(proper 8224 = true) by decide +kernel), if_pos (show (proper 12320 = true) by decide +kernel)] at e5
  have e6 := h 48 (by decide +kernel) (by decide +kernel) (by decide +kernel) 6 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e6
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e6
  rw [if_pos (show (proper 4144 = true) by decide +kernel), if_pos (show (proper 8240 = true) by decide +kernel), if_neg (show ¬(proper 12336 = true) by decide +kernel)] at e6
  have e7 := h 32 (by decide +kernel) (by decide +kernel) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e7
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e7
  rw [if_pos (show (proper 65568 = true) by decide +kernel), if_neg (show ¬(proper 131104 = true) by decide +kernel), if_pos (show (proper 196640 = true) by decide +kernel)] at e7
  have e8 := h 48 (by decide +kernel) (by decide +kernel) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e8
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e8
  rw [if_pos (show (proper 65584 = true) by decide +kernel), if_pos (show (proper 131120 = true) by decide +kernel), if_neg (show ¬(proper 196656 = true) by decide +kernel)] at e8
  have e9 := h 64 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e9
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e9
  rw [if_pos (show (proper 68 = true) by decide +kernel), if_pos (show (proper 72 = true) by decide +kernel), if_pos (show (proper 76 = true) by decide +kernel)] at e9
  have e10 := h 128 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e10
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e10
  rw [if_pos (show (proper 132 = true) by decide +kernel), if_pos (show (proper 136 = true) by decide +kernel), if_pos (show (proper 140 = true) by decide +kernel)] at e10
  linear_combination e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10

theorem grp4 (x : ℕ → ℤ) (h : Eqs x) :
    (-1) * x 64 + (1) * x 96 + (1) * x 112 + (-3) * x 128 + (1) * x 144 + (1) * x 176 + (-2) * x 192 + (-2) * x 256 + (1) * x 258 + (1) * x 259 + (1) * x 272 + (1) * x 288 + (1) * x 304 + (-2) * x 512 + (1) * x 513 + (1) * x 515 + (1) * x 528 + (1) * x 544 + (1) * x 560 + (1) * x 16512 + (1) * x 16576 + (1) * x 32960 + (1) * x 49280 + (1) * x 262272 + (1) * x 262336 + (1) * x 524480 + (1) * x 786560 = 0 := by
  have e1 := h 64 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e1
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e1
  rw [if_neg (show ¬(proper 80 = true) by decide +kernel), if_pos (show (proper 96 = true) by decide +kernel), if_pos (show (proper 112 = true) by decide +kernel)] at e1
  have e2 := h 128 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e2
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e2
  rw [if_pos (show (proper 144 = true) by decide +kernel), if_neg (show ¬(proper 160 = true) by decide +kernel), if_pos (show (proper 176 = true) by decide +kernel)] at e2
  have e3 := h 128 (by decide +kernel) (by decide +kernel) (by decide +kernel) 7 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e3
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e3
  rw [if_pos (show (proper 16512 = true) by decide +kernel), if_neg (show ¬(proper 32896 = true) by decide +kernel), if_pos (show (proper 49280 = true) by decide +kernel)] at e3
  have e4 := h 192 (by decide +kernel) (by decide +kernel) (by decide +kernel) 7 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e4
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e4
  rw [if_pos (show (proper 16576 = true) by decide +kernel), if_pos (show (proper 32960 = true) by decide +kernel), if_neg (show ¬(proper 49344 = true) by decide +kernel)] at e4
  have e5 := h 128 (by decide +kernel) (by decide +kernel) (by decide +kernel) 9 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e5
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e5
  rw [if_pos (show (proper 262272 = true) by decide +kernel), if_neg (show ¬(proper 524416 = true) by decide +kernel), if_pos (show (proper 786560 = true) by decide +kernel)] at e5
  have e6 := h 192 (by decide +kernel) (by decide +kernel) (by decide +kernel) 9 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e6
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e6
  rw [if_pos (show (proper 262336 = true) by decide +kernel), if_pos (show (proper 524480 = true) by decide +kernel), if_neg (show ¬(proper 786624 = true) by decide +kernel)] at e6
  have e7 := h 256 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e7
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e7
  rw [if_neg (show ¬(proper 257 = true) by decide +kernel), if_pos (show (proper 258 = true) by decide +kernel), if_pos (show (proper 259 = true) by decide +kernel)] at e7
  have e8 := h 512 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e8
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e8
  rw [if_pos (show (proper 513 = true) by decide +kernel), if_neg (show ¬(proper 514 = true) by decide +kernel), if_pos (show (proper 515 = true) by decide +kernel)] at e8
  have e9 := h 256 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e9
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e9
  rw [if_pos (show (proper 272 = true) by decide +kernel), if_pos (show (proper 288 = true) by decide +kernel), if_pos (show (proper 304 = true) by decide +kernel)] at e9
  have e10 := h 512 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e10
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e10
  rw [if_pos (show (proper 528 = true) by decide +kernel), if_pos (show (proper 544 = true) by decide +kernel), if_pos (show (proper 560 = true) by decide +kernel)] at e10
  linear_combination e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10

theorem grp5 (x : ℕ → ℤ) (h : Eqs x) :
    (-2) * x 512 + (-2) * x 768 + (-2) * x 1024 + (1) * x 1032 + (1) * x 1036 + (2) * x 1536 + (2) * x 1792 + (-2) * x 2048 + (1) * x 2052 + (1) * x 2060 + (1) * x 2304 + (2) * x 2816 + (1) * x 3584 + (-1) * x 4096 + (1) * x 4098 + (1) * x 4099 + (-1) * x 8192 + (1) * x 8193 + (1) * x 8195 + (1) * x 66048 + (1) * x 66304 + (1) * x 131840 + (1) * x 197120 = 0 := by
  have e1 := h 512 (by decide +kernel) (by decide +kernel) (by decide +kernel) 5 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e1
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e1
  rw [if_pos (show (proper 1536 = true) by decide +kernel), if_neg (show ¬(proper 2560 = true) by decide +kernel), if_pos (show (proper 3584 = true) by decide +kernel)] at e1
  have e2 := h 768 (by decide +kernel) (by decide +kernel) (by decide +kernel) 5 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e2
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e2
  rw [if_pos (show (proper 1792 = true) by decide +kernel), if_pos (show (proper 2816 = true) by decide +kernel), if_neg (show ¬(proper 3840 = true) by decide +kernel)] at e2
  have e3 := h 512 (by decide +kernel) (by decide +kernel) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e3
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e3
  rw [if_pos (show (proper 66048 = true) by decide +kernel), if_neg (show ¬(proper 131584 = true) by decide +kernel), if_pos (show (proper 197120 = true) by decide +kernel)] at e3
  have e4 := h 768 (by decide +kernel) (by decide +kernel) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e4
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e4
  rw [if_pos (show (proper 66304 = true) by decide +kernel), if_pos (show (proper 131840 = true) by decide +kernel), if_neg (show ¬(proper 197376 = true) by decide +kernel)] at e4
  have e5 := h 1024 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e5
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e5
  rw [if_neg (show ¬(proper 1028 = true) by decide +kernel), if_pos (show (proper 1032 = true) by decide +kernel), if_pos (show (proper 1036 = true) by decide +kernel)] at e5
  have e6 := h 2048 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e6
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e6
  rw [if_pos (show (proper 2052 = true) by decide +kernel), if_neg (show ¬(proper 2056 = true) by decide +kernel), if_pos (show (proper 2060 = true) by decide +kernel)] at e6
  have e7 := h 1024 (by decide +kernel) (by decide +kernel) (by decide +kernel) 4 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e7
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e7
  rw [if_neg (show ¬(proper 1280 = true) by decide +kernel), if_pos (show (proper 1536 = true) by decide +kernel), if_pos (show (proper 1792 = true) by decide +kernel)] at e7
  have e8 := h 2048 (by decide +kernel) (by decide +kernel) (by decide +kernel) 4 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e8
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e8
  rw [if_pos (show (proper 2304 = true) by decide +kernel), if_neg (show ¬(proper 2560 = true) by decide +kernel), if_pos (show (proper 2816 = true) by decide +kernel)] at e8
  have e9 := h 4096 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e9
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e9
  rw [if_neg (show ¬(proper 4097 = true) by decide +kernel), if_pos (show (proper 4098 = true) by decide +kernel), if_pos (show (proper 4099 = true) by decide +kernel)] at e9
  have e10 := h 8192 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e10
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e10
  rw [if_pos (show (proper 8193 = true) by decide +kernel), if_neg (show ¬(proper 8194 = true) by decide +kernel), if_pos (show (proper 8195 = true) by decide +kernel)] at e10
  linear_combination e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10

theorem grp6 (x : ℕ → ℤ) (h : Eqs x) :
    (-1) * x 4096 + (1) * x 4128 + (1) * x 4144 + (-1) * x 8192 + (1) * x 8208 + (1) * x 8240 + (-2) * x 16384 + (1) * x 16392 + (1) * x 16396 + (1) * x 16512 + (1) * x 16576 + (-2) * x 32768 + (1) * x 32772 + (1) * x 32780 + (1) * x 32832 + (1) * x 32960 + (-2) * x 65536 + (1) * x 65568 + (1) * x 65584 + (1) * x 66048 + (1) * x 66304 + (-2) * x 131072 + (1) * x 131088 + (1) * x 131120 + (1) * x 131328 + (1) * x 131840 = 0 := by
  have e1 := h 4096 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e1
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e1
  rw [if_neg (show ¬(proper 4112 = true) by decide +kernel), if_pos (show (proper 4128 = true) by decide +kernel), if_pos (show (proper 4144 = true) by decide +kernel)] at e1
  have e2 := h 8192 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e2
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e2
  rw [if_pos (show (proper 8208 = true) by decide +kernel), if_neg (show ¬(proper 8224 = true) by decide +kernel), if_pos (show (proper 8240 = true) by decide +kernel)] at e2
  have e3 := h 16384 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e3
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e3
  rw [if_neg (show ¬(proper 16388 = true) by decide +kernel), if_pos (show (proper 16392 = true) by decide +kernel), if_pos (show (proper 16396 = true) by decide +kernel)] at e3
  have e4 := h 32768 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e4
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e4
  rw [if_pos (show (proper 32772 = true) by decide +kernel), if_neg (show ¬(proper 32776 = true) by decide +kernel), if_pos (show (proper 32780 = true) by decide +kernel)] at e4
  have e5 := h 16384 (by decide +kernel) (by decide +kernel) (by decide +kernel) 3 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e5
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e5
  rw [if_neg (show ¬(proper 16448 = true) by decide +kernel), if_pos (show (proper 16512 = true) by decide +kernel), if_pos (show (proper 16576 = true) by decide +kernel)] at e5
  have e6 := h 32768 (by decide +kernel) (by decide +kernel) (by decide +kernel) 3 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e6
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e6
  rw [if_pos (show (proper 32832 = true) by decide +kernel), if_neg (show ¬(proper 32896 = true) by decide +kernel), if_pos (show (proper 32960 = true) by decide +kernel)] at e6
  have e7 := h 65536 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e7
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e7
  rw [if_neg (show ¬(proper 65552 = true) by decide +kernel), if_pos (show (proper 65568 = true) by decide +kernel), if_pos (show (proper 65584 = true) by decide +kernel)] at e7
  have e8 := h 131072 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e8
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e8
  rw [if_pos (show (proper 131088 = true) by decide +kernel), if_neg (show ¬(proper 131104 = true) by decide +kernel), if_pos (show (proper 131120 = true) by decide +kernel)] at e8
  have e9 := h 65536 (by decide +kernel) (by decide +kernel) (by decide +kernel) 4 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e9
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e9
  rw [if_neg (show ¬(proper 65792 = true) by decide +kernel), if_pos (show (proper 66048 = true) by decide +kernel), if_pos (show (proper 66304 = true) by decide +kernel)] at e9
  have e10 := h 131072 (by decide +kernel) (by decide +kernel) (by decide +kernel) 4 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e10
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e10
  rw [if_pos (show (proper 131328 = true) by decide +kernel), if_neg (show ¬(proper 131584 = true) by decide +kernel), if_pos (show (proper 131840 = true) by decide +kernel)] at e10
  linear_combination e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10

theorem grp7 (x : ℕ → ℤ) (h : Eqs x) :
    (-2) * x 14 + (-1) * x 18 + (2) * x 30 + (-1) * x 34 + (-1) * x 35 + (1) * x 38 + (1) * x 39 + (2) * x 46 + (-1) * x 49 + (1) * x 1038 + (1) * x 2062 + (1) * x 8241 + (-2) * x 262144 + (1) * x 262146 + (1) * x 262147 + (1) * x 262272 + (1) * x 262336 + (-2) * x 524288 + (1) * x 524289 + (1) * x 524291 + (1) * x 524352 + (1) * x 524480 = 0 := by
  have e1 := h 262144 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e1
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e1
  rw [if_neg (show ¬(proper 262145 = true) by decide +kernel), if_pos (show (proper 262146 = true) by decide +kernel), if_pos (show (proper 262147 = true) by decide +kernel)] at e1
  have e2 := h 524288 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e2
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e2
  rw [if_pos (show (proper 524289 = true) by decide +kernel), if_neg (show ¬(proper 524290 = true) by decide +kernel), if_pos (show (proper 524291 = true) by decide +kernel)] at e2
  have e3 := h 262144 (by decide +kernel) (by decide +kernel) (by decide +kernel) 3 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e3
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e3
  rw [if_neg (show ¬(proper 262208 = true) by decide +kernel), if_pos (show (proper 262272 = true) by decide +kernel), if_pos (show (proper 262336 = true) by decide +kernel)] at e3
  have e4 := h 524288 (by decide +kernel) (by decide +kernel) (by decide +kernel) 3 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e4
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e4
  rw [if_pos (show (proper 524352 = true) by decide +kernel), if_neg (show ¬(proper 524416 = true) by decide +kernel), if_pos (show (proper 524480 = true) by decide +kernel)] at e4
  have e5 := h 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e5
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e5
  rw [if_pos (show (proper 30 = true) by decide +kernel), if_pos (show (proper 46 = true) by decide +kernel), if_neg (show ¬(proper 62 = true) by decide +kernel)] at e5
  have e6 := h 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) 5 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e6
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e6
  rw [if_pos (show (proper 1038 = true) by decide +kernel), if_pos (show (proper 2062 = true) by decide +kernel), if_neg (show ¬(proper 3086 = true) by decide +kernel)] at e6
  have e7 := h 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e7
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e7
  rw [if_neg (show ¬(proper 22 = true) by decide +kernel), if_neg (show ¬(proper 26 = true) by decide +kernel), if_pos (show (proper 30 = true) by decide +kernel)] at e7
  have e8 := h 34 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e8
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e8
  rw [if_pos (show (proper 38 = true) by decide +kernel), if_neg (show ¬(proper 42 = true) by decide +kernel), if_pos (show (proper 46 = true) by decide +kernel)] at e8
  have e9 := h 35 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e9
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e9
  rw [if_pos (show (proper 39 = true) by decide +kernel), if_neg (show ¬(proper 43 = true) by decide +kernel), if_neg (show ¬(proper 47 = true) by decide +kernel)] at e9
  have e10 := h 49 (by decide +kernel) (by decide +kernel) (by decide +kernel) 6 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e10
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e10
  rw [if_neg (show ¬(proper 4145 = true) by decide +kernel), if_pos (show (proper 8241 = true) by decide +kernel), if_neg (show ¬(proper 12337 = true) by decide +kernel)] at e10
  linear_combination e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10

theorem grp8 (x : ℕ → ℤ) (h : Eqs x) :
    (-1) * x 19 + (-2) * x 67 + (-2) * x 193 + (-1) * x 513 + (1) * x 577 + (1) * x 579 + (2) * x 705 + (-1) * x 770 + (-1) * x 1026 + (1) * x 1038 + (1) * x 1794 + (-1) * x 2050 + (-1) * x 2051 + (1) * x 2054 + (1) * x 2055 + (1) * x 2062 + (1) * x 2818 + (1) * x 8211 + (1) * x 524355 + (1) * x 524481 = 0 := by
  have e1 := h 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) 6 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e1
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e1
  rw [if_neg (show ¬(proper 4115 = true) by decide +kernel), if_pos (show (proper 8211 = true) by decide +kernel), if_neg (show ¬(proper 12307 = true) by decide +kernel)] at e1
  have e2 := h 193 (by decide +kernel) (by decide +kernel) (by decide +kernel) 4 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e2
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e2
  rw [if_neg (show ¬(proper 449 = true) by decide +kernel), if_pos (show (proper 705 = true) by decide +kernel), if_neg (show ¬(proper 961 = true) by decide +kernel)] at e2
  have e3 := h 67 (by decide +kernel) (by decide +kernel) (by decide +kernel) 4 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e3
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e3
  rw [if_neg (show ¬(proper 323 = true) by decide +kernel), if_pos (show (proper 579 = true) by decide +kernel), if_neg (show ¬(proper 835 = true) by decide +kernel)] at e3
  have e4 := h 193 (by decide +kernel) (by decide +kernel) (by decide +kernel) 9 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e4
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e4
  rw [if_neg (show ¬(proper 262337 = true) by decide +kernel), if_pos (show (proper 524481 = true) by decide +kernel), if_neg (show ¬(proper 786625 = true) by decide +kernel)] at e4
  have e5 := h 67 (by decide +kernel) (by decide +kernel) (by decide +kernel) 9 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e5
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e5
  rw [if_neg (show ¬(proper 262211 = true) by decide +kernel), if_pos (show (proper 524355 = true) by decide +kernel), if_neg (show ¬(proper 786499 = true) by decide +kernel)] at e5
  have e6 := h 513 (by decide +kernel) (by decide +kernel) (by decide +kernel) 3 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e6
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e6
  rw [if_pos (show (proper 577 = true) by decide +kernel), if_neg (show ¬(proper 641 = true) by decide +kernel), if_pos (show (proper 705 = true) by decide +kernel)] at e6
  have e7 := h 770 (by decide +kernel) (by decide +kernel) (by decide +kernel) 5 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e7
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e7
  rw [if_pos (show (proper 1794 = true) by decide +kernel), if_pos (show (proper 2818 = true) by decide +kernel), if_neg (show ¬(proper 3842 = true) by decide +kernel)] at e7
  have e8 := h 1026 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e8
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e8
  rw [if_neg (show ¬(proper 1030 = true) by decide +kernel), if_neg (show ¬(proper 1034 = true) by decide +kernel), if_pos (show (proper 1038 = true) by decide +kernel)] at e8
  have e9 := h 2050 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e9
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e9
  rw [if_pos (show (proper 2054 = true) by decide +kernel), if_neg (show ¬(proper 2058 = true) by decide +kernel), if_pos (show (proper 2062 = true) by decide +kernel)] at e9
  have e10 := h 2051 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e10
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e10
  rw [if_pos (show (proper 2055 = true) by decide +kernel), if_neg (show ¬(proper 2059 = true) by decide +kernel), if_neg (show ¬(proper 2063 = true) by decide +kernel)] at e10
  linear_combination e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10

theorem grp9 (x : ℕ → ℤ) (h : Eqs x) :
    (-1) * x 1026 + (1) * x 1794 + (-1) * x 2050 + (-1) * x 2051 + (1) * x 2306 + (1) * x 2307 + (1) * x 2818 + (-1) * x 8193 + (1) * x 8209 + (1) * x 8241 + (-1) * x 12290 + (-1) * x 524289 + (1) * x 524353 + (1) * x 524481 + (-1) * x 786434 + (-1) * x 1048578 + (2) * x 1060866 + (1) * x 1835010 + (-1) * x 2097154 + (-1) * x 2097155 + (1) * x 2101250 + (1) * x 2101251 + (2) * x 2109442 + (1) * x 2883586 = 0 := by
  have e1 := h 1026 (by decide +kernel) (by decide +kernel) (by decide +kernel) 4 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e1
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e1
  rw [if_neg (show ¬(proper 1282 = true) by decide +kernel), if_neg (show ¬(proper 1538 = true) by decide +kernel), if_pos (show (proper 1794 = true) by decide +kernel)] at e1
  have e2 := h 2050 (by decide +kernel) (by decide +kernel) (by decide +kernel) 4 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e2
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e2
  rw [if_pos (show (proper 2306 = true) by decide +kernel), if_neg (show ¬(proper 2562 = true) by decide +kernel), if_pos (show (proper 2818 = true) by decide +kernel)] at e2
  have e3 := h 2051 (by decide +kernel) (by decide +kernel) (by decide +kernel) 4 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e3
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e3
  rw [if_pos (show (proper 2307 = true) by decide +kernel), if_neg (show ¬(proper 2563 = true) by decide +kernel), if_neg (show ¬(proper 2819 = true) by decide +kernel)] at e3
  have e4 := h 8193 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e4
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e4
  rw [if_pos (show (proper 8209 = true) by decide +kernel), if_neg (show ¬(proper 8225 = true) by decide +kernel), if_pos (show (proper 8241 = true) by decide +kernel)] at e4
  have e5 := h 12290 (by decide +kernel) (by decide +kernel) (by decide +kernel) 10 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e5
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e5
  rw [if_pos (show (proper 1060866 = true) by decide +kernel), if_pos (show (proper 2109442 = true) by decide +kernel), if_neg (show ¬(proper 3158018 = true) by decide +kernel)] at e5
  have e6 := h 524289 (by decide +kernel) (by decide +kernel) (by decide +kernel) 3 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e6
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e6
  rw [if_pos (show (proper 524353 = true) by decide +kernel), if_neg (show ¬(proper 524417 = true) by decide +kernel), if_pos (show (proper 524481 = true) by decide +kernel)] at e6
  have e7 := h 786434 (by decide +kernel) (by decide +kernel) (by decide +kernel) 10 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e7
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e7
  rw [if_pos (show (proper 1835010 = true) by decide +kernel), if_pos (show (proper 2883586 = true) by decide +kernel), if_neg (show ¬(proper 3932162 = true) by decide +kernel)] at e7
  have e8 := h 1048578 (by decide +kernel) (by decide +kernel) (by decide +kernel) 6 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e8
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e8
  rw [if_neg (show ¬(proper 1052674 = true) by decide +kernel), if_neg (show ¬(proper 1056770 = true) by decide +kernel), if_pos (show (proper 1060866 = true) by decide +kernel)] at e8
  have e9 := h 2097154 (by decide +kernel) (by decide +kernel) (by decide +kernel) 6 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e9
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e9
  rw [if_pos (show (proper 2101250 = true) by decide +kernel), if_neg (show ¬(proper 2105346 = true) by decide +kernel), if_pos (show (proper 2109442 = true) by decide +kernel)] at e9
  have e10 := h 2097155 (by decide +kernel) (by decide +kernel) (by decide +kernel) 6 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e10
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e10
  rw [if_pos (show (proper 2101251 = true) by decide +kernel), if_neg (show ¬(proper 2105347 = true) by decide +kernel), if_neg (show ¬(proper 2109443 = true) by decide +kernel)] at e10
  linear_combination e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10

theorem grp10 (x : ℕ → ℤ) (h : Eqs x) :
    (-1) * x 36 + (1) * x 38 + (1) * x 39 + (-1) * x 56 + (-1) * x 72 + (-1) * x 76 + (2) * x 120 + (-1) * x 136 + (-1) * x 140 + (1) * x 152 + (1) * x 156 + (2) * x 184 + (-1) * x 196 + (1) * x 32844 + (1) * x 32964 + (-1) * x 1048578 + (1) * x 1835010 + (-1) * x 2097154 + (-1) * x 2097155 + (1) * x 2359298 + (1) * x 2359299 + (1) * x 2883586 = 0 := by
  have e1 := h 1048578 (by decide +kernel) (by decide +kernel) (by decide +kernel) 9 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e1
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e1
  rw [if_neg (show ¬(proper 1310722 = true) by decide +kernel), if_neg (show ¬(proper 1572866 = true) by decide +kernel), if_pos (show (proper 1835010 = true) by decide +kernel)] at e1
  have e2 := h 2097154 (by decide +kernel) (by decide +kernel) (by decide +kernel) 9 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e2
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e2
  rw [if_pos (show (proper 2359298 = true) by decide +kernel), if_neg (show ¬(proper 2621442 = true) by decide +kernel), if_pos (show (proper 2883586 = true) by decide +kernel)] at e2
  have e3 := h 2097155 (by decide +kernel) (by decide +kernel) (by decide +kernel) 9 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e3
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e3
  rw [if_pos (show (proper 2359299 = true) by decide +kernel), if_neg (show ¬(proper 2621443 = true) by decide +kernel), if_neg (show ¬(proper 2883587 = true) by decide +kernel)] at e3
  have e4 := h 36 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e4
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e4
  rw [if_neg (show ¬(proper 37 = true) by decide +kernel), if_pos (show (proper 38 = true) by decide +kernel), if_pos (show (proper 39 = true) by decide +kernel)] at e4
  have e5 := h 56 (by decide +kernel) (by decide +kernel) (by decide +kernel) 3 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e5
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e5
  rw [if_pos (show (proper 120 = true) by decide +kernel), if_pos (show (proper 184 = true) by decide +kernel), if_neg (show ¬(proper 248 = true) by decide +kernel)] at e5
  have e6 := h 72 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e6
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e6
  rw [if_neg (show ¬(proper 88 = true) by decide +kernel), if_neg (show ¬(proper 104 = true) by decide +kernel), if_pos (show (proper 120 = true) by decide +kernel)] at e6
  have e7 := h 136 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e7
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e7
  rw [if_pos (show (proper 152 = true) by decide +kernel), if_neg (show ¬(proper 168 = true) by decide +kernel), if_pos (show (proper 184 = true) by decide +kernel)] at e7
  have e8 := h 140 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e8
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e8
  rw [if_pos (show (proper 156 = true) by decide +kernel), if_neg (show ¬(proper 172 = true) by decide +kernel), if_neg (show ¬(proper 188 = true) by decide +kernel)] at e8
  have e9 := h 196 (by decide +kernel) (by decide +kernel) (by decide +kernel) 7 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e9
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e9
  rw [if_neg (show ¬(proper 16580 = true) by decide +kernel), if_pos (show (proper 32964 = true) by decide +kernel), if_neg (show ¬(proper 49348 = true) by decide +kernel)] at e9
  have e10 := h 76 (by decide +kernel) (by decide +kernel) (by decide +kernel) 7 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e10
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e10
  rw [if_neg (show ¬(proper 16460 = true) by decide +kernel), if_pos (show (proper 32844 = true) by decide +kernel), if_neg (show ¬(proper 49228 = true) by decide +kernel)] at e10
  linear_combination e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10

theorem grp11 (x : ℕ → ℤ) (h : Eqs x) :
    (-1) * x 2052 + (1) * x 2054 + (1) * x 2055 + (-1) * x 3080 + (-1) * x 32772 + (1) * x 32836 + (1) * x 32964 + (-1) * x 49160 + (-2) * x 1048584 + (2) * x 1051656 + (2) * x 1097736 + (-2) * x 2097160 + (-2) * x 2097164 + (1) * x 2098184 + (1) * x 2098188 + (2) * x 2100232 + (1) * x 2113544 + (1) * x 2113548 + (2) * x 2146312 = 0 := by
  have e1 := h 2052 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e1
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e1
  rw [if_neg (show ¬(proper 2053 = true) by decide +kernel), if_pos (show (proper 2054 = true) by decide +kernel), if_pos (show (proper 2055 = true) by decide +kernel)] at e1
  have e2 := h 3080 (by decide +kernel) (by decide +kernel) (by decide +kernel) 10 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e2
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e2
  rw [if_pos (show (proper 1051656 = true) by decide +kernel), if_pos (show (proper 2100232 = true) by decide +kernel), if_neg (show ¬(proper 3148808 = true) by decide +kernel)] at e2
  have e3 := h 32772 (by decide +kernel) (by decide +kernel) (by decide +kernel) 3 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e3
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e3
  rw [if_pos (show (proper 32836 = true) by decide +kernel), if_neg (show ¬(proper 32900 = true) by decide +kernel), if_pos (show (proper 32964 = true) by decide +kernel)] at e3
  have e4 := h 49160 (by decide +kernel) (by decide +kernel) (by decide +kernel) 10 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e4
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e4
  rw [if_pos (show (proper 1097736 = true) by decide +kernel), if_pos (show (proper 2146312 = true) by decide +kernel), if_neg (show ¬(proper 3194888 = true) by decide +kernel)] at e4
  have e5 := h 1048584 (by decide +kernel) (by decide +kernel) (by decide +kernel) 5 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e5
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e5
  rw [if_neg (show ¬(proper 1049608 = true) by decide +kernel), if_neg (show ¬(proper 1050632 = true) by decide +kernel), if_pos (show (proper 1051656 = true) by decide +kernel)] at e5
  have e6 := h 2097160 (by decide +kernel) (by decide +kernel) (by decide +kernel) 5 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e6
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e6
  rw [if_pos (show (proper 2098184 = true) by decide +kernel), if_neg (show ¬(proper 2099208 = true) by decide +kernel), if_pos (show (proper 2100232 = true) by decide +kernel)] at e6
  have e7 := h 2097164 (by decide +kernel) (by decide +kernel) (by decide +kernel) 5 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e7
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e7
  rw [if_pos (show (proper 2098188 = true) by decide +kernel), if_neg (show ¬(proper 2099212 = true) by decide +kernel), if_neg (show ¬(proper 2100236 = true) by decide +kernel)] at e7
  have e8 := h 1048584 (by decide +kernel) (by decide +kernel) (by decide +kernel) 7 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e8
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e8
  rw [if_neg (show ¬(proper 1064968 = true) by decide +kernel), if_neg (show ¬(proper 1081352 = true) by decide +kernel), if_pos (show (proper 1097736 = true) by decide +kernel)] at e8
  have e9 := h 2097160 (by decide +kernel) (by decide +kernel) (by decide +kernel) 7 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e9
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e9
  rw [if_pos (show (proper 2113544 = true) by decide +kernel), if_neg (show ¬(proper 2129928 = true) by decide +kernel), if_pos (show (proper 2146312 = true) by decide +kernel)] at e9
  have e10 := h 2097164 (by decide +kernel) (by decide +kernel) (by decide +kernel) 7 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e10
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e10
  rw [if_pos (show (proper 2113548 = true) by decide +kernel), if_neg (show ¬(proper 2129932 = true) by decide +kernel), if_neg (show ¬(proper 2146316 = true) by decide +kernel)] at e10
  linear_combination e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10

theorem grp12 (x : ℕ → ℤ) (h : Eqs x) :
    (-1) * x 144 + (1) * x 152 + (1) * x 156 + (-1) * x 224 + (-1) * x 288 + (-1) * x 304 + (2) * x 480 + (-1) * x 544 + (-1) * x 560 + (1) * x 608 + (1) * x 624 + (2) * x 736 + (-1) * x 784 + (-1) * x 8208 + (1) * x 8209 + (1) * x 8211 + (-1) * x 12320 + (-1) * x 131088 + (1) * x 131344 + (1) * x 131376 + (2) * x 131856 + (1) * x 1060896 + (1) * x 2109472 = 0 := by
  have e1 := h 144 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e1
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e1
  rw [if_neg (show ¬(proper 148 = true) by decide +kernel), if_pos (show (proper 152 = true) by decide +kernel), if_pos (show (proper 156 = true) by decide +kernel)] at e1
  have e2 := h 224 (by decide +kernel) (by decide +kernel) (by decide +kernel) 4 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e2
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e2
  rw [if_pos (show (proper 480 = true) by decide +kernel), if_pos (show (proper 736 = true) by decide +kernel), if_neg (show ¬(proper 992 = true) by decide +kernel)] at e2
  have e3 := h 288 (by decide +kernel) (by decide +kernel) (by decide +kernel) 3 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e3
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e3
  rw [if_neg (show ¬(proper 352 = true) by decide +kernel), if_neg (show ¬(proper 416 = true) by decide +kernel), if_pos (show (proper 480 = true) by decide +kernel)] at e3
  have e4 := h 544 (by decide +kernel) (by decide +kernel) (by decide +kernel) 3 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e4
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e4
  rw [if_pos (show (proper 608 = true) by decide +kernel), if_neg (show ¬(proper 672 = true) by decide +kernel), if_pos (show (proper 736 = true) by decide +kernel)] at e4
  have e5 := h 560 (by decide +kernel) (by decide +kernel) (by decide +kernel) 3 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e5
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e5
  rw [if_pos (show (proper 624 = true) by decide +kernel), if_neg (show ¬(proper 688 = true) by decide +kernel), if_neg (show ¬(proper 752 = true) by decide +kernel)] at e5
  have e6 := h 784 (by decide +kernel) (by decide +kernel) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e6
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e6
  rw [if_neg (show ¬(proper 66320 = true) by decide +kernel), if_pos (show (proper 131856 = true) by decide +kernel), if_neg (show ¬(proper 197392 = true) by decide +kernel)] at e6
  have e7 := h 304 (by decide +kernel) (by decide +kernel) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e7
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e7
  rw [if_neg (show ¬(proper 65840 = true) by decide +kernel), if_pos (show (proper 131376 = true) by decide +kernel), if_neg (show ¬(proper 196912 = true) by decide +kernel)] at e7
  have e8 := h 8208 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e8
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e8
  rw [if_pos (show (proper 8209 = true) by decide +kernel), if_neg (show ¬(proper 8210 = true) by decide +kernel), if_pos (show (proper 8211 = true) by decide +kernel)] at e8
  have e9 := h 12320 (by decide +kernel) (by decide +kernel) (by decide +kernel) 10 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e9
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e9
  rw [if_pos (show (proper 1060896 = true) by decide +kernel), if_pos (show (proper 2109472 = true) by decide +kernel), if_neg (show ¬(proper 3158048 = true) by decide +kernel)] at e9
  have e10 := h 131088 (by decide +kernel) (by decide +kernel) (by decide +kernel) 4 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e10
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e10
  rw [if_pos (show (proper 131344 = true) by decide +kernel), if_neg (show ¬(proper 131600 = true) by decide +kernel), if_pos (show (proper 131856 = true) by decide +kernel)] at e10
  linear_combination e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10

theorem grp13 (x : ℕ → ℤ) (h : Eqs x) :
    (-2) * x 576 + (1) * x 577 + (1) * x 579 + (1) * x 608 + (1) * x 624 + (-1) * x 32832 + (1) * x 32836 + (1) * x 32844 + (-1) * x 196640 + (-2) * x 1048608 + (1) * x 1060896 + (2) * x 1245216 + (-2) * x 2097184 + (-2) * x 2097200 + (1) * x 2101280 + (1) * x 2101296 + (1) * x 2109472 + (1) * x 2162720 + (1) * x 2162736 + (2) * x 2293792 = 0 := by
  have e1 := h 196640 (by decide +kernel) (by decide +kernel) (by decide +kernel) 10 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e1
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e1
  rw [if_pos (show (proper 1245216 = true) by decide +kernel), if_pos (show (proper 2293792 = true) by decide +kernel), if_neg (show ¬(proper 3342368 = true) by decide +kernel)] at e1
  have e2 := h 1048608 (by decide +kernel) (by decide +kernel) (by decide +kernel) 6 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e2
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e2
  rw [if_neg (show ¬(proper 1052704 = true) by decide +kernel), if_neg (show ¬(proper 1056800 = true) by decide +kernel), if_pos (show (proper 1060896 = true) by decide +kernel)] at e2
  have e3 := h 2097184 (by decide +kernel) (by decide +kernel) (by decide +kernel) 6 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e3
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e3
  rw [if_pos (show (proper 2101280 = true) by decide +kernel), if_neg (show ¬(proper 2105376 = true) by decide +kernel), if_pos (show (proper 2109472 = true) by decide +kernel)] at e3
  have e4 := h 2097200 (by decide +kernel) (by decide +kernel) (by decide +kernel) 6 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e4
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e4
  rw [if_pos (show (proper 2101296 = true) by decide +kernel), if_neg (show ¬(proper 2105392 = true) by decide +kernel), if_neg (show ¬(proper 2109488 = true) by decide +kernel)] at e4
  have e5 := h 1048608 (by decide +kernel) (by decide +kernel) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e5
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e5
  rw [if_neg (show ¬(proper 1114144 = true) by decide +kernel), if_neg (show ¬(proper 1179680 = true) by decide +kernel), if_pos (show (proper 1245216 = true) by decide +kernel)] at e5
  have e6 := h 2097184 (by decide +kernel) (by decide +kernel) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e6
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e6
  rw [if_pos (show (proper 2162720 = true) by decide +kernel), if_neg (show ¬(proper 2228256 = true) by decide +kernel), if_pos (show (proper 2293792 = true) by decide +kernel)] at e6
  have e7 := h 2097200 (by decide +kernel) (by decide +kernel) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e7
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e7
  rw [if_pos (show (proper 2162736 = true) by decide +kernel), if_neg (show ¬(proper 2228272 = true) by decide +kernel), if_neg (show ¬(proper 2293808 = true) by decide +kernel)] at e7
  have e8 := h 576 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e8
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e8
  rw [if_pos (show (proper 577 = true) by decide +kernel), if_neg (show ¬(proper 578 = true) by decide +kernel), if_pos (show (proper 579 = true) by decide +kernel)] at e8
  have e9 := h 576 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e9
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e9
  rw [if_neg (show ¬(proper 592 = true) by decide +kernel), if_pos (show (proper 608 = true) by decide +kernel), if_pos (show (proper 624 = true) by decide +kernel)] at e9
  have e10 := h 32832 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e10
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e10
  rw [if_pos (show (proper 32836 = true) by decide +kernel), if_neg (show ¬(proper 32840 = true) by decide +kernel), if_pos (show (proper 32844 = true) by decide +kernel)] at e10
  linear_combination e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10

theorem grp14 (x : ℕ → ℤ) (h : Eqs x) :
    (-1) * x 2304 + (1) * x 2306 + (1) * x 2307 + (-1) * x 49280 + (-1) * x 524352 + (1) * x 524353 + (1) * x 524355 + (-1) * x 786560 + (-2) * x 1048704 + (2) * x 1097856 + (2) * x 1835136 + (-2) * x 2097280 + (-2) * x 2097344 + (1) * x 2113664 + (1) * x 2113728 + (2) * x 2146432 + (1) * x 2359424 + (1) * x 2359488 + (2) * x 2883712 = 0 := by
  have e1 := h 49280 (by decide +kernel) (by decide +kernel) (by decide +kernel) 10 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e1
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e1
  rw [if_pos (show (proper 1097856 = true) by decide +kernel), if_pos (show (proper 2146432 = true) by decide +kernel), if_neg (show ¬(proper 3195008 = true) by decide +kernel)] at e1
  have e2 := h 524352 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e2
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e2
  rw [if_pos (show (proper 524353 = true) by decide +kernel), if_neg (show ¬(proper 524354 = true) by decide +kernel), if_pos (show (proper 524355 = true) by decide +kernel)] at e2
  have e3 := h 786560 (by decide +kernel) (by decide +kernel) (by decide +kernel) 10 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e3
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e3
  rw [if_pos (show (proper 1835136 = true) by decide +kernel), if_pos (show (proper 2883712 = true) by decide +kernel), if_neg (show ¬(proper 3932288 = true) by decide +kernel)] at e3
  have e4 := h 1048704 (by decide +kernel) (by decide +kernel) (by decide +kernel) 7 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e4
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e4
  rw [if_neg (show ¬(proper 1065088 = true) by decide +kernel), if_neg (show ¬(proper 1081472 = true) by decide +kernel), if_pos (show (proper 1097856 = true) by decide +kernel)] at e4
  have e5 := h 2097280 (by decide +kernel) (by decide +kernel) (by decide +kernel) 7 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e5
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e5
  rw [if_pos (show (proper 2113664 = true) by decide +kernel), if_neg (show ¬(proper 2130048 = true) by decide +kernel), if_pos (show (proper 2146432 = true) by decide +kernel)] at e5
  have e6 := h 2097344 (by decide +kernel) (by decide +kernel) (by decide +kernel) 7 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e6
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e6
  rw [if_pos (show (proper 2113728 = true) by decide +kernel), if_neg (show ¬(proper 2130112 = true) by decide +kernel), if_neg (show ¬(proper 2146496 = true) by decide +kernel)] at e6
  have e7 := h 1048704 (by decide +kernel) (by decide +kernel) (by decide +kernel) 9 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e7
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e7
  rw [if_neg (show ¬(proper 1310848 = true) by decide +kernel), if_neg (show ¬(proper 1572992 = true) by decide +kernel), if_pos (show (proper 1835136 = true) by decide +kernel)] at e7
  have e8 := h 2097280 (by decide +kernel) (by decide +kernel) (by decide +kernel) 9 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e8
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e8
  rw [if_pos (show (proper 2359424 = true) by decide +kernel), if_neg (show ¬(proper 2621568 = true) by decide +kernel), if_pos (show (proper 2883712 = true) by decide +kernel)] at e8
  have e9 := h 2097344 (by decide +kernel) (by decide +kernel) (by decide +kernel) 9 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e9
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e9
  rw [if_pos (show (proper 2359488 = true) by decide +kernel), if_neg (show ¬(proper 2621632 = true) by decide +kernel), if_neg (show ¬(proper 2883776 = true) by decide +kernel)] at e9
  have e10 := h 2304 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e10
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e10
  rw [if_neg (show ¬(proper 2305 = true) by decide +kernel), if_pos (show (proper 2306 = true) by decide +kernel), if_pos (show (proper 2307 = true) by decide +kernel)] at e10
  linear_combination e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10

theorem grp15 (x : ℕ → ℤ) (h : Eqs x) :
    (-1) * x 3584 + (-1) * x 131328 + (1) * x 131344 + (1) * x 131376 + (-1) * x 197120 + (-2) * x 1049088 + (2) * x 1052160 + (2) * x 1245696 + (-2) * x 2097664 + (-2) * x 2097920 + (-1) * x 2098176 + (1) * x 2098184 + (1) * x 2098188 + (1) * x 2098688 + (1) * x 2098944 + (2) * x 2100736 + (1) * x 2163200 + (1) * x 2163456 + (2) * x 2294272 = 0 := by
  have e1 := h 3584 (by decide +kernel) (by decide +kernel) (by decide +kernel) 10 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e1
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e1
  rw [if_pos (show (proper 1052160 = true) by decide +kernel), if_pos (show (proper 2100736 = true) by decide +kernel), if_neg (show ¬(proper 3149312 = true) by decide +kernel)] at e1
  have e2 := h 131328 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e2
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e2
  rw [if_pos (show (proper 131344 = true) by decide +kernel), if_neg (show ¬(proper 131360 = true) by decide +kernel), if_pos (show (proper 131376 = true) by decide +kernel)] at e2
  have e3 := h 197120 (by decide +kernel) (by decide +kernel) (by decide +kernel) 10 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e3
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e3
  rw [if_pos (show (proper 1245696 = true) by decide +kernel), if_pos (show (proper 2294272 = true) by decide +kernel), if_neg (show ¬(proper 3342848 = true) by decide +kernel)] at e3
  have e4 := h 1049088 (by decide +kernel) (by decide +kernel) (by decide +kernel) 5 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e4
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e4
  rw [if_neg (show ¬(proper 1050112 = true) by decide +kernel), if_neg (show ¬(proper 1051136 = true) by decide +kernel), if_pos (show (proper 1052160 = true) by decide +kernel)] at e4
  have e5 := h 2097664 (by decide +kernel) (by decide +kernel) (by decide +kernel) 5 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e5
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e5
  rw [if_pos (show (proper 2098688 = true) by decide +kernel), if_neg (show ¬(proper 2099712 = true) by decide +kernel), if_pos (show (proper 2100736 = true) by decide +kernel)] at e5
  have e6 := h 2097920 (by decide +kernel) (by decide +kernel) (by decide +kernel) 5 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e6
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e6
  rw [if_pos (show (proper 2098944 = true) by decide +kernel), if_neg (show ¬(proper 2099968 = true) by decide +kernel), if_neg (show ¬(proper 2100992 = true) by decide +kernel)] at e6
  have e7 := h 1049088 (by decide +kernel) (by decide +kernel) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e7
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e7
  rw [if_neg (show ¬(proper 1114624 = true) by decide +kernel), if_neg (show ¬(proper 1180160 = true) by decide +kernel), if_pos (show (proper 1245696 = true) by decide +kernel)] at e7
  have e8 := h 2097664 (by decide +kernel) (by decide +kernel) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e8
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e8
  rw [if_pos (show (proper 2163200 = true) by decide +kernel), if_neg (show ¬(proper 2228736 = true) by decide +kernel), if_pos (show (proper 2294272 = true) by decide +kernel)] at e8
  have e9 := h 2097920 (by decide +kernel) (by decide +kernel) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e9
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e9
  rw [if_pos (show (proper 2163456 = true) by decide +kernel), if_neg (show ¬(proper 2228992 = true) by decide +kernel), if_neg (show ¬(proper 2294528 = true) by decide +kernel)] at e9
  have e10 := h 2098176 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e10
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e10
  rw [if_neg (show ¬(proper 2098180 = true) by decide +kernel), if_pos (show (proper 2098184 = true) by decide +kernel), if_pos (show (proper 2098188 = true) by decide +kernel)] at e10
  linear_combination e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10

theorem grp16 (x : ℕ → ℤ) (h : Eqs x) :
    (-1) * x 2098176 + (1) * x 2098688 + (1) * x 2098944 + (-2) * x 2101248 + (1) * x 2101250 + (1) * x 2101251 + (1) * x 2101280 + (1) * x 2101296 + (-2) * x 2113536 + (1) * x 2113544 + (1) * x 2113548 + (1) * x 2113664 + (1) * x 2113728 + (-2) * x 2162688 + (1) * x 2162720 + (1) * x 2162736 + (1) * x 2163200 + (1) * x 2163456 + (-2) * x 2359296 + (1) * x 2359298 + (1) * x 2359299 + (1) * x 2359424 + (1) * x 2359488 = 0 := by
  have e1 := h 2098176 (by decide +kernel) (by decide +kernel) (by decide +kernel) 4 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e1
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e1
  rw [if_neg (show ¬(proper 2098432 = true) by decide +kernel), if_pos (show (proper 2098688 = true) by decide +kernel), if_pos (show (proper 2098944 = true) by decide +kernel)] at e1
  have e2 := h 2101248 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e2
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e2
  rw [if_neg (show ¬(proper 2101249 = true) by decide +kernel), if_pos (show (proper 2101250 = true) by decide +kernel), if_pos (show (proper 2101251 = true) by decide +kernel)] at e2
  have e3 := h 2101248 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e3
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e3
  rw [if_neg (show ¬(proper 2101264 = true) by decide +kernel), if_pos (show (proper 2101280 = true) by decide +kernel), if_pos (show (proper 2101296 = true) by decide +kernel)] at e3
  have e4 := h 2113536 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e4
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e4
  rw [if_neg (show ¬(proper 2113540 = true) by decide +kernel), if_pos (show (proper 2113544 = true) by decide +kernel), if_pos (show (proper 2113548 = true) by decide +kernel)] at e4
  have e5 := h 2113536 (by decide +kernel) (by decide +kernel) (by decide +kernel) 3 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e5
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e5
  rw [if_neg (show ¬(proper 2113600 = true) by decide +kernel), if_pos (show (proper 2113664 = true) by decide +kernel), if_pos (show (proper 2113728 = true) by decide +kernel)] at e5
  have e6 := h 2162688 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e6
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e6
  rw [if_neg (show ¬(proper 2162704 = true) by decide +kernel), if_pos (show (proper 2162720 = true) by decide +kernel), if_pos (show (proper 2162736 = true) by decide +kernel)] at e6
  have e7 := h 2162688 (by decide +kernel) (by decide +kernel) (by decide +kernel) 4 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e7
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e7
  rw [if_neg (show ¬(proper 2162944 = true) by decide +kernel), if_pos (show (proper 2163200 = true) by decide +kernel), if_pos (show (proper 2163456 = true) by decide +kernel)] at e7
  have e8 := h 2359296 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e8
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e8
  rw [if_neg (show ¬(proper 2359297 = true) by decide +kernel), if_pos (show (proper 2359298 = true) by decide +kernel), if_pos (show (proper 2359299 = true) by decide +kernel)] at e8
  have e9 := h 2359296 (by decide +kernel) (by decide +kernel) (by decide +kernel) 3 (by decide +kernel) (by decide +kernel)
  rw [sum3] at e9
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e9
  rw [if_neg (show ¬(proper 2359360 = true) by decide +kernel), if_pos (show (proper 2359424 = true) by decide +kernel), if_pos (show (proper 2359488 = true) by decide +kernel)] at e9
  linear_combination e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9

theorem no_integer_solution : ¬ ∃ x : ℕ → ℤ, Solves x := by
  rintro ⟨x, h0, h⟩
  have hK : 2 * ((-1) * x 0 + (-1) * x 2 + (-1) * x 3 + (-1) * x 8 + (-1) * x 12 + (-1) * x 14 + (-1) * x 16 + (1) * x 17 + (1) * x 24 + (1) * x 28 + (1) * x 30 + (-2) * x 32 + (1) * x 33 + (1) * x 38 + (1) * x 39 + (1) * x 44 + (1) * x 46 + (-1) * x 48 + (-1) * x 64 + (-1) * x 67 + (1) * x 68 + (1) * x 96 + (1) * x 112 + (1) * x 120 + (-2) * x 128 + (1) * x 132 + (1) * x 152 + (1) * x 156 + (1) * x 176 + (1) * x 184 + (-1) * x 192 + (-1) * x 193 + (-1) * x 256 + (1) * x 258 + (1) * x 259 + (1) * x 272 + (1) * x 480 + (-2) * x 512 + (1) * x 515 + (1) * x 528 + (-1) * x 576 + (1) * x 577 + (1) * x 579 + (1) * x 608 + (1) * x 624 + (1) * x 705 + (1) * x 736 + (-1) * x 768 + (-1) * x 1024 + (-1) * x 1026 + (1) * x 1032 + (1) * x 1036 + (1) * x 1038 + (1) * x 1536 + (1) * x 1792 + (1) * x 1794 + (-1) * x 2048 + (-1) * x 2050 + (-1) * x 2051 + (1) * x 2054 + (1) * x 2055 + (1) * x 2060 + (1) * x 2062 + (1) * x 2306 + (1) * x 2307 + (1) * x 2816 + (1) * x 2818 + (-1) * x 4096 + (1) * x 4098 + (1) * x 4099 + (1) * x 4128 + (1) * x 4144 + (-1) * x 8192 + (1) * x 8195 + (1) * x 8209 + (1) * x 8211 + (1) * x 8240 + (1) * x 8241 + (-1) * x 16384 + (1) * x 16392 + (1) * x 16396 + (1) * x 16512 + (1) * x 16576 + (-1) * x 32768 + (1) * x 32780 + (1) * x 32836 + (1) * x 32844 + (1) * x 32960 + (1) * x 32964 + (-1) * x 65536 + (1) * x 65568 + (1) * x 65584 + (1) * x 66048 + (1) * x 66304 + (-1) * x 131072 + (1) * x 131120 + (1) * x 131344 + (1) * x 131376 + (1) * x 131840 + (1) * x 131856 + (-1) * x 262144 + (1) * x 262146 + (1) * x 262147 + (1) * x 262272 + (1) * x 262336 + (-1) * x 524288 + (1) * x 524291 + (1) * x 524353 + (1) * x 524355 + (1) * x 524480 + (1) * x 524481 + (-1) * x 1048578 + (-1) * x 1048584 + (-1) * x 1048608 + (-1) * x 1048704 + (-1) * x 1049088 + (1) * x 1051656 + (1) * x 1052160 + (1) * x 1060866 + (1) * x 1060896 + (1) * x 1097736 + (1) * x 1097856 + (1) * x 1245216 + (1) * x 1245696 + (1) * x 1835010 + (1) * x 1835136 + (-1) * x 2097154 + (-1) * x 2097155 + (-1) * x 2097160 + (-1) * x 2097164 + (-1) * x 2097184 + (-1) * x 2097200 + (-1) * x 2097280 + (-1) * x 2097344 + (-1) * x 2097664 + (-1) * x 2097920 + (-1) * x 2098176 + (1) * x 2098184 + (1) * x 2098188 + (1) * x 2098688 + (1) * x 2098944 + (1) * x 2100232 + (1) * x 2100736 + (-1) * x 2101248 + (1) * x 2101250 + (1) * x 2101251 + (1) * x 2101280 + (1) * x 2101296 + (1) * x 2109442 + (1) * x 2109472 + (-1) * x 2113536 + (1) * x 2113544 + (1) * x 2113548 + (1) * x 2113664 + (1) * x 2113728 + (1) * x 2146312 + (1) * x 2146432 + (-1) * x 2162688 + (1) * x 2162720 + (1) * x 2162736 + (1) * x 2163200 + (1) * x 2163456 + (1) * x 2293792 + (1) * x 2294272 + (-1) * x 2359296 + (1) * x 2359298 + (1) * x 2359299 + (1) * x 2359424 + (1) * x 2359488 + (1) * x 2883586 + (1) * x 2883712) = 1 := by
    linear_combination h0 + grp1 x h + grp2 x h + grp3 x h + grp4 x h + grp5 x h + grp6 x h + grp7 x h + grp8 x h + grp9 x h + grp10 x h + grp11 x h + grp12 x h + grp13 x h + grp14 x h + grp15 x h + grp16 x h
  omega

end EngAIP3
