import Mathlib.Tactic.Ring

/-! eng: the level-3 all-triples affine integer system for 3-colouring the Moser spindle HAS an integer
solution. A partial colouring is coded in base 4: digit `i` of `n` is `0` when vertex `i` is uncoloured
and `c + 1` when it has colour `c`. `x n` is the integer variable of the partial map `n`.
The system: `x 0 = 1` (empty map), and for every proper partial map `n` on at most 2 vertices and every
uncoloured vertex `v`, the sum of `x` over the proper extensions of `n` at `v` equals `x n`.
Moser spindle: edges 01 02 12 13 23 04 05 45 46 56 36. -/

namespace EngAIP3Moser

def E : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (0, 4), (0, 5), (4, 5), (4, 6), (5, 6), (3, 6)]

/-- the digit of vertex `i` in the code `n` -/
def dig (n i : ℕ) : ℕ := n / 4 ^ i % 4

/-- no edge has both ends coloured with the same colour -/
def proper (n : ℕ) : Bool := E.all fun e => dig n e.1 == 0 || dig n e.1 != dig n e.2

/-- the number of coloured vertices -/
def ncol (n : ℕ) : ℕ := ((List.range 7).filter fun i => dig n i != 0).length

def Solves (x : ℕ → ℤ) : Prop :=
  x 0 = 1 ∧ ∀ n, n < 4 ^ 7 → ncol n ≤ 2 → proper n = true → ∀ v, v < 7 → dig n v = 0 →
    ((List.range 3).map fun c =>
      if proper (n + (c + 1) * 4 ^ v) = true then x (n + (c + 1) * 4 ^ v) else 0).sum = x n

/-- the 159 nonzero values of the solution, by code (kept for reference; `sol` is a search tree on it) -/
def table : List (ℕ × ℤ) := [(0, 1), (3, 1), (4, 1), (7, 1), (32, 1), (35, 1), (36, 1), (39, 1), (130, -1), (131, 1), (134, -1), (135, 1), (146, -1), (147, 1), (192, 1), (194, 1), (196, 1), (198, 1), (210, 1), (211, -1), (224, 1), (227, 1), (228, 1), (256, 1), (259, 1), (260, 1), (263, 1), (288, 1), (291, 1), (292, 1), (386, -1), (387, 1), (448, 1), (450, 1), (452, 1), (480, 1), (1040, -1), (1043, -1), (1048, -1), (1056, 1), (1059, 1), (1060, 1), (1076, -1), (1080, 1), (1088, -1), (1091, -1), (1096, -1), (1120, -1), (1154, -1), (1155, 1), (1216, 1), (1218, 1), (1224, 1), (1232, -1), (1248, 2), (1552, -1), (1568, 1), (1600, -1), (1728, 1), (2048, 1), (2051, 1), (2052, 1), (2055, 1), (2064, 1), (2067, 1), (2072, 1), (2100, 1), (2104, -1), (2112, 1), (2115, 1), (2120, 1), (2144, 1), (2244, 1), (2248, -1), (2256, 1), (2272, -1), (2304, 1), (2307, 1), (2308, 1), (2320, 1), (2368, 1), (3344, -1), (3360, 1), (3392, -1), (3520, 1), (3600, 1), (3616, -1), (3648, 1), (3776, -1), (4097, -1), (4099, 1), (4102, -1), (4103, 1), (4109, -1), (4110, 1), (4129, -1), (4131, 1), (4226, -1), (4227, 1), (4289, -1), (4290, 1), (4609, -1), (4611, 1), (6145, -1), (6147, 1), (8196, 1), (8198, 1), (8200, -1), (8201, -1), (8205, 1), (8206, -1), (8244, 1), (8248, -1), (8256, -1), (8257, -1), (8264, -1), (8288, -1), (8384, 1), (8385, 1), (8388, 1), (8416, 1), (8452, 1), (8456, -1), (8512, -1), (8640, 1), (9220, 1), (9224, -1), (9280, -1), (9408, 1), (12288, 1), (12289, 1), (12296, 1), (12297, 1), (12320, 1), (12321, 1), (12324, 1), (12340, -1), (12344, 1), (12352, 1), (12353, 1), (12360, 1), (12384, 1), (12544, 1), (12547, 1), (12552, 1), (12576, 1), (12608, 1), (12801, 1), (12803, -1), (13316, -1), (13320, 1), (13328, -1), (13344, 1), (14336, 1), (14337, 1), (14340, 1), (14352, 1), (14400, 1), (14592, 1)]

/-- the solution: a binary search tree over the codes in `table` -/
def sol (n : ℕ) : ℤ := (if n < 2320 then (if n < 1056 then (if n < 211 then (if n < 131 then (if n < 32 then (if n < 4 then (if n = 0 then (1 : ℤ) else if n = 3 then (1 : ℤ) else 0) else (if n = 4 then (1 : ℤ) else if n = 7 then (1 : ℤ) else 0)) else (if n < 36 then (if n = 32 then (1 : ℤ) else if n = 35 then (1 : ℤ) else 0) else (if n < 39 then (if n = 36 then (1 : ℤ) else 0) else (if n = 39 then (1 : ℤ) else if n = 130 then (-1 : ℤ) else 0)))) else (if n < 192 then (if n < 135 then (if n = 131 then (1 : ℤ) else if n = 134 then (-1 : ℤ) else 0) else (if n < 146 then (if n = 135 then (1 : ℤ) else 0) else (if n = 146 then (-1 : ℤ) else if n = 147 then (1 : ℤ) else 0))) else (if n < 196 then (if n = 192 then (1 : ℤ) else if n = 194 then (1 : ℤ) else 0) else (if n < 198 then (if n = 196 then (1 : ℤ) else 0) else (if n = 198 then (1 : ℤ) else if n = 210 then (1 : ℤ) else 0))))) else (if n < 292 then (if n < 259 then (if n < 227 then (if n = 211 then (-1 : ℤ) else if n = 224 then (1 : ℤ) else 0) else (if n < 228 then (if n = 227 then (1 : ℤ) else 0) else (if n = 228 then (1 : ℤ) else if n = 256 then (1 : ℤ) else 0))) else (if n < 263 then (if n = 259 then (1 : ℤ) else if n = 260 then (1 : ℤ) else 0) else (if n < 288 then (if n = 263 then (1 : ℤ) else 0) else (if n = 288 then (1 : ℤ) else if n = 291 then (1 : ℤ) else 0)))) else (if n < 452 then (if n < 387 then (if n = 292 then (1 : ℤ) else if n = 386 then (-1 : ℤ) else 0) else (if n < 448 then (if n = 387 then (1 : ℤ) else 0) else (if n = 448 then (1 : ℤ) else if n = 450 then (1 : ℤ) else 0))) else (if n < 1040 then (if n = 452 then (1 : ℤ) else if n = 480 then (1 : ℤ) else 0) else (if n < 1043 then (if n = 1040 then (-1 : ℤ) else 0) else (if n = 1043 then (-1 : ℤ) else if n = 1048 then (-1 : ℤ) else 0)))))) else (if n < 2048 then (if n < 1155 then (if n < 1088 then (if n < 1060 then (if n = 1056 then (1 : ℤ) else if n = 1059 then (1 : ℤ) else 0) else (if n < 1076 then (if n = 1060 then (1 : ℤ) else 0) else (if n = 1076 then (-1 : ℤ) else if n = 1080 then (1 : ℤ) else 0))) else (if n < 1096 then (if n = 1088 then (-1 : ℤ) else if n = 1091 then (-1 : ℤ) else 0) else (if n < 1120 then (if n = 1096 then (-1 : ℤ) else 0) else (if n = 1120 then (-1 : ℤ) else if n = 1154 then (-1 : ℤ) else 0)))) else (if n < 1248 then (if n < 1218 then (if n = 1155 then (1 : ℤ) else if n = 1216 then (1 : ℤ) else 0) else (if n < 1224 then (if n = 1218 then (1 : ℤ) else 0) else (if n = 1224 then (1 : ℤ) else if n = 1232 then (-1 : ℤ) else 0))) else (if n < 1568 then (if n = 1248 then (2 : ℤ) else if n = 1552 then (-1 : ℤ) else 0) else (if n < 1600 then (if n = 1568 then (1 : ℤ) else 0) else (if n = 1600 then (-1 : ℤ) else if n = 1728 then (1 : ℤ) else 0))))) else (if n < 2115 then (if n < 2067 then (if n < 2052 then (if n = 2048 then (1 : ℤ) else if n = 2051 then (1 : ℤ) else 0) else (if n < 2055 then (if n = 2052 then (1 : ℤ) else 0) else (if n = 2055 then (1 : ℤ) else if n = 2064 then (1 : ℤ) else 0))) else (if n < 2100 then (if n = 2067 then (1 : ℤ) else if n = 2072 then (1 : ℤ) else 0) else (if n < 2104 then (if n = 2100 then (1 : ℤ) else 0) else (if n = 2104 then (-1 : ℤ) else if n = 2112 then (1 : ℤ) else 0)))) else (if n < 2256 then (if n < 2144 then (if n = 2115 then (1 : ℤ) else if n = 2120 then (1 : ℤ) else 0) else (if n < 2244 then (if n = 2144 then (1 : ℤ) else 0) else (if n = 2244 then (1 : ℤ) else if n = 2248 then (-1 : ℤ) else 0))) else (if n < 2304 then (if n = 2256 then (1 : ℤ) else if n = 2272 then (-1 : ℤ) else 0) else (if n < 2307 then (if n = 2304 then (1 : ℤ) else 0) else (if n = 2307 then (1 : ℤ) else if n = 2308 then (1 : ℤ) else 0))))))) else (if n < 8388 then (if n < 4289 then (if n < 4097 then (if n < 3520 then (if n < 3344 then (if n = 2320 then (1 : ℤ) else if n = 2368 then (1 : ℤ) else 0) else (if n < 3360 then (if n = 3344 then (-1 : ℤ) else 0) else (if n = 3360 then (1 : ℤ) else if n = 3392 then (-1 : ℤ) else 0))) else (if n < 3616 then (if n = 3520 then (1 : ℤ) else if n = 3600 then (1 : ℤ) else 0) else (if n < 3648 then (if n = 3616 then (-1 : ℤ) else 0) else (if n = 3648 then (1 : ℤ) else if n = 3776 then (-1 : ℤ) else 0)))) else (if n < 4110 then (if n < 4102 then (if n = 4097 then (-1 : ℤ) else if n = 4099 then (1 : ℤ) else 0) else (if n < 4103 then (if n = 4102 then (-1 : ℤ) else 0) else (if n = 4103 then (1 : ℤ) else if n = 4109 then (-1 : ℤ) else 0))) else (if n < 4131 then (if n = 4110 then (1 : ℤ) else if n = 4129 then (-1 : ℤ) else 0) else (if n < 4226 then (if n = 4131 then (1 : ℤ) else 0) else (if n = 4226 then (-1 : ℤ) else if n = 4227 then (1 : ℤ) else 0))))) else (if n < 8205 then (if n < 6147 then (if n < 4609 then (if n = 4289 then (-1 : ℤ) else if n = 4290 then (1 : ℤ) else 0) else (if n < 4611 then (if n = 4609 then (-1 : ℤ) else 0) else (if n = 4611 then (1 : ℤ) else if n = 6145 then (-1 : ℤ) else 0))) else (if n < 8198 then (if n = 6147 then (1 : ℤ) else if n = 8196 then (1 : ℤ) else 0) else (if n < 8200 then (if n = 8198 then (1 : ℤ) else 0) else (if n = 8200 then (-1 : ℤ) else if n = 8201 then (-1 : ℤ) else 0)))) else (if n < 8257 then (if n < 8244 then (if n = 8205 then (1 : ℤ) else if n = 8206 then (-1 : ℤ) else 0) else (if n < 8248 then (if n = 8244 then (1 : ℤ) else 0) else (if n = 8248 then (-1 : ℤ) else if n = 8256 then (-1 : ℤ) else 0))) else (if n < 8288 then (if n = 8257 then (-1 : ℤ) else if n = 8264 then (-1 : ℤ) else 0) else (if n < 8384 then (if n = 8288 then (-1 : ℤ) else 0) else (if n = 8384 then (1 : ℤ) else if n = 8385 then (1 : ℤ) else 0)))))) else (if n < 12353 then (if n < 12288 then (if n < 8640 then (if n < 8452 then (if n = 8388 then (1 : ℤ) else if n = 8416 then (1 : ℤ) else 0) else (if n < 8456 then (if n = 8452 then (1 : ℤ) else 0) else (if n = 8456 then (-1 : ℤ) else if n = 8512 then (-1 : ℤ) else 0))) else (if n < 9224 then (if n = 8640 then (1 : ℤ) else if n = 9220 then (1 : ℤ) else 0) else (if n < 9280 then (if n = 9224 then (-1 : ℤ) else 0) else (if n = 9280 then (-1 : ℤ) else if n = 9408 then (1 : ℤ) else 0)))) else (if n < 12321 then (if n < 12296 then (if n = 12288 then (1 : ℤ) else if n = 12289 then (1 : ℤ) else 0) else (if n < 12297 then (if n = 12296 then (1 : ℤ) else 0) else (if n = 12297 then (1 : ℤ) else if n = 12320 then (1 : ℤ) else 0))) else (if n < 12340 then (if n = 12321 then (1 : ℤ) else if n = 12324 then (1 : ℤ) else 0) else (if n < 12344 then (if n = 12340 then (-1 : ℤ) else 0) else (if n = 12344 then (1 : ℤ) else if n = 12352 then (1 : ℤ) else 0))))) else (if n < 13316 then (if n < 12552 then (if n < 12384 then (if n = 12353 then (1 : ℤ) else if n = 12360 then (1 : ℤ) else 0) else (if n < 12544 then (if n = 12384 then (1 : ℤ) else 0) else (if n = 12544 then (1 : ℤ) else if n = 12547 then (1 : ℤ) else 0))) else (if n < 12608 then (if n = 12552 then (1 : ℤ) else if n = 12576 then (1 : ℤ) else 0) else (if n < 12801 then (if n = 12608 then (1 : ℤ) else 0) else (if n = 12801 then (1 : ℤ) else if n = 12803 then (-1 : ℤ) else 0)))) else (if n < 14337 then (if n < 13328 then (if n = 13316 then (-1 : ℤ) else if n = 13320 then (1 : ℤ) else 0) else (if n < 13344 then (if n = 13328 then (-1 : ℤ) else 0) else (if n = 13344 then (1 : ℤ) else if n = 14336 then (1 : ℤ) else 0))) else (if n < 14352 then (if n = 14337 then (1 : ℤ) else if n = 14340 then (1 : ℤ) else 0) else (if n < 14400 then (if n = 14352 then (1 : ℤ) else 0) else (if n = 14400 then (1 : ℤ) else if n = 14592 then (1 : ℤ) else 0))))))))

theorem sol_table : table.all (fun p => sol p.1 == p.2) = true := by decide +kernel

def eqv (x : ℕ → ℤ) (n v : ℕ) : Bool :=
  decide (((List.range 3).map fun c =>
      if proper (n + (c + 1) * 4 ^ v) = true then x (n + (c + 1) * 4 ^ v) else 0).sum = x n)

/-- the check at one code `n`: if `n` is a proper partial map on at most 2 vertices, every
equation at an uncoloured vertex holds for `sol` -/
def okAt (n : ℕ) : Bool :=
  decide (2 < ncol n) || !proper n || (List.range 7).all fun v => dig n v != 0 || eqv sol n v

/-- the codes `1024 k` to `1024 k + 1023` -/
def chunkOK (k : ℕ) : Bool := (List.range 1024).all fun i => okAt (k * 1024 + i)

theorem chunk0 : chunkOK 0 = true := by decide +kernel
theorem chunk1 : chunkOK 1 = true := by decide +kernel
theorem chunk2 : chunkOK 2 = true := by decide +kernel
theorem chunk3 : chunkOK 3 = true := by decide +kernel
theorem chunk4 : chunkOK 4 = true := by decide +kernel
theorem chunk5 : chunkOK 5 = true := by decide +kernel
theorem chunk6 : chunkOK 6 = true := by decide +kernel
theorem chunk7 : chunkOK 7 = true := by decide +kernel
theorem chunk8 : chunkOK 8 = true := by decide +kernel
theorem chunk9 : chunkOK 9 = true := by decide +kernel
theorem chunk10 : chunkOK 10 = true := by decide +kernel
theorem chunk11 : chunkOK 11 = true := by decide +kernel
theorem chunk12 : chunkOK 12 = true := by decide +kernel
theorem chunk13 : chunkOK 13 = true := by decide +kernel
theorem chunk14 : chunkOK 14 = true := by decide +kernel
theorem chunk15 : chunkOK 15 = true := by decide +kernel

theorem okAt_all (n : ℕ) (hn : n < 4 ^ 7) : okAt n = true := by
  have hn' : n < 16384 := by simpa using hn
  have hc : ∀ k, k < 16 → chunkOK k = true := by
    intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13, chunk14, chunk15]
  have h := hc (n / 1024) (by omega)
  simp only [chunkOK, List.all_eq_true, List.mem_range] at h
  have h1 := h (n % 1024) (Nat.mod_lt _ (by norm_num))
  rwa [Nat.div_add_mod'] at h1

theorem sol_solves : Solves sol := by
  refine ⟨by decide +kernel, ?_⟩
  intro n hn hc hp v hv hd
  have h1 := okAt_all n hn
  have h2 : decide (2 < ncol n) = false := by simp; omega
  simp only [okAt] at h1
  rw [h2, hp] at h1
  simp only [Bool.false_or, Bool.not_true, List.all_eq_true, List.mem_range] at h1
  have h3 := h1 v hv
  rw [hd] at h3
  simpa [eqv] using h3

theorem moser_has_integer_solution : ∃ x : ℕ → ℤ, Solves x := ⟨sol, sol_solves⟩

end EngAIP3Moser
