import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24686 :
  ∀ (N : ℕ) (p : ℕ → Bool),
    PEqualNP.UniformTemplate.maskOf N p < 2 ^ N ∧
    PEqualNP.UniformTemplate.maskOf N (fun _ => true) = 2 ^ N - 1 ∧
    PEqualNP.UniformTemplate.maskOf N (fun _ => false) = 0 := by
  have hbit : ∀ (N t : ℕ) (p : ℕ → Bool), Nat.testBit (PEqualNP.UniformTemplate.maskOf N p) t = (decide (t < N) && p t) := by
    intro N t p
    have hstep : ∀ N, PEqualNP.UniformTemplate.maskOf (N + 1) p =
        if p N then PEqualNP.UniformTemplate.maskOf N p ||| (1 <<< N) else PEqualNP.UniformTemplate.maskOf N p := by
      intro N
      simp only [PEqualNP.UniformTemplate.maskOf, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    induction N with
    | zero => simp [PEqualNP.UniformTemplate.maskOf]
    | succ N ih =>
      rw [hstep]
      split_ifs with h
      · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
        rcases Nat.lt_trichotomy t N with h1 | h1 | h1
        · have h2 : t < N + 1 := by omega
          have h3 : N ≠ t := by omega
          simp [h1, h2, h3]
        · subst h1
          simp [h]
        · have h2 : ¬ t < N + 1 := by omega
          have h3 : ¬ t < N := by omega
          have h4 : N ≠ t := by omega
          simp [h2, h3, h4]
      · rw [ih]
        rcases Nat.lt_trichotomy t N with h1 | h1 | h1
        · have h2 : t < N + 1 := by omega
          simp [h1, h2]
        · subst h1
          simp [h]
        · have h2 : ¬ t < N + 1 := by omega
          have h3 : ¬ t < N := by omega
          simp [h2, h3]
  intro N p
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [hbit]
    have : ¬ i < N := by omega
    simp [this]
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [hbit, Nat.testBit_two_pow_sub_one]
    simp
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [hbit]
    simp
