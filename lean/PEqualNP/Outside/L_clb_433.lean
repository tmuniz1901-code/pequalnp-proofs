import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_433 :
  ∀ d c q : ℕ, 3 ≤ d → max 16 ((2 * d * c + 2) ^ 2) ≤ Nat.log 2 q →
    let m := q
    let T := (2 * d - 3) * Nat.log 2 q - 1
    let L := 2 ^ T
    let r := 3 * d * (Nat.log 2 q + 1)
    let t := 4 * d - 1
    let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
    let M := d * s + 2 * d + 1
    let l := Nat.sqrt (Nat.log 2 q)
    let k := s + l * (l - 1)
    2 ≤ d ∧
    2 ≤ m ∧
    2 ≤ r ∧
    3 ≤ t ∧
    2 ≤ s ∧
    1 ≤ M ∧
    2 ^ T ≤ L ∧
    s < k ∧
    2 ≤ l ∧
    l * (l - 1) ≤ k - s ∧
    (2 * d - 3) * Nat.log 2 q ≤ T + 1 ∧
    2 * d * c + 2 ≤ l := by
  intro d c q hd hq
  dsimp only
  have h16 : 16 ≤ Nat.log 2 q := le_trans (le_max_left _ _) hq
  have hsq : (2 * d * c + 2) ^ 2 ≤ Nat.log 2 q := le_trans (le_max_right _ _) hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at h16
  have hqpow : 2 ^ Nat.log 2 q ≤ q := Nat.pow_log_le_self 2 hq0
  have h2 : 2 ≤ 2 ^ Nat.log 2 q := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 1 ≤ Nat.log 2 q by omega)
    simpa using this
  have hl4 : 4 ≤ Nat.sqrt (Nat.log 2 q) := Nat.le_sqrt.mpr (by omega)
  have hlc : 2 * d * c + 2 ≤ Nat.sqrt (Nat.log 2 q) := Nat.le_sqrt.mpr (by rw [← pow_two]; exact hsq)
  have hr : 3 * 3 * 1 ≤ 3 * d * (Nat.log 2 q + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 3 hd) (by omega)
  have hde : 0 < (2 * d - 3) * Nat.log 2 q := Nat.mul_pos (by omega) (by omega)
  have hll : 2 * 1 ≤ Nat.sqrt (Nat.log 2 q) * (Nat.sqrt (Nat.log 2 q) - 1) := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by simp, by omega, by omega, by omega, by omega, hlc⟩
