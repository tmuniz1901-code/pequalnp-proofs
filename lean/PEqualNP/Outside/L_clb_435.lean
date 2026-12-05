import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_435 :
  (
    (∀ d q : ℕ, 3 ≤ d → 3 ≤ q →
       let m := q
       let T := (2 * d - 3) * Nat.log 2 q - 1
       let L := 2 ^ T
       let r := 3 * d * (Nat.log 2 q + 1)
       let t := 4 * d - 1
       let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
       let M := d * s + 2 * d + 1
       let l := Nat.sqrt (Nat.log 2 q)
       let k := s + l * (l - 1)
       2 * m * L ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
       16 * m < q ^ d * (q ^ d - 1) / (q * (q - 1))) ∧
    (∀ d q : ℕ, 3 ≤ d → 2 ≤ Nat.log 2 q →
       let m := q
       let T := (2 * d - 3) * Nat.log 2 q - 1
       let L := 2 ^ T
       let r := 3 * d * (Nat.log 2 q + 1)
       let t := 4 * d - 1
       let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
       let M := d * s + 2 * d + 1
       let l := Nat.sqrt (Nat.log 2 q)
       let k := s + l * (l - 1)
       4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose r < m ^ r) ∧
    (∀ d q : ℕ, 3 ≤ d → 8 < q →
       let m := q
       let T := (2 * d - 3) * Nat.log 2 q - 1
       let L := 2 ^ T
       let r := 3 * d * (Nat.log 2 q + 1)
       let t := 4 * d - 1
       let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
       let M := d * s + 2 * d + 1
       let l := Nat.sqrt (Nat.log 2 q)
       let k := s + l * (l - 1)
       4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) * q.choose t < m ^ (2 * t)) ∧
    (∀ d q : ℕ, 3 ≤ d → 2 ≤ q →
       let m := q
       let T := (2 * d - 3) * Nat.log 2 q - 1
       let L := 2 ^ T
       let r := 3 * d * (Nat.log 2 q + 1)
       let t := 4 * d - 1
       let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
       let M := d * s + 2 * d + 1
       let l := Nat.sqrt (Nat.log 2 q)
       let k := s + l * (l - 1)
       M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1)) ∧
    (∀ d q : ℕ, 3 ≤ d → 4 < q →
       let m := q
       let T := (2 * d - 3) * Nat.log 2 q - 1
       let L := 2 ^ T
       let r := 3 * d * (Nat.log 2 q + 1)
       let t := 4 * d - 1
       let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
       let M := d * s + 2 * d + 1
       let l := Nat.sqrt (Nat.log 2 q)
       let k := s + l * (l - 1)
       4 * (q ^ d) ^ 2 * (q ^ d).choose s < m ^ M) ∧
    (∀ d c q : ℕ, 3 ≤ d → max 16 ((2 * d * c + 2) ^ 2) ≤ Nat.log 2 q →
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
       2 * d * c + 2 ≤ l) ∧
    (∀ d c : ℕ, 3 ≤ d → ∃ q0 : ℕ, ∀ q : ℕ, q0 ≤ q →
       let m := q
       let T := (2 * d - 3) * Nat.log 2 q - 1
       let L := 2 ^ T
       let r := 3 * d * (Nat.log 2 q + 1)
       let t := 4 * d - 1
       let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
       let M := d * s + 2 * d + 1
       let l := Nat.sqrt (Nat.log 2 q)
       let k := s + l * (l - 1)
       (q ^ d) ^ c + T + 3 < (q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l)) →
  ∀ d c : ℕ, 3 ≤ d → ∃ q0 : ℕ, ∀ q : ℕ, q0 ≤ q →
    let m := q
    let T := (2 * d - 3) * Nat.log 2 q - 1
    let L := 2 ^ T
    let r := 3 * d * (Nat.log 2 q + 1)
    let t := 4 * d - 1
    let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
    let M := d * s + 2 * d + 1
    let l := Nat.sqrt (Nat.log 2 q)
    let k := s + l * (l - 1)
    2 ≤ d ∧ 2 ≤ m ∧ 2 ≤ r ∧ 3 ≤ t ∧ 2 ≤ s ∧ 1 ≤ M ∧
    2 * m * L ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
    16 * m < q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
    4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose r < m ^ r ∧
    4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) * q.choose t < m ^ (2 * t) ∧
    M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1) ∧
    4 * (q ^ d) ^ 2 * (q ^ d).choose s < m ^ M ∧
    2 ^ T ≤ L ∧ s < k ∧ 2 ≤ l ∧ l * (l - 1) ≤ k - s ∧
    (2 * d - 3) * Nat.log 2 q ≤ T + 1 ∧ 2 * d * c + 2 ≤ l ∧
    (q ^ d) ^ c + T + 3 < (q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l := by
  rintro ⟨a1, a2, a3, a4, a5, a6, a7⟩ d c hd
  obtain ⟨q0, hq0⟩ := a7 d c hd
  refine ⟨max q0 (2 ^ (max 16 ((2 * d * c + 2) ^ 2))), ?_⟩
  intro q hq
  have hq1 : q0 ≤ q := le_trans (le_max_left _ _) hq
  have hq2 : 2 ^ (max 16 ((2 * d * c + 2) ^ 2)) ≤ q := le_trans (le_max_right _ _) hq
  have hlog : max 16 ((2 * d * c + 2) ^ 2) ≤ Nat.log 2 q := Nat.le_log_of_pow_le (by norm_num) hq2
  have h16 : 16 ≤ Nat.log 2 q := le_trans (le_max_left _ _) hlog
  have hq8 : 8 < q := by
    have h65 : 2 ^ 16 ≤ q := le_trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)) hq2
    norm_num at h65
    omega
  have b1 := a1 d q hd (by omega)
  have b2 := a2 d q hd (by omega)
  have b3 := a3 d q hd hq8
  have b4 := a4 d q hd (by omega)
  have b5 := a5 d q hd (by omega)
  have b6 := a6 d c q hd hlog
  have b7 := hq0 q hq1
  dsimp only at b1 b2 b3 b4 b5 b6 b7 ⊢
  obtain ⟨c1, c2⟩ := b1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := b6
  exact ⟨e1, e2, e3, e4, e5, e6, c1, c2, b2, b3, b4, b5, e7, e8, e9, e10, e11, e12, b7⟩
