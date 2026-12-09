import Mathlib
import PEqualNP.Defs.TensorRank

open PEqualNP.TensorRank

/-- Blaser 1999, Lemma 3, on matMulTensor over Q (S = the products whose first form kills 1, a, b). -/
def BlaserLemma3 : Prop :=
  ∀ (n r : ℕ) (u v w : Fin r → Fin (n * n) → ℚ) (S : Finset (Fin r)) (a b : Matrix (Fin n) (Fin n) ℚ),
    rankOneSum u v w = matMulTensor ℚ n → IsUnit (a * b - b * a) →
    (∀ t ∈ S, ∀ M ∈ ({1, a, b} : Set (Matrix (Fin n) (Fin n) ℚ)),
      Finset.univ.sum (fun x : Fin (n * n) =>
        u t x * M (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2) = 0) →
    2 * S.card + 3 * (n * n) ≤ 2 * r

/-- Blaser 1999, proof of Theorem 2 steps (b)-(e): dual basis, Lemma 5, sandwiching, Lemma 6. -/
def BlaserNormalize : Prop :=
  ∀ (n r : ℕ) (u v w : Fin r → Fin (n * n) → ℚ), 2 ≤ n →
    rankOneSum u v w = matMulTensor ℚ n →
    ∃ (u' v' w' : Fin r → Fin (n * n) → ℚ) (S : Finset (Fin r)) (a b : Matrix (Fin n) (Fin n) ℚ),
      rankOneSum u' v' w' = matMulTensor ℚ n ∧ n * n ≤ S.card + 3 * n ∧ IsUnit (a * b - b * a) ∧
      ∀ t ∈ S, ∀ M ∈ ({1, a, b} : Set (Matrix (Fin n) (Fin n) ℚ)),
        Finset.univ.sum (fun x : Fin (n * n) =>
          u' t x * M (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2) = 0

/-- Lemma 5 over Q. -/
def BlaserLemma5 : Prop :=
  ∀ (n q : ℕ) (x : Fin q → Matrix (Fin n) (Fin n) ℚ) (c : Fin q → ℚ),
    IsUnit (Finset.univ.sum (fun i => c i • x i)) →
    ∃ (I : Finset (Fin q)) (d : Fin q → ℚ), I.card ≤ n ∧ (∀ i ∉ I, d i = 0) ∧
      IsUnit (Finset.univ.sum (fun i => d i • x i))

/-- Lemma 6 over Q. -/
def BlaserLemma6 : Prop :=
  ∀ (n : ℕ) (x : Fin (n * n) → Matrix (Fin n) (Fin n) ℚ), 2 ≤ n → LinearIndependent ℚ x →
    ∃ (J : Finset (Fin (n * n))) (α β : Fin (n * n) → ℚ), J.card ≤ 2 * n ∧
      (∀ j ∉ J, α j = 0 ∧ β j = 0) ∧
      IsUnit ((Finset.univ.sum fun j => α j • x j) * (Finset.univ.sum fun j => β j • x j) -
        (Finset.univ.sum fun j => β j • x j) * (Finset.univ.sum fun j => α j • x j))

/-- The cut: Lemma 3 and the normalization give MATMUL-BLASER. -/
theorem blaser_cut (h3 : BlaserLemma3) (hN : BlaserNormalize) :
    ∀ (n r : ℕ), HasRankLE (matMulTensor ℚ n) r → 5 * n * n ≤ 2 * r + 6 * n := by
  intro n r ⟨u, v, w, huvw⟩
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> omega
  · obtain ⟨u', v', w', S, a, b, h', hS, hab, hk⟩ := hN n r u v w hn huvw
    have h := h3 n r u' v' w' S a b h' hab hk
    have e : 5 * n * n = 5 * (n * n) := by ring
    rw [e]
    linarith
