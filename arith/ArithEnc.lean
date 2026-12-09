import Mathlib

namespace ArithCirc

/-- Gates of an arithmetic circuit; `add a b` and `mul a b` refer to earlier gates by index. -/
inductive Gate (F : Type) where
  | input (i : ℕ) : Gate F
  | const (c : F) : Gate F
  | add (a b : ℕ) : Gate F
  | mul (a b : ℕ) : Gate F

variable {F : Type} [Field F]

/-- Polynomial of one gate, given the values of all earlier gates; out-of-range indices give 0. -/
noncomputable def Gate.eval (vals : List (MvPolynomial ℕ F)) : Gate F → MvPolynomial ℕ F
  | .input i => MvPolynomial.X i
  | .const c => MvPolynomial.C c
  | .add a b => vals.getD a 0 + vals.getD b 0
  | .mul a b => vals.getD a 0 * vals.getD b 0

/-- The polynomial computed at every gate, by a fold that appends each gate's value. -/
noncomputable def eval (C : List (Gate F)) : List (MvPolynomial ℕ F) :=
  C.foldl (fun vals g => vals ++ [g.eval vals]) []

/-- Size: the number of gates. -/
def size (C : List (Gate F)) : ℕ := C.length

/-- Output: the value of the last gate (0 for the empty circuit). -/
noncomputable def output (C : List (Gate F)) : MvPolynomial ℕ F := (eval C).getLastD 0

/-- `C` computes `p` when its output is `p`. -/
def Computes (C : List (Gate F)) (p : MvPolynomial ℕ F) : Prop := output C = p

/-- Each gate refers only to strictly earlier gates. -/
def WellFormed (C : List (Gate F)) : Prop :=
  ∀ (k : ℕ) (h : k < C.length), match C[k] with
    | .input _ => True
    | .const _ => True
    | .add a b => a < k ∧ b < k
    | .mul a b => a < k ∧ b < k

theorem eval_append_single (C : List (Gate F)) (g : Gate F) :
    eval (C ++ [g]) = eval C ++ [g.eval (eval C)] := by
  simp [eval, List.foldl_append]

theorem eval_length (C : List (Gate F)) : (eval C).length = C.length := by
  induction C using List.reverseRecOn with
  | nil => simp [eval]
  | append_singleton C g ih => simp [eval_append_single, ih]

/-- Statement 1: `[input 0, input 1, mul 0 1]` has size 3 and computes `X 0 * X 1`. -/
theorem sanity_mul :
    size ([Gate.input 0, Gate.input 1, Gate.mul 0 1] : List (Gate F)) = 3 ∧
    Computes ([Gate.input 0, Gate.input 1, Gate.mul 0 1] : List (Gate F))
      (MvPolynomial.X 0 * MvPolynomial.X 1) := by
  refine ⟨rfl, ?_⟩
  simp [Computes, output, eval, Gate.eval]

theorem degree_invariant (C : List (Gate F)) :
    (∀ k, ((eval C).getD k 0).totalDegree ≤ 2 ^ k) ∧
    (∀ k, 2 * ((eval C).getD k 0).totalDegree ≤ 2 ^ C.length) := by
  induction C using List.reverseRecOn with
  | nil => simp [eval]
  | append_singleton C g ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hlen := eval_length C
    have hnew : (g.eval (eval C)).totalDegree ≤ 2 ^ C.length := by
      cases g with
      | input i =>
        simp only [Gate.eval]
        rw [MvPolynomial.totalDegree_X]
        exact Nat.one_le_two_pow
      | const c =>
        simp [Gate.eval]
      | add a b =>
        simp only [Gate.eval]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · have := ih2 a; omega
        · have := ih2 b; omega
      | mul a b =>
        simp only [Gate.eval]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := ih2 a
        have h2 := ih2 b
        omega
    have hs : ∀ (v : MvPolynomial ℕ F) (j : ℕ),
        ([v] : List (MvPolynomial ℕ F)).getD j 0 = if j = 0 then v else 0 := by
      intro v j; cases j <;> simp
    constructor
    · intro k
      rw [eval_append_single]
      by_cases hk : k < (eval C).length
      · rw [List.getD_append _ _ _ _ hk]; exact ih1 k
      · rw [List.getD_append_right _ _ _ _ (by omega), hs]
        by_cases hk2 : k - (eval C).length = 0
        · rw [if_pos hk2]
          have : k = C.length := by omega
          rw [this]; exact hnew
        · rw [if_neg hk2]; simp
    · intro k
      rw [eval_append_single]
      simp only [List.length_append, List.length_singleton, pow_succ]
      by_cases hk : k < (eval C).length
      · rw [List.getD_append _ _ _ _ hk]; have := ih2 k; omega
      · rw [List.getD_append_right _ _ _ _ (by omega), hs]
        by_cases hk2 : k - (eval C).length = 0
        · rw [if_pos hk2]
          have : (eval C).length = C.length := hlen
          omega
        · rw [if_neg hk2]; simp

/-- Statement 2: every gate's polynomial has total degree at most `2 ^ index`. -/
theorem gate_degree_le (C : List (Gate F)) (k : ℕ) :
    ((eval C).getD k 0).totalDegree ≤ 2 ^ k := (degree_invariant C).1 k

/-- Statement 3: a well-formed circuit of size `s` computes a polynomial of total degree at most `2 ^ s`. -/
theorem output_degree_le (C : List (Gate F)) (_hC : WellFormed C) (p : MvPolynomial ℕ F)
    (hp : Computes C p) : p.totalDegree ≤ 2 ^ size C := by
  have h := (degree_invariant C).2 ((eval C).length - 1)
  rw [← hp]
  unfold output
  have hl : (eval C).getLastD 0 = (eval C).getD ((eval C).length - 1) 0 := by
    cases hE : eval C with
    | nil => simp
    | cons x xs =>
      simp [List.getLastD_eq_getLast?, List.getD_eq_getElem?_getD, List.getLast?_eq_getElem?]
  rw [hl]
  show _ ≤ 2 ^ C.length
  omega

end ArithCirc
