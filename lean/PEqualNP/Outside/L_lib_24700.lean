import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24700 :
  ∀ (n r m j k : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (s : List ℕ),
    PEqualNP.UniformTemplate.iter n r m rules (k + 1) s = PEqualNP.UniformTemplate.round n r m rules (PEqualNP.UniformTemplate.iter n r m rules k s) ∧
    PEqualNP.UniformTemplate.iter n r m rules (j + k) s = PEqualNP.UniformTemplate.iter n r m rules k (PEqualNP.UniformTemplate.iter n r m rules j s) := by
  intro n r m j k rules s
  have hadd : ∀ a b s, PEqualNP.UniformTemplate.iter n r m rules (a + b) s =
      PEqualNP.UniformTemplate.iter n r m rules a (PEqualNP.UniformTemplate.iter n r m rules b s) := by
    intro a b
    induction b with
    | zero => intro s; rfl
    | succ b ih =>
      intro s
      rw [← Nat.add_assoc]
      exact ih (PEqualNP.UniformTemplate.round n r m rules s)
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm k 1, hadd 1 k s]
    rfl
  · rw [Nat.add_comm j k, hadd k j s]
