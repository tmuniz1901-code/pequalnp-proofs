import Mathlib

namespace GPWThickRel

def key {n m : ℕ} (i : Fin n) (x : Fin n → Fin m) : Fin n → ℕ :=
  fun j => if j = i then 0 else (x j : ℕ)

theorem key_eq_iff {n m : ℕ} (i : Fin n) (x y : Fin n → Fin m) :
    key i y = key i x ↔ ∀ j, j ≠ i → y j = x j := by
  constructor
  · intro h j hj
    have := congrFun h j
    simp only [key, hj, if_false] at this
    exact Fin.ext this
  · intro h
    funext j
    by_cases hj : j = i
    · simp [key, hj]
    · simp [key, hj, h j hj]

theorem main_aux {n m : ℕ} (d : ℕ) (A : Finset (Fin n → Fin m))
    (Φ : Finset (Fin n × (Fin n → ℕ))) (hΦ : ∀ x ∈ A, ∀ i, (i, key i x) ∈ Φ) :
    ∀ (N : ℕ) (C : Finset (Fin n → Fin m)) (D : Finset (Fin n × (Fin n → ℕ))),
      C.card ≤ N → C ⊆ A → D ⊆ Φ →
      (∀ y ∈ C, ∀ i, (i, key i y) ∉ D) →
      2 * n * A.card ≤ 2 * n * C.card + d * D.card →
      ∃ A' ⊆ C, 2 * n * A.card ≤ 2 * n * A'.card + d * Φ.card ∧
        ∀ x ∈ A', ∀ i : Fin n, d ≤ 2 * n * (A'.filter fun y => ∀ j, j ≠ i → y j = x j).card := by
  intro N
  induction N with
  | zero =>
    intro C D hN hCA hDΦ hinv h2
    have hC : C = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hC
    refine ⟨∅, subset_rfl, ?_, by simp⟩
    have := Finset.card_le_card hDΦ
    simp only [Finset.card_empty, mul_zero, zero_add] at h2 ⊢
    exact h2.trans (Nat.mul_le_mul_left _ this)
  | succ N ih =>
    intro C D hN hCA hDΦ hinv h2
    by_cases hth : ∀ x ∈ C, ∀ i : Fin n, d ≤ 2 * n * (C.filter fun y => ∀ j, j ≠ i → y j = x j).card
    · refine ⟨C, subset_rfl, ?_, hth⟩
      have := Finset.card_le_card hDΦ
      exact h2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _)
    · push_neg at hth
      obtain ⟨x, hx, i, hlt⟩ := hth
      set T := C.filter fun y => ∀ j, j ≠ i → y j = x j with hT
      have hxT : x ∈ T := by simp [hT, hx]
      have hTC : T ⊆ C := Finset.filter_subset _ _
      have hnot : (i, key i x) ∉ D := hinv x hx i
      have hcard : (C \ T).card + T.card = C.card := Finset.card_sdiff_add_card_eq_card hTC
      have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨x, hxT⟩
      have hDc : (insert (i, key i x) D).card = D.card + 1 := Finset.card_insert_of_notMem hnot
      obtain ⟨A', hA'C, hA'b, hA'th⟩ := ih (C \ T) (insert (i, key i x) D) (by omega)
        (Finset.sdiff_subset.trans hCA)
        (Finset.insert_subset (hΦ x (hCA hx) i) hDΦ)
        (by
          intro y hy i'
          have hyC : y ∈ C := (Finset.mem_sdiff.mp hy).1
          have hyT : y ∉ T := (Finset.mem_sdiff.mp hy).2
          intro hmem
          rcases Finset.mem_insert.mp hmem with he | he
          · have hi : i' = i := (Prod.mk.inj he).1
            subst hi
            have hk := (key_eq_iff i' x y).mp (Prod.mk.inj he).2
            exact hyT (Finset.mem_filter.mpr ⟨hyC, hk⟩)
          · exact hinv y hyC i' he)
        (by
          rw [hDc]
          rw [← hcard] at h2
          nlinarith)
      exact ⟨A', hA'C.trans Finset.sdiff_subset, hA'b, hA'th⟩

theorem thick_rel : ∀ (n m d : ℕ) (A : Finset (Fin n → Fin m)), (∀ i : Fin n, d * (A.image fun x => fun j => if j = i then 0 else (x j : ℕ)).card ≤ A.card) → ∃ A' ⊆ A, A.card ≤ 2 * A'.card ∧ ∀ x ∈ A', ∀ i : Fin n, d ≤ 2 * n * (A'.filter fun y => ∀ j, j ≠ i → y j = x j).card := by
  intro n m d A h
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨A, subset_rfl, by omega, fun x _ i => i.elim0⟩
  · set Φ : Finset (Fin n × (Fin n → ℕ)) :=
      Finset.univ.biUnion (fun i => (A.image (key i)).image (fun k => (i, k))) with hΦdef
    have hΦ : ∀ x ∈ A, ∀ i, (i, key i x) ∈ Φ := by
      intro x hx i
      simp only [hΦdef, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨i, key i x, ⟨x, hx, rfl⟩, rfl⟩
    have hΦc : d * Φ.card ≤ n * A.card := by
      have h1 : Φ.card ≤ ∑ i : Fin n, (A.image (key i)).card := by
        refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun i _ => ?_)
        exact Finset.card_image_le
      calc d * Φ.card ≤ d * ∑ i : Fin n, (A.image (key i)).card := Nat.mul_le_mul_left _ h1
        _ = ∑ i : Fin n, d * (A.image (key i)).card := Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin n, A.card := Finset.sum_le_sum fun i _ => h i
        _ = n * A.card := by simp
    obtain ⟨A', hsub, hb, hth⟩ := main_aux d A Φ hΦ A.card A ∅ le_rfl subset_rfl
      (Finset.empty_subset _) (by simp) (by simp)
    refine ⟨A', hsub, ?_, hth⟩
    have h3 : n * A.card ≤ n * (2 * A'.card) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h3 hn

end GPWThickRel

theorem OG.PREP : ∀ (n m d : ℕ) (A : Finset (Fin n → Fin m)), (∀ i : Fin n, d * (A.image fun x => fun j => if j = i then 0 else (x j : ℕ)).card ≤ A.card) → ∃ A' ⊆ A, A.card ≤ 2 * A'.card ∧ ∀ x ∈ A', ∀ i : Fin n, d ≤ 2 * n * (A'.filter fun y => ∀ j, j ≠ i → y j = x j).card := GPWThickRel.thick_rel
