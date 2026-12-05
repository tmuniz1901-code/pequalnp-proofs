import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25057 :
  ∀ n m : ℕ, 1 ≤ n →
    (∃ k : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → u ≠ v →
      (k u = true → k v = true → PEqualNP.UniformTemplate.adj m u v = true) ∧
      (k u = false → k v = false → PEqualNP.UniformTemplate.adj m u v = false)) →
    let big : ℕ → Prop := fun x => ∃ a b c : ℕ, c < b ∧ b < a ∧ a < n ∧
      PEqualNP.UniformTemplate.adj m x a = true ∧ PEqualNP.UniformTemplate.adj m x b = true ∧ PEqualNP.UniformTemplate.adj m x c = true
    (∃ a b c d : ℕ, d < c ∧ c < b ∧ b < a ∧ a < n ∧ big a ∧ big b ∧ big c ∧ big d) →
    ∃ a b c d : ℕ, d < c ∧ c < b ∧ b < a ∧ a < n ∧ PEqualNP.UniformTemplate.adj m a b = true ∧ PEqualNP.UniformTemplate.adj m a c = true ∧ PEqualNP.UniformTemplate.adj m a d = true ∧ PEqualNP.UniformTemplate.adj m b c = true ∧ PEqualNP.UniformTemplate.adj m b d = true ∧ PEqualNP.UniformTemplate.adj m c d = true := by
  intro n m _hn hsplit
  obtain ⟨k, hk⟩ := hsplit
  have hsym : ∀ u v, PEqualNP.UniformTemplate.adj m u v = PEqualNP.UniformTemplate.adj m v u := by
    intro u v
    simp only [PEqualNP.UniformTemplate.adj, PEqualNP.UniformTemplate.pairIdx]
    rw [min_comm, max_comm, bne_comm]
  have hirr : ∀ u, PEqualNP.UniformTemplate.adj m u u = false := by
    intro u
    simp [PEqualNP.UniformTemplate.adj]
  have hA : ∀ u v, PEqualNP.UniformTemplate.adj m u v = true → PEqualNP.UniformTemplate.adj m v u = true := by
    intro u v h
    rw [hsym]
    exact h
  have hKK : ∀ u v, u < n → v < n → u ≠ v → k u = true → k v = true →
      PEqualNP.UniformTemplate.adj m u v = true := by
    intro u v hu hv huv hku hkv
    exact (hk u v hu hv huv).1 hku hkv
  have hsort : ∀ x a' b' c', c' < b' → b' < a' → a' < n → x < n → x ≠ a' → x ≠ b' → x ≠ c' →
      PEqualNP.UniformTemplate.adj m a' b' = true → PEqualNP.UniformTemplate.adj m a' c' = true →
      PEqualNP.UniformTemplate.adj m b' c' = true → PEqualNP.UniformTemplate.adj m x a' = true →
      PEqualNP.UniformTemplate.adj m x b' = true → PEqualNP.UniformTemplate.adj m x c' = true →
      ∃ a b c d : ℕ, d < c ∧ c < b ∧ b < a ∧ a < n ∧ PEqualNP.UniformTemplate.adj m a b = true ∧
        PEqualNP.UniformTemplate.adj m a c = true ∧ PEqualNP.UniformTemplate.adj m a d = true ∧
        PEqualNP.UniformTemplate.adj m b c = true ∧ PEqualNP.UniformTemplate.adj m b d = true ∧
        PEqualNP.UniformTemplate.adj m c d = true := by
    intro x a' b' c' hcb hba han hxn hxa hxb hxc hab hac hbc hxa' hxb' hxc'
    by_cases h1 : a' < x
    · exact ⟨x, a', b', c', hcb, hba, h1, hxn, hxa', hxb', hxc', hab, hac, hbc⟩
    by_cases h2 : b' < x
    · exact ⟨a', x, b', c', hcb, h2, by omega, han, hA _ _ hxa', hab, hac, hxb', hxc', hbc⟩
    by_cases h3 : c' < x
    · exact ⟨a', b', x, c', h3, by omega, hba, han, hab, hA _ _ hxa', hac, hA _ _ hxb', hbc, hxc'⟩
    · exact ⟨a', b', c', x, by omega, hcb, hba, han, hab, hac, hA _ _ hxa', hbc, hA _ _ hxb', hA _ _ hxc'⟩
  have hI : ∀ x y, x < n → y < n → k x = false → PEqualNP.UniformTemplate.adj m x y = true →
      x ≠ y ∧ k y = true := by
    intro x y hx hy hkx hxy
    have hne : x ≠ y := by
      rintro rfl
      rw [hirr] at hxy
      exact Bool.false_ne_true hxy
    refine ⟨hne, ?_⟩
    by_contra h
    have h' : k y = false := by simpa using h
    have := (hk x y hx hy hne).2 hkx h'
    rw [this] at hxy
    exact Bool.false_ne_true hxy
  dsimp only
  rintro ⟨a, b, c, d, hdc, hcb, hba, han, ha, hb, hc, hd⟩
  have Hx : ∀ x, x < n → k x = false →
      (∃ a b c : ℕ, c < b ∧ b < a ∧ a < n ∧ PEqualNP.UniformTemplate.adj m x a = true ∧
        PEqualNP.UniformTemplate.adj m x b = true ∧ PEqualNP.UniformTemplate.adj m x c = true) →
      ∃ a b c d : ℕ, d < c ∧ c < b ∧ b < a ∧ a < n ∧ PEqualNP.UniformTemplate.adj m a b = true ∧
        PEqualNP.UniformTemplate.adj m a c = true ∧ PEqualNP.UniformTemplate.adj m a d = true ∧
        PEqualNP.UniformTemplate.adj m b c = true ∧ PEqualNP.UniformTemplate.adj m b d = true ∧
        PEqualNP.UniformTemplate.adj m c d = true := by
    rintro x hx hkx ⟨a', b', c', hcb', hba', han', hxa, hxb, hxc⟩
    obtain ⟨hna, hka⟩ := hI x a' hx han' hkx hxa
    obtain ⟨hnb, hkb⟩ := hI x b' hx (by omega) hkx hxb
    obtain ⟨hnc, hkc⟩ := hI x c' hx (by omega) hkx hxc
    exact hsort x a' b' c' hcb' hba' han' hx hna hnb hnc
      (hKK a' b' han' (by omega) (by omega) hka hkb)
      (hKK a' c' han' (by omega) (by omega) hka hkc)
      (hKK b' c' (by omega) (by omega) (by omega) hkb hkc) hxa hxb hxc
  by_cases hka : k a = true
  · by_cases hkb : k b = true
    · by_cases hkc : k c = true
      · by_cases hkd : k d = true
        · exact ⟨a, b, c, d, hdc, hcb, hba, han,
            hKK a b han (by omega) (by omega) hka hkb,
            hKK a c han (by omega) (by omega) hka hkc,
            hKK a d han (by omega) (by omega) hka hkd,
            hKK b c (by omega) (by omega) (by omega) hkb hkc,
            hKK b d (by omega) (by omega) (by omega) hkb hkd,
            hKK c d (by omega) (by omega) (by omega) hkc hkd⟩
        · exact Hx d (by omega) (by simpa using hkd) hd
      · exact Hx c (by omega) (by simpa using hkc) hc
    · exact Hx b (by omega) (by simpa using hkb) hb
  · exact Hx a han (by simpa using hka) ha
