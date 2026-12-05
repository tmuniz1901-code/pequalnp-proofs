import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25324 :
  ∀ (n m r : ℕ) (adj : Fin n → Fin n → Bool) (g : Fin n → Fin m) (h : Fin m → Fin r),
    let T : Fin m → Fin m → Prop := fun s t => ∃ u v : Fin n, g u = s ∧ g v = t ∧ adj u v = true
    ∀ x y : Fin r, (∃ s t : Fin m, h s = x ∧ h t = y ∧ T s t) ↔
      (∃ u v : Fin n, h (g u) = x ∧ h (g v) = y ∧ adj u v = true) := by
  intro n m r adj g h
  dsimp only
  intro x y
  constructor
  · rintro ⟨s, t, hs, ht, u, v, hu, hv, huv⟩
    exact ⟨u, v, by rw [hu, hs], by rw [hv, ht], huv⟩
  · rintro ⟨u, v, hu, hv, huv⟩
    exact ⟨g u, g v, hu, hv, u, v, rfl, rfl, huv⟩
