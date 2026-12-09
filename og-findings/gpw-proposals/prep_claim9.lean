import Mathlib

namespace GPWCore
open Finset

/-! Shared definitions for the index-gadget lifting theorem (Goos-Pitassi-Watson). -/

section defs
variable {n m : ℕ}

/-- the fibre of `x` at coordinate `i` in `A`: points of `A` agreeing with `x` off `i` -/
def fibre (A : Finset (Fin n → Fin m)) (x : Fin n → Fin m) (i : Fin n) : Finset (Fin n → Fin m) :=
  A.filter fun y => ∀ j, j ≠ i → y j = x j

/-- the degree of `x` at coordinate `i` -/
def deg (A : Finset (Fin n → Fin m)) (x : Fin n → Fin m) (i : Fin n) : ℕ := (fibre A x i).card

/-- `MinDeg_i(A) ≥ d` -/
def MinDegGE (A : Finset (Fin n → Fin m)) (i : Fin n) (d : ℕ) : Prop := ∀ x ∈ A, d ≤ deg A x i

/-- thick: `MinDeg_i(A) ≥ d` for every coordinate -/
def Thick (A : Finset (Fin n → Fin m)) (d : ℕ) : Prop := ∀ i, MinDegGE A i d

/-- projection off the last coordinate (`A_[n-1]` of the paper) -/
def proj (A : Finset (Fin (n + 1) → Fin m)) : Finset (Fin n → Fin m) := A.image Fin.init

/-- degree of the right node `y` of `Graph_n(A)` -/
def lastDeg (A : Finset (Fin (n + 1) → Fin m)) (y : Fin n → Fin m) : ℕ :=
  (A.filter fun x => Fin.init x = y).card

/-- `AvgDeg_n(A)`: average degree of a nonzero-degree right node -/
noncomputable def avgDegLast (A : Finset (Fin (n + 1) → Fin m)) : ℚ :=
  (∑ y ∈ proj A, (lastDeg A y : ℚ)) / (proj A).card

/-- `δ(W) ≤ d` in multiplicative form: `|W| * 2^d ≥ 2^m` -/
def DeltaLe (m : ℕ) (W : Finset (Fin m → Bool)) (d : ℕ) : Prop := 2 ^ m ≤ W.card * 2 ^ d

/-- coordinates where fewer than a quarter of `W` have value `b` -/
def Bad (W : Finset (Fin m → Bool)) (b : Bool) : Finset (Fin m) :=
  univ.filter fun j => 4 * (W.filter fun w => w j = b).card < W.card

/-- `V_U = {w : w_j = b for all j ∈ U}`; `V_U ∩ W = ∅` -/
def MissU (W : Finset (Fin m → Bool)) (b : Bool) (U : Finset (Fin m)) : Prop :=
  ∀ w ∈ W, ∃ j ∈ U, w j ≠ b

end defs

section props
variable {n m : ℕ}

/-- Prop (1): projecting off the last coordinate keeps `MinDeg_j`. -/
theorem prop1 (A : Finset (Fin (n + 1) → Fin m)) (j : Fin n) (d : ℕ)
    (h : MinDegGE A j.castSucc d) : MinDegGE (proj A) j d := by
  intro y hy
  obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hy
  have hd := h x0 hx0
  unfold deg fibre at hd ⊢
  refine hd.trans (Finset.card_le_card_of_injOn Fin.init ?_ ?_)
  · intro z hz
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_filter] at hz ⊢
    refine ⟨Finset.mem_image_of_mem _ hz.1, fun k hk => ?_⟩
    have := hz.2 k.castSucc (fun e => hk (Fin.castSucc_injective _ e))
    simpa [Fin.init] using this
  · intro z hz z' hz' e
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hz hz'
    funext k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · have a := hz.2 (Fin.last n) (fun e => absurd (Fin.castSucc_lt_last j) (by rw [← e]; exact lt_irrefl _))
      have b := hz'.2 (Fin.last n) (fun e => absurd (Fin.castSucc_lt_last j) (by rw [← e]; exact lt_irrefl _))
      rw [a, b]
    · exact congrFun e k

theorem sum_lastDeg (A : Finset (Fin (n + 1) → Fin m)) : ∑ y ∈ proj A, lastDeg A y = A.card :=
  (Finset.card_eq_sum_card_image Fin.init A).symm

/-- Prop (2), multiplicative form: `|A_[n-1]| * AvgDeg_n(A) = |A|`. -/
theorem prop2 (A : Finset (Fin (n + 1) → Fin m)) :
    ((proj A).card : ℚ) * avgDegLast A = A.card := by
  unfold avgDegLast
  by_cases h : (proj A).card = 0
  · have : A = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have : (proj A).Nonempty := ⟨_, Finset.mem_image_of_mem _ hx⟩
      exact (Finset.card_ne_zero.mpr this) h
    subst this; simp [h]
  · have h' : ((proj A).card : ℚ) ≠ 0 := by exact_mod_cast h
    rw [mul_div_cancel₀ _ h']
    exact_mod_cast sum_lastDeg A

end props

/-- Claim 10 (multiplicative): `δ(W) ≤ d → |Bad(W)| ≤ 6d`. -/
def Claim10 : Prop :=
  ∀ (m d : ℕ) (b : Bool) (W : Finset (Fin m → Bool)), DeltaLe m W d → (Bad W b).card ≤ 6 * d

/-- Claim 9 (counting form) for parameters `m k d`: at most `3/4` of the `k`-subsets `U`
have `V_U ∩ W = ∅`. -/
def Claim9 (m k d : ℕ) : Prop :=
  ∀ (b : Bool) (W : Finset (Fin m → Bool)), DeltaLe m W d →
    4 * ((Finset.powersetCard k (Finset.univ : Finset (Fin m))).filter
      fun U => ∀ w ∈ W, ∃ j ∈ U, w j ≠ b).card ≤ 3 * m.choose k

/-- FINAL stage: a row set `A` of the index gadget against more than `2^(m-|A|)` columns is not
monochromatic. -/
theorem final_stage {m : ℕ} (A : Finset (Fin m)) (B : Finset (Fin m → Bool))
    (hB : 2 ^ (m - A.card) < B.card) :
    (∃ x ∈ A, ∃ y ∈ B, y x = true) ∧ (∃ x ∈ A, ∃ y ∈ B, y x = false) := by
  have key : ∀ c : Bool, (∃ x ∈ A, ∃ y ∈ B, y x = c) := by
    intro c
    by_contra hno
    push_neg at hno
    have hcard : B.card ≤ 2 ^ (m - A.card) := by
      have h1 : B.card ≤ (Finset.univ : Finset ({j : Fin m // j ∉ A} → Bool)).card := by
        refine Finset.card_le_card_of_injOn (fun y (j : {j : Fin m // j ∉ A}) => y j.1) (by simp) ?_
        intro y hy y' hy' e
        funext j
        by_cases hj : j ∈ A
        · have a : y j ≠ c := hno j hj y hy
          have b : y' j ≠ c := hno j hj y' hy'
          cases c <;> simp_all
        · exact congrFun e ⟨j, hj⟩
      have h2 : (Finset.univ : Finset ({j : Fin m // j ∉ A} → Bool)).card = 2 ^ (m - A.card) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
          Fintype.card_fin, Fintype.card_coe]
      omega
    omega
  exact ⟨key true, key false⟩


section claim10
variable {m : ℕ}

theorem sum_pow_all (B : Finset (Fin m)) (b : Bool) :
    ∑ w : Fin m → Bool, 3 ^ (B.filter fun j => w j ≠ b).card = 4 ^ B.card * 2 ^ (m - B.card) := by
  have h1 : ∀ w : Fin m → Bool, 3 ^ (B.filter fun j => w j ≠ b).card =
      ∏ j : Fin m, (if j ∈ B ∧ w j ≠ b then 3 else 1) := by
    intro w
    rw [← Finset.prod_const, Finset.prod_filter]
    rw [← Finset.prod_subset (Finset.subset_univ B)]
    · apply Finset.prod_congr rfl; intro j hj; simp [hj]
    · intro j _ hj; simp [hj]
  simp only [h1]
  have h2 := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset Bool))
    (fun (j : Fin m) (b' : Bool) => if j ∈ B ∧ b' ≠ b then (3 : ℕ) else 1)
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  have h3 : ∀ j : Fin m, (∑ b' : Bool, (if j ∈ B ∧ b' ≠ b then (3 : ℕ) else 1)) = if j ∈ B then 4 else 2 := by
    intro j
    rw [Fintype.sum_bool]
    by_cases hj : j ∈ B <;> cases b <;> simp [hj]
  simp only [h3]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have e1 : (Finset.univ.filter fun j => j ∈ B) = B := by ext j; simp
  have e2 : (Finset.univ.filter fun j => j ∉ B).card = m - B.card := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    simp [e1]
  rw [e1, e2]

theorem claim10_proof : Claim10 := by
  intro m d b W hW
  by_contra hlt
  push_neg at hlt
  set B := Bad W b with hB
  set t := B.card with ht
  have hWpos : 0 < W.card := by
    rcases Nat.eq_zero_or_pos W.card with h | h
    · unfold DeltaLe at hW; rw [h] at hW; simp at hW
    · exact h
  have htm : t ≤ m := by
    have := Finset.card_le_univ B; simpa using this
  set wt : (Fin m → Bool) → ℕ := fun w => (B.filter fun j => w j ≠ b).card with hwt
  have hsum : 3 * t * W.card ≤ 4 * ∑ w ∈ W, wt w := by
    have e : ∑ w ∈ W, wt w = ∑ j ∈ B, (W.filter fun w => w j ≠ b).card := by
      simp only [hwt, Finset.card_filter]
      exact Finset.sum_comm
    rw [e, Finset.mul_sum]
    have : ∀ j ∈ B, 3 * W.card ≤ 4 * (W.filter fun w => w j ≠ b).card := by
      intro j hj
      have hj' : 4 * (W.filter fun w => w j = b).card < W.card := by
        have := hj; simp only [hB, Bad, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
      have := Finset.card_filter_add_card_filter_not (s := W) (fun w => w j = b)
      have h7 : (W.filter fun w => w j ≠ b).card = (W.filter fun w => ¬ w j = b).card := rfl
      omega
    calc 3 * t * W.card = ∑ j ∈ B, 3 * W.card := by rw [Finset.sum_const, smul_eq_mul, ht]; ring
      _ ≤ _ := Finset.sum_le_sum this
  have hL : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set a : ℝ := 3 * (t : ℝ) / 4 with ha
  set E : ℝ := Real.exp (Real.log 3 * a) with hE
  have hS : a * W.card ≤ ∑ w ∈ W, (wt w : ℝ) := by
    have : (3 * (t : ℝ) * W.card) ≤ 4 * ∑ w ∈ W, (wt w : ℝ) := by exact_mod_cast hsum
    rw [ha]; linarith
  have tang : ∀ w ∈ W, E * (1 + Real.log 3 * ((wt w : ℝ) - a)) ≤ (3 : ℝ) ^ wt w := by
    intro w _
    have h3 : (3 : ℝ) ^ wt w = E * Real.exp (Real.log 3 * ((wt w : ℝ) - a)) := by
      rw [hE, ← Real.exp_add]
      have : Real.log 3 * a + Real.log 3 * ((wt w : ℝ) - a) = (wt w : ℝ) * Real.log 3 := by ring
      rw [this, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h3]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have := Real.add_one_le_exp (Real.log 3 * ((wt w : ℝ) - a))
    linarith
  have hlow : (W.card : ℝ) * E ≤ ∑ w ∈ W, (3 : ℝ) ^ wt w := by
    have hEpos : 0 < E := Real.exp_pos _
    have e : ∑ w ∈ W, E * (1 + Real.log 3 * ((wt w : ℝ) - a)) =
        E * (W.card + Real.log 3 * ((∑ w ∈ W, (wt w : ℝ)) - a * W.card)) := by
      rw [← Finset.mul_sum]
      congr 1
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      ring
    calc (W.card : ℝ) * E ≤ E * (W.card + Real.log 3 * ((∑ w ∈ W, (wt w : ℝ)) - a * W.card)) := by
          have : 0 ≤ Real.log 3 * ((∑ w ∈ W, (wt w : ℝ)) - a * W.card) :=
            mul_nonneg hL.le (by linarith)
          nlinarith
      _ = _ := e.symm
      _ ≤ _ := Finset.sum_le_sum tang
  have hupN : ∑ w ∈ W, 3 ^ wt w ≤ 4 ^ t * 2 ^ (m - t) := by
    calc ∑ w ∈ W, 3 ^ wt w ≤ ∑ w : Fin m → Bool, 3 ^ wt w :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = _ := sum_pow_all B b
  have hup : (∑ w ∈ W, (3 : ℝ) ^ wt w) ≤ 4 ^ t * 2 ^ (m - t) := by exact_mod_cast hupN
  have hE4 : E ^ 4 = (27 : ℝ) ^ t := by
    rw [hE, ← Real.exp_nat_mul]
    have : ((4 : ℕ) : ℝ) * (Real.log 3 * a) = ((3 * t : ℕ) : ℝ) * Real.log 3 := by
      rw [ha]; push_cast; ring
    rw [this, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [pow_mul]; norm_num
  have h4 : (W.card : ℝ) ^ 4 * 27 ^ t ≤ (4 ^ t * 2 ^ (m - t) : ℝ) ^ 4 := by
    rw [← hE4, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hlow.trans hup) 4
  have h4n : W.card ^ 4 * 27 ^ t ≤ (4 ^ t * 2 ^ (m - t)) ^ 4 := by exact_mod_cast h4
  obtain ⟨r, hr⟩ : ∃ r, m = t + r := ⟨m - t, by omega⟩
  have hmt : m - t = r := by omega
  rw [hmt] at h4n
  have hW4 : 2 ^ (4 * m) ≤ W.card ^ 4 * 2 ^ (4 * d) := by
    have := Nat.pow_le_pow_left hW 4
    calc 2 ^ (4 * m) = (2 ^ m) ^ 4 := by rw [← pow_mul, mul_comm]
      _ ≤ _ := this
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm d 4]
  have hmain : 16 ^ t * 27 ^ t ≤ 16 ^ d * 256 ^ t := by
    have hpos : 0 < 2 ^ (4 * r) := by positivity
    have h5 : 2 ^ (4 * r) * (16 ^ t * 27 ^ t) ≤ 2 ^ (4 * r) * (16 ^ d * 256 ^ t) := by
      have e1 : 2 ^ (4 * m) = 2 ^ (4 * r) * 16 ^ t := by
        rw [hr, mul_add, pow_add, mul_comm]; norm_num [pow_mul]
      have e2 : (4 ^ t * 2 ^ r) ^ 4 = 256 ^ t * 2 ^ (4 * r) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm r 4]
        have a : (4:ℕ) ^ (t * 4) = 256 ^ t := by rw [show (256:ℕ) = 4 ^ 4 by norm_num, ← pow_mul, mul_comm]
        rw [a]
      have e3 : 16 ^ d = 2 ^ (4 * d) := by rw [pow_mul]; norm_num
      calc 2 ^ (4 * r) * (16 ^ t * 27 ^ t) = (2 ^ (4 * r) * 16 ^ t) * 27 ^ t := by ring
        _ = 2 ^ (4 * m) * 27 ^ t := by rw [e1]
        _ ≤ (W.card ^ 4 * 2 ^ (4 * d)) * 27 ^ t := Nat.mul_le_mul_right _ hW4
        _ = 2 ^ (4 * d) * (W.card ^ 4 * 27 ^ t) := by ring
        _ ≤ 2 ^ (4 * d) * (256 ^ t * 2 ^ (4 * r)) := by rw [← e2]; exact Nat.mul_le_mul_left _ h4n
        _ = 2 ^ (4 * r) * (16 ^ d * 256 ^ t) := by rw [e3]; ring
    exact Nat.le_of_mul_le_mul_left h5 hpos
  have h432 : 16 ^ t * 27 ^ t = 432 ^ t := by rw [← mul_pow]; norm_num
  rw [h432] at hmain
  obtain ⟨u, hu⟩ : ∃ u, t = 6 * d + (u + 1) := ⟨t - 6 * d - 1, by omega⟩
  have hA : 16 ^ d * 256 ^ (6 * d) ≤ 432 ^ (6 * d) := by
    have : (16 * 256 ^ 6) ^ d ≤ (432 ^ 6) ^ d := Nat.pow_le_pow_left (by norm_num) d
    calc 16 ^ d * 256 ^ (6 * d) = (16 * 256 ^ 6) ^ d := by rw [mul_pow, ← pow_mul, mul_comm 6 d]
      _ ≤ (432 ^ 6) ^ d := this
      _ = _ := by rw [← pow_mul, mul_comm]
  have hB' : 256 ^ (u + 1) < 432 ^ (u + 1) := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have : 16 ^ d * 256 ^ t < 432 ^ t := by
    rw [hu, pow_add 256, pow_add 432]
    calc 16 ^ d * (256 ^ (6 * d) * 256 ^ (u + 1)) = (16 ^ d * 256 ^ (6 * d)) * 256 ^ (u + 1) := by ring
      _ < 432 ^ (6 * d) * 432 ^ (u + 1) :=
        Nat.mul_lt_mul_of_le_of_lt hA hB' (by positivity)
  omega

end claim10

section claim9
variable {m : ℕ}

/-- number of `k`-subsets of `S` missing `W` -/
def MissCount (b : Bool) (W : Finset (Fin m → Bool)) (S : Finset (Fin m)) (k : ℕ) : ℕ :=
  ((S.powersetCard k).filter fun U => ∀ w ∈ W, ∃ j ∈ U, w j ≠ b).card

theorem double_count (b : Bool) (W : Finset (Fin m → Bool)) (S : Finset (Fin m)) (k : ℕ) :
    (k + 1) * MissCount b W S (k + 1) ≤
      ∑ j ∈ S, MissCount b (W.filter fun w => w j = b) (S.erase j) k := by
  unfold MissCount
  set F := (S.powersetCard (k + 1)).filter fun U => ∀ w ∈ W, ∃ j ∈ U, w j ≠ b with hF
  have h1 : (k + 1) * F.card = ∑ j ∈ S, (F.filter fun U => j ∈ U).card := by
    have e : ∑ j ∈ S, (F.filter fun U => j ∈ U).card = ∑ U ∈ F, (S.filter fun j => j ∈ U).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [e]
    have e2 : ∀ U ∈ F, (S.filter fun j => j ∈ U).card = k + 1 := by
      intro U hU
      have hU' := (Finset.mem_filter.mp hU).1
      rw [Finset.mem_powersetCard] at hU'
      have : S.filter (· ∈ U) = U := by
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hU'.1 h, h⟩⟩
      rw [this, hU'.2]
    rw [Finset.sum_congr rfl e2]
    simp [mul_comm]
  rw [h1]
  apply Finset.sum_le_sum
  intro j hj
  apply Finset.card_le_card_of_injOn (fun U => U.erase j)
  · intro U hU
    simp only [hF, Finset.coe_filter, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.mem_coe] at hU ⊢
    obtain ⟨⟨⟨hsub, hcard⟩, hmiss⟩, hjU⟩ := hU
    refine ⟨⟨Finset.erase_subset_erase j hsub, ?_⟩, ?_⟩
    · rw [Finset.card_erase_of_mem hjU, hcard]; rfl
    · intro w hw
      obtain ⟨j', hj'U, hj'⟩ := hmiss w hw.1
      refine ⟨j', Finset.mem_erase.mpr ⟨?_, hj'U⟩, hj'⟩
      rintro rfl
      exact hj' hw.2
  · intro U hU U' hU' e
    simp only [hF, Finset.coe_filter, Finset.mem_coe, Finset.mem_filter] at hU hU'
    have a := Finset.insert_erase hU.2
    have b' := Finset.insert_erase hU'.2
    simp only at e
    rw [← a, ← b', e]


end claim9

section claim9b
variable {m : ℕ}

theorem miss_zero (b : Bool) (W : Finset (Fin m → Bool)) (S : Finset (Fin m)) (hW : W.Nonempty) :
    MissCount b W S 0 = 0 := by
  unfold MissCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro U hU
  rw [Finset.mem_powersetCard] at hU
  have hU0 : U = ∅ := Finset.card_eq_zero.mp hU.2
  subst hU0
  obtain ⟨w, hw⟩ := hW
  intro h
  obtain ⟨j, hj, _⟩ := h w hw
  simp at hj

theorem miss_le_choose (b : Bool) (W : Finset (Fin m → Bool)) (S : Finset (Fin m)) (k : ℕ) :
    MissCount b W S k ≤ S.card.choose k := by
  unfold MissCount
  calc _ ≤ (S.powersetCard k).card := Finset.card_filter_le _ _
    _ = _ := Finset.card_powersetCard _ _

theorem miss_bound (h10 : Claim10) (b : Bool) : ∀ (k d : ℕ) (W : Finset (Fin m → Bool))
    (S : Finset (Fin m)), DeltaLe m W d →
    MissCount b W S k * (S.card - k) ≤ 6 * k * (d + 2 * k) * S.card.choose k := by
  intro k
  induction k with
  | zero =>
    intro d W S hd
    have hne : W.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      unfold DeltaLe at hd
      simp at hd
    rw [miss_zero b W S hne]; simp
  | succ k ih =>
    intro d W S hd
    by_cases hs : S.card ≤ k + 1
    · rw [Nat.sub_eq_zero_of_le hs]; simp
    push_neg at hs
    set s := S.card with hsdef
    set c := (s - 1).choose k with hc
    set e := s - (k + 1) with he
    have dc := double_count b W S k
    have hBad := h10 m d b W hd
    -- per-coordinate bounds
    have hgood : ∀ j ∈ S, j ∉ Bad W b →
        MissCount b (W.filter fun w => w j = b) (S.erase j) k * e ≤ 6 * k * (d + 2 + 2 * k) * c := by
      intro j hj hjb
      have hjb' : ¬ (4 * (W.filter fun w => w j = b).card < W.card) := by
        intro h; exact hjb (by unfold Bad; simp [h])
      push_neg at hjb'
      have hd2 : DeltaLe m (W.filter fun w => w j = b) (d + 2) := by
        unfold DeltaLe at hd ⊢
        calc 2 ^ m ≤ W.card * 2 ^ d := hd
          _ ≤ (4 * (W.filter fun w => w j = b).card) * 2 ^ d := Nat.mul_le_mul_right _ hjb'
          _ = _ := by rw [pow_add]; ring
      have := ih (d + 2) _ (S.erase j) hd2
      rw [Finset.card_erase_of_mem hj] at this
      have e1 : s - 1 - k = e := by omega
      rw [e1] at this
      exact this
    have hbad : ∀ j ∈ S, MissCount b (W.filter fun w => w j = b) (S.erase j) k * e ≤ c * e := by
      intro j hj
      apply Nat.mul_le_mul_right
      have := miss_le_choose b (W.filter fun w => w j = b) (S.erase j) k
      rwa [Finset.card_erase_of_mem hj] at this
    have hsum : (k + 1) * MissCount b W S (k + 1) * e ≤
        s * (6 * k * (d + 2 + 2 * k) * c) + 6 * d * (c * e) := by
      calc (k + 1) * MissCount b W S (k + 1) * e
          ≤ (∑ j ∈ S, MissCount b (W.filter fun w => w j = b) (S.erase j) k) * e :=
            Nat.mul_le_mul_right _ dc
        _ = ∑ j ∈ S, MissCount b (W.filter fun w => w j = b) (S.erase j) k * e := by
            rw [Finset.sum_mul]
        _ = ∑ j ∈ S.filter (fun j => ¬ j ∈ Bad W b), MissCount b (W.filter fun w => w j = b) (S.erase j) k * e
            + ∑ j ∈ S.filter (· ∈ Bad W b), MissCount b (W.filter fun w => w j = b) (S.erase j) k * e := by
            rw [add_comm]; exact (Finset.sum_filter_add_sum_filter_not S (fun j => j ∈ Bad W b) _).symm
        _ ≤ ∑ j ∈ S.filter (fun j => ¬ j ∈ Bad W b), 6 * k * (d + 2 + 2 * k) * c
            + ∑ j ∈ S.filter (· ∈ Bad W b), c * e := by
            apply add_le_add
            · apply Finset.sum_le_sum
              intro j hj
              rw [Finset.mem_filter] at hj
              exact hgood j hj.1 hj.2
            · apply Finset.sum_le_sum
              intro j hj
              rw [Finset.mem_filter] at hj
              exact hbad j hj.1
        _ ≤ s * (6 * k * (d + 2 + 2 * k) * c) + 6 * d * (c * e) := by
            rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
            apply add_le_add
            · exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
            · apply Nat.mul_le_mul_right
              calc (S.filter (· ∈ Bad W b)).card ≤ (Bad W b).card :=
                    Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
                _ ≤ 6 * d := hBad
    have hid : s * c = (s.choose (k + 1)) * (k + 1) := by
      have := Nat.add_one_mul_choose_eq (s - 1) k
      have hs1 : s - 1 + 1 = s := by omega
      rw [hs1] at this
      exact this
    have hes : e ≤ s := by omega
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos k)
    have key : s * (6 * k * (d + 2 + 2 * k) * c) + 6 * d * (c * e) ≤
        (k + 1) * (6 * (k + 1) * (d + 2 * (k + 1)) * s.choose (k + 1)) := by
      have h1 : (k + 1) * (6 * (k + 1) * (d + 2 * (k + 1)) * s.choose (k + 1)) =
          6 * (k + 1) * (d + 2 * (k + 1)) * (s * c) := by
        rw [hid]; ring
      rw [h1]
      have h2 : 6 * d * (c * e) ≤ 6 * d * (c * s) := by
        apply Nat.mul_le_mul_left; exact Nat.mul_le_mul_left _ hes
      nlinarith [Nat.zero_le (s * c), Nat.zero_le (d * (s * c)), Nat.zero_le (k * (s*c))]
    calc (k + 1) * (MissCount b W S (k + 1) * e) = (k + 1) * MissCount b W S (k + 1) * e := by ring
      _ ≤ _ := hsum
      _ ≤ _ := key

end claim9b

theorem claim9_full (h10 : Claim10) : ∀ (m k d : ℕ) (b : Bool) (W : Finset (Fin m → Bool)),
    8 * k * (d + 2 * k) + k ≤ m → 2 ^ m ≤ W.card * 2 ^ d →
    4 * ((Finset.powersetCard k (Finset.univ : Finset (Fin m))).filter
      fun U => ∀ w ∈ W, ∃ j ∈ U, w j ≠ b).card ≤ 3 * m.choose k := by
  intro m k d b W hm hd
  have hb := miss_bound h10 b k d W Finset.univ hd
  unfold MissCount at hb
  rw [Finset.card_univ, Fintype.card_fin] at hb
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hne : W.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at hd
    have := miss_zero b W Finset.univ hne
    unfold MissCount at this
    rw [this]; simp
  · set N := ((Finset.powersetCard k (Finset.univ : Finset (Fin m))).filter
      fun U => ∀ w ∈ W, ∃ j ∈ U, w j ≠ b).card
    have hpos : 0 < k * (d + 2 * k) := Nat.mul_pos hk (by omega)
    have e8 : 8 * k * (d + 2 * k) = 8 * (k * (d + 2 * k)) := by ring
    have h8 : 8 * (k * (d + 2 * k)) ≤ m - k := by
      rw [e8] at hm
      generalize k * (d + 2 * k) = T at hm ⊢
      omega
    have : N * (8 * (k * (d + 2 * k))) ≤ 6 * (k * (d + 2 * k)) * m.choose k := by
      calc N * (8 * (k * (d + 2 * k))) ≤ N * (m - k) := Nat.mul_le_mul_left _ h8
        _ ≤ 6 * k * (d + 2 * k) * m.choose k := hb
        _ = _ := by ring
    nlinarith [this, hpos]


/-- Claim 9 (counting form), unconditional: Claim 10 is proved above. -/
theorem claim9_exact : ∀ (m k d : ℕ) (b : Bool) (W : Finset (Fin m → Bool)),
    8 * k * (d + 2 * k) + k ≤ m → 2 ^ m ≤ W.card * 2 ^ d →
    4 * ((Finset.powersetCard k (Finset.univ : Finset (Fin m))).filter
      fun U => ∀ w ∈ W, ∃ j ∈ U, w j ≠ b).card ≤ 3 * m.choose k :=
  claim9_full claim10_proof

end GPWCore

theorem OG.PREP : ∀ (m k d : ℕ) (b : Bool) (W : Finset (Fin m → Bool)), 8 * k * (d + 2 * k) + k ≤ m → 2 ^ m ≤ W.card * 2 ^ d → 4 * ((Finset.powersetCard k (Finset.univ : Finset (Fin m))).filter fun U => ∀ w ∈ W, ∃ j ∈ U, w j ≠ b).card ≤ 3 * m.choose k := GPWCore.claim9_exact
