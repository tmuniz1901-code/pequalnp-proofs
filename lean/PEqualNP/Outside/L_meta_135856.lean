import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135856

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def live : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live k s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ live k (insert z rest)) ∨
      (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        ∃ rest : Finset α, s = insert a rest ∧ live k (insert z rest))

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem compress {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ s ⊆ av, live bop uop goal k s := by
  induction k generalizing av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr (Or.inl ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a rest
        have hs : s ⊆ av := Finset.insert_subset ha hrest
        refine ⟨s, hs, Or.inr (Or.inr ⟨a, by simp [s], z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, _, z, _, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

theorem first_live {k : ℕ} {s : Finset α} (h : live bop uop goal (k + 1) s) :
    s = {goal} ∨
    (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live bop uop goal k (insert z rest)) ∨
    (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
      ∃ rest : Finset α, s = insert a rest ∧ live bop uop goal k (insert z rest)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step | ustep
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩ | ⟨a, ha, z, hz, hn, r, hs, tail⟩
      · exact Or.inl done
      · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩)
      · exact Or.inr (Or.inr ⟨a, ha, z, hz, hn, r, hs, Or.inl tail⟩)
    · exact Or.inr (Or.inl step)
    · exact Or.inr (Or.inr ustep)

theorem live_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, rfl, tail⟩ | ⟨a, ha, z, hz, _, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, ha, huop a w hz hD⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem live_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) (hc : s.card = k + 1) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · have := live_card skip; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      have hcard' : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      obtain ⟨w, hw, hD⟩ := ih tail hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

end Live

section Lists

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

theorem ins_perm (w : ℕ) (l : List ℕ) : (ins w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold ins
    by_cases h : Nat.ble w x = true
    · simp [h]
    · simp only [h]
      exact (ih.cons x).trans (.swap _ _ _)

theorem ins_toFinset (w : ℕ) (l : List ℕ) : (ins w l).toFinset = insert w l.toFinset := by
  ext x; simp [(ins_perm w l).mem_iff]

theorem ins_nodup {w : ℕ} {l : List ℕ} (hw : w ∉ l) (hn : l.Nodup) : (ins w l).Nodup :=
  (ins_perm w l).nodup_iff.mpr (List.nodup_cons.mpr ⟨hw, hn⟩)

theorem mem_ins {w x : ℕ} {l : List ℕ} : x ∈ ins w l ↔ x = w ∨ x ∈ l := by
  simpa using (ins_perm w l).mem_iff (a := x)

theorem ins_length (w : ℕ) (l : List ℕ) : (ins w l).length = l.length + 1 := by
  simpa using (ins_perm w l).length_eq

def sortL : List ℕ → List ℕ
  | [] => []
  | x :: xs => ins x (sortL xs)

theorem sortL_perm (l : List ℕ) : (sortL l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (ins_perm x (sortL xs)).trans (ih.cons x)

theorem sortL_toFinset (l : List ℕ) : (sortL l).toFinset = l.toFinset := by
  ext x; simp [(sortL_perm l).mem_iff]

theorem sortL_nodup {l : List ℕ} (hn : l.Nodup) : (sortL l).Nodup :=
  (sortL_perm l).nodup_iff.mpr hn

theorem singleton_list {goal : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

end Lists

section FastP

def P : ℕ := 799
def M60 : ℕ := 3334007216439927137039925895360628898572379161157954080198128905882018618908816035760716100435777145371464955296716620222944400827059682540181678026165415023047578789757007279231539142955907012364482508067943300990845374018738230645581938687
def P60 : ℕ := 3334007216439927137039925895360628898572379161157954080198128905882018618908816035760716100435777145371464955296716620222944400827059682540181678026165415023047578789757007279231539142955907012364482508067943300990845374018738230645581938688
def M2 : ℕ := 11115604119273511155004203516379341078954808628034459829854555773438420767442288059746195644043492354371488380285262345936276764113820994829096254175403202529890646269655103994182676424586271759758982690318770956816351399016354543413171258947224528497906760582311712578507469290405621852969444894723024257422615383000478827841715617235537223051499470957066430322574055062300668685167453676454641191252490075097410460830484002104118443786127982311697061639884742739324040156591161343
def NGOAL : ℕ := 11115604119273511155004203516379341078954808628034459829854555773438420767442288059746195644043492354371488380285262345936276764113820994829096254175403202529890646269655103994182676424586271759758982690318770956816351399016354543413171258943890521281466833445271786683146840391833242691811490814524895351540596764091662792080999516799760077680034515660349810099629654235240986144985775650289226168204911285340403181598944859148211431421645474243753760649039368720585809511009222656
def NT : Bool := true

lemma hM60_def : M60 = 2 ^ P - 1 := by decide +kernel
lemma hP60_def : P60 = 2 ^ P := by decide +kernel
lemma hM2_def : M2 = 2 ^ (2 * P) - 1 := by decide +kernel
lemma hNGOAL_def : M2 ^^^ M60 = NGOAL := by decide +kernel
lemma hM60_proper : M60 ≠ 0 ∧ M60 ≠ M2 := by decide +kernel

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

lemma testBit_M60 (r : ℕ) : M60.testBit r = decide (r < P) := by
  rw [hM60_def, Nat.testBit_two_pow_sub_one]

lemma testBit_M2 (r : ℕ) : M2.testBit r = decide (r < 2 * P) := by
  rw [hM2_def, Nat.testBit_two_pow_sub_one]

def SH : ℕ := 1598
def DM : ℕ := M2
def INV : ℕ := DM + 1
def bhv (e : ℕ) : ℕ := Nat.land e M2
def dpt (e : ℕ) : ℕ := Nat.shiftRight e SH
def mkE (x d : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft d SH)
def tgd (x d : ℕ) : ℕ := Bool.rec d DM (Nat.beq x M60 && Nat.ble d DM)
def tU (s t : ℕ) : ℕ := Bool.rec (Bool.rec (Bool.rec INV s (Nat.beq s t)) s (Nat.beq t 0)) t (Nat.beq s 0)
def tN (x s : ℕ) : ℕ := Bool.rec INV x (Nat.beq s 0)
def eAnd (a b : ℕ) : ℕ :=
  mkE (Nat.land (Nat.land a b) M2) (tgd (Nat.land (Nat.land a b) M2) (tU (dpt a) (dpt b)))
def eOr (a b : ℕ) : ℕ :=
  mkE (Nat.land (Nat.lor a b) M2) (tgd (Nat.land (Nat.lor a b) M2) (tU (dpt a) (dpt b)))
def eNot (a : ℕ) : ℕ :=
  mkE (Nat.xor M2 (Nat.land a M2)) (tgd (Nat.xor M2 (Nat.land a M2)) (tN (Nat.xor M2 (Nat.land a M2)) (dpt a)))

lemma beqT {a b : ℕ} (h : a = b) : Nat.beq a b = true := by subst h; exact Nat.beq_refl a

lemma beqF {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hq : Nat.beq a b
  · rfl
  · exact absurd (Nat.beq_eq.mp hq) h

lemma tU_spec (s t : ℕ) : tU s t = if s = 0 then t else if t = 0 then s else if s = t then s else INV := by
  unfold tU
  by_cases h1 : s = 0
  · rw [if_pos h1, beqT h1] <;> rfl
  · rw [if_neg h1, beqF h1]
    by_cases h2 : t = 0
    · rw [if_pos h2, beqT h2] <;> rfl
    · rw [if_neg h2, beqF h2]
      by_cases h3 : s = t
      · rw [if_pos h3, beqT h3] <;> rfl
      · rw [if_neg h3, beqF h3] <;> rfl

lemma tU_comm (s t : ℕ) : tU s t = tU t s := by
  rw [tU_spec, tU_spec]; split_ifs <;> omega

lemma tU_in {s t H : ℕ} (hs : s = 0 ∨ s = H) (ht : t = 0 ∨ t = H) : tU s t = 0 ∨ tU s t = H := by
  rw [tU_spec]; split_ifs <;> omega

lemma tN_zero (x : ℕ) : tN x 0 = x := rfl
def GoalE : ℕ := 123556654936410249603389152489872708769711917664110864307391606884896287568371945422268490560913316443705890293947789276810498003596690663056553702162509938389333068887193848380066066353871756680300020070613668369663052830103841395863395409024358822750585475159256492670261739474212184653948946108478581688727334948080677144918778368163618294660085148151711774006332250633401682791380305528836013655603362140187440868196961404118030125206255354756885841749812718384989380891996719115445287877814907972375059619266844024995368822193110224224399992106497540364911270969754397548983080104277736495693852005708942567080814845196192693373544646565628332845374093176205240137092516850562953767181088267386342976726661657716754251818291289508506980320551440558136308991045440242754783586947938488511775528653773702810662076973441851161978257902299621429848649909658317233075572761683067874528168362595146580216585655139562850409607355452312987407218076025521551630663679

lemma hSH_def : SH = 2 * P := by decide +kernel
lemma hGoalE_def : GoalE = mkE M60 DM := by decide +kernel
lemma shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl

lemma testBit_mkE_lo (x d r : ℕ) (hr : r < 2 * P) : (mkE x d).testBit r = x.testBit r := by
  have h2 : ¬ (r ≥ SH) := by rw [hSH_def]; omega
  unfold mkE
  rw [lor_eq, shl_eq, Nat.testBit_lor, Nat.testBit_shiftLeft]
  simp [h2]

lemma testBit_mkE_hi (x d i : ℕ) (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) :
    (mkE x d).testBit (2 * P + i) = d.testBit i := by
  unfold mkE
  rw [lor_eq, shl_eq, Nat.testBit_lor, Nat.testBit_shiftLeft, hx (2 * P + i) (by omega), hSH_def]
  simp

lemma testBit_bhv (e r : ℕ) : (bhv e).testBit r = (decide (r < 2 * P) && e.testBit r) := by
  unfold bhv; rw [land_eq, Nat.testBit_land, testBit_M2, Bool.and_comm]

lemma low_land_M2 (y : ℕ) : ∀ r, 2 * P ≤ r → (Nat.land y M2).testBit r = false := by
  intro r hr
  have h2 : ¬ r < 2 * P := by omega
  rw [land_eq, Nat.testBit_land, testBit_M2]; simp [h2]

lemma low_xor (y : ℕ) : ∀ r, 2 * P ≤ r → (Nat.xor M2 (Nat.land y M2)).testBit r = false := by
  intro r hr
  have h2 : ¬ r < 2 * P := by omega
  rw [xor_eq, Nat.testBit_xor, testBit_M2, low_land_M2 y r hr]; simp [h2]

lemma bhv_low (e : ℕ) : ∀ r, 2 * P ≤ r → (bhv e).testBit r = false := low_land_M2 e

lemma bhv_mkE (x d : ℕ) (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : bhv (mkE x d) = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_bhv]
  by_cases h : r < 2 * P
  · rw [testBit_mkE_lo x d r h]; simp [h]
  · rw [hx r (by omega)]; simp [h]

lemma dpt_mkE (x d : ℕ) (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : dpt (mkE x d) = d := by
  apply Nat.eq_of_testBit_eq; intro i
  unfold dpt; rw [shr_eq, Nat.testBit_shiftRight, hSH_def, testBit_mkE_hi x d i hx]

lemma testBit_eAnd (a b r : ℕ) (hr : r < 2 * P) : (eAnd a b).testBit r = (a.testBit r && b.testBit r) := by
  unfold eAnd; rw [testBit_mkE_lo _ _ r hr, land_eq, land_eq, Nat.testBit_land, Nat.testBit_land, testBit_M2]
  simp [hr]

lemma testBit_eOr (a b r : ℕ) (hr : r < 2 * P) : (eOr a b).testBit r = (a.testBit r || b.testBit r) := by
  unfold eOr; rw [testBit_mkE_lo _ _ r hr, land_eq, lor_eq, Nat.testBit_land, Nat.testBit_lor, testBit_M2]
  simp [hr]

lemma testBit_eNot (a r : ℕ) (hr : r < 2 * P) : (eNot a).testBit r = !a.testBit r := by
  unfold eNot; rw [testBit_mkE_lo _ _ r hr, xor_eq, land_eq, Nat.testBit_xor, Nat.testBit_land, testBit_M2]
  simp [hr]

lemma testBit_GoalE (r : ℕ) (hr : r < 2 * P) : GoalE.testBit r = decide (r < P) := by
  rw [hGoalE_def, testBit_mkE_lo _ _ r hr, testBit_M60]

lemma eAnd_comm (a b : ℕ) : eAnd a b = eAnd b a := by
  unfold eAnd; rw [land_eq a b, land_eq b a, Nat.and_comm a b, tU_comm (dpt a) (dpt b)]

lemma eOr_comm (a b : ℕ) : eOr a b = eOr b a := by
  unfold eOr; rw [lor_eq a b, lor_eq b a, Nat.or_comm a b, tU_comm (dpt a) (dpt b)]

def bopP (a b : ℕ) : Finset ℕ :=
  ({eAnd a b, eOr a b} : Finset ℕ).filter (fun z => bhv z ≠ 0 ∧ bhv z ≠ M2 ∧ dpt z ≤ DM)
def uopP (a : ℕ) : Finset ℕ :=
  if NT then ({eNot a} : Finset ℕ).filter (fun z => bhv z ≠ 0 ∧ bhv z ≠ M2 ∧ dpt z ≤ DM) else ∅

theorem bopP_comm (a b : ℕ) : bopP a b = bopP b a := by
  unfold bopP; rw [eAnd_comm a b, eOr_comm a b]

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def nneg (x : ℕ) : ℕ := Nat.xor M2 x

def nsep0 (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.xor M60 (Nat.mod (Nat.shiftRight x P) P60))

def nsepA (x : ℕ) : ℕ :=
  Nat.land (Nat.xor M60 (Nat.mod x P60)) (Nat.mod (Nat.shiftRight x P) P60)

def nsep1 (x : ℕ) : ℕ :=
  Nat.xor (Nat.mod x P60) (Nat.mod (Nat.shiftRight x P) P60)

def nsep (d : Bool) (x : ℕ) : ℕ := Bool.rec (nsep0 x) (nsep1 x) d

def ncuts (d : Bool) (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : ℕ) (ws : List ℕ) : ncuts d (w :: ws) = (nsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List ℕ) :
    ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_nsep0 (x r : ℕ) :
    (nsep0 x).testBit r = (decide (r < P) && (x.testBit r && !(x.testBit (P + r)))) := by
  unfold nsep0
  rw [land_eq, mod_eq, xor_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_mod_two_pow, Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsepA (x r : ℕ) :
    (nsepA x).testBit r = (decide (r < P) && (!(x.testBit r) && x.testBit (P + r))) := by
  unfold nsepA
  rw [land_eq, xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsep1 (x r : ℕ) :
    (nsep1 x).testBit r = (decide (r < P) && (x.testBit r != x.testBit (P + r))) := by
  unfold nsep1
  rw [xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_ncuts (d : Bool) (ws : List ℕ) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (nsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def len (ws : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem len_eq (ws : List ℕ) : len ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change len _ + 1 = _ + 1; rw [ih]

def memN (w : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => Bool.rec ih true (Nat.beq w x)) ws

theorem memN_eq (w : ℕ) (ws : List ℕ) : memN w ws = ws.contains w := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memN w xs) true (Nat.beq w x) = _
    rw [brec, ih, List.contains_cons]
    have hq : Nat.beq w x = (w == x) := rfl
    rw [hq]; cases w == x <;> simp

def isFresh (w : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec (Bool.rec (Bool.rec false (Bool.rec true false (memN w ws)) (Nat.ble (dpt w) DM)) false
    (Nat.beq (bhv w) M2)) false (Nat.beq (bhv w) 0)

def orB (x y : Bool) : Bool := Bool.rec y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by cases w <;> rfl

def frcT {α : Type} (w : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frcT_eq {α : Type} (w : ℕ) (k : ℕ → α) : frcT w k = k w := by cases w <;> rfl

def disjPairGo (ws : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) M60)
    (fun w tl ih =>
      frcT (nsep0 w) (fun w0 =>
      frcT (nsepA w) (fun wA =>
      frcT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec
          (frc (Nat.lor r0 w0) (fun r1 =>
           frc (Nat.lor sA wA) (fun s1 =>
             Bool.rec
               (Bool.rec
                 (orB
                   (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                   (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
                 (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                 (Nat.beq s1 sA))
               (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) M60)))))
    ws

def disjPair (ws : List ℕ) : Bool :=
  Bool.rec (disjPairGo ws 0 0) true (Nat.beq (ncuts false ws) M60)

def isGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a GoalE) (fun _ _ _ => false) t) ws

theorem isGoal_eq (ws : List ℕ) : isGoal ws = (ws == [GoalE]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoal]; rfl
    | cons _ _ => simp [isGoal]

def reach1 (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a GoalE) (Nat.beq (eNot a) GoalE))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (eAnd a b) GoalE) (Nat.beq (eOr a b) GoalE))
        (fun _ _ _ => false) t2)
      t)
    ws

def revK (xs acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs : List ℕ) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k
theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro k
    change Bool.rec (motive := fun _ => Bool) (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) = _
    rw [brec, ih]; by_cases h : Nat.ble w x = true <;> simp [ins, h]

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)
theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call; cases next c <;> rfl

def callChk (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (call next c) (Bool.rec false (call next c) (disjPair c)) chkS)
    (Bool.rec false (call next c) (Nat.beq (ncuts false c) M60))
    chkT

def uOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) : Bool :=
  frc (eNot a) (fun w2 =>
    Bool.rec false
      (revK pre post (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c)))
            (Nat.ble (Nat.succ sz) maxNext))))
      (isFresh w2 ws))

def uAux (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post))
    rest pre preCut

def uScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  uAux d maxNext (len ws) next ws ws [] 0

def bOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (revK mid post (fun m => revK pre m (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk false (Bool.rec false (Nat.beq sz maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble (Nat.sub sz 1) maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sa) M60))
            (Nat.ble sz maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sb) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c))))
            (Nat.ble (Nat.succ sz) maxNext)))))))
      (isFresh w2 ws))

def bPair (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOne d maxNext sz next ws a b sa sb base pre mid post (eAnd a b))
      (bOne d maxNext sz next ws a b sa sb base pre mid post (eOr a b))

def innerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep d b))) true
        (P a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post))
    rest mid midCut

def outerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (ws pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (innerAux d P a (nsep d a) pre preCut rest [] 0))
    ws pre preCut

def bScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  outerAux d (bPair d maxNext (len ws) next ws) ws [] 0

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  let tight := Bool.rec true (Nat.beq sz cap) NT
  orB (isGoal ws)
    (Bool.rec
      (orB (bScan true (Nat.succ k1) next ws)
           (uScan true (Nat.succ k1) next ws))
      (Bool.rec false (bScan false (Nat.succ k1) next ws)
        (Nat.beq (ncuts false ws) M60))
      tight)

def nopt1 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    reach1
    (fun k ih ws => stepF (Nat.succ k) ih ws)

def nopt : ℕ → List ℕ → Bool
  | 0, ws => isGoal ws
  | k + 1, ws => nopt1 k ws

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def keepChk (chkT chkS : Bool) (c : List ℕ) : List (List ℕ) :=
  if chkT then (if Nat.beq (ncuts false c) M60 then [c] else [])
  else if chkS then (if disjPair c then [c] else [])
  else [c]

theorem callChk_eq (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) :
    callChk chkT chkS next c = (keepChk chkT chkS c).any next := by
  unfold callChk keepChk; simp only [brec, call_eq]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) M60 <;> cases disjPair c <;> simp

def kidsBOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if isFresh w ws then
    (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk false (d && Nat.beq sz maxNext) (ins w r) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins a r)) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins b r)) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a (ins b r))) else [])
  else []

def innerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | b :: post, mid, midCut =>
      let sb := nsep d b
      let base := Nat.lor (Nat.lor preCut midCut) (ncuts d post)
      let r := rOf pre mid post
      kidsBOne d maxNext sz ws a b sa sb base r (eAnd a b) ++
      kidsBOne d maxNext sz ws a b sa sb base r (eOr a b) ++
      innerKids d maxNext sz ws a sa pre preCut post (b :: mid) (Nat.lor midCut sb)

def outerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: rest, pre, preCut =>
      let sa := nsep d a
      innerKids d maxNext sz ws a sa pre preCut rest [] 0 ++
      outerKids d maxNext sz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a base : ℕ) (r : List ℕ) : List (List ℕ) :=
  let w := eNot a
  if isFresh w ws then
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w r) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a r)) else [])
  else []

def uKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: post, pre, preCut =>
      kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post) ++
      uKids d maxNext sz ws post (a :: pre) (Nat.lor preCut (nsep d a))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  if !NT || Nat.beq sz cap then
    if Nat.beq (ncuts false ws) M60 then outerKids false (Nat.succ k1) sz ws ws [] 0 else []
  else
    outerKids true (Nat.succ k1) sz ws ws [] 0 ++ uKids true (Nat.succ k1) sz ws ws [] 0

def expand (k1 : ℕ) (L : List (List ℕ)) : List (List ℕ) := L.flatMap (kidsL k1)

theorem bOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOne d maxNext sz next ws a b sa sb base pre mid post w =
      (kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) w).any next := by
  unfold bOne kidsBOne rOf
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh w ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble (Nat.sub sz 1) maxNext <;> cases Nat.beq (Nat.lor (nsep _ w) base) M60 <;>
     cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sa) M60 <;>
     cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sb) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp [Bool.or_assoc])

theorem innerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    ∀ rest mid midCut,
      innerAux d (bPair d maxNext sz next ws) a sa pre preCut rest mid midCut =
        (innerKids d maxNext sz ws a sa pre preCut rest mid midCut).any next := by
  intro rest; induction rest with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid midCut
    change Bool.rec (motive := fun _ => Bool)
      (innerAux d (bPair d maxNext sz next ws) a sa pre preCut post (b :: mid) (Nat.lor midCut (nsep d b))) true
      (bPair d maxNext sz next ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post) = _
    rw [brec, ih]; simp only [innerKids, bPair, orB_eq, bOne_eq, List.any_append]
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (eAnd a b)).any next <;>
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (eOr a b)).any next <;> simp

theorem outerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      outerAux d (bPair d maxNext sz next ws) rem pre preCut =
        (outerKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (outerAux d (bPair d maxNext sz next ws) rest (a :: pre) (Nat.lor preCut (nsep d a))) true
      (innerAux d (bPair d maxNext sz next ws) a (nsep d a) pre preCut rest [] 0) = _
    rw [brec, ih, innerAux_eq]; simp only [outerKids, List.any_append]
    cases (innerKids d maxNext sz ws a (nsep d a) pre preCut rest [] 0).any next <;> simp

theorem uOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) :
    uOne d maxNext sz next ws a base pre post =
      (kidsUOne d maxNext sz ws a base (pre.reverse ++ post)).any next := by
  unfold uOne kidsUOne
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh (eNot a) ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (nsep _ (eNot a)) base) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp)

theorem uAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      uAux d maxNext sz next ws rem pre preCut =
        (uKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux d maxNext sz next ws post (a :: pre) (Nat.lor preCut (nsep d a))) true
      (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post) = _
    rw [brec, ih, uOne_eq]; simp only [uKids, List.any_append]
    cases (kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post)).any next <;> simp

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = ((ws == [GoalE]) || (kidsL k1 ws).any next) := by
  unfold stepF kidsL bScan uScan
  rw [orB_eq, isGoal_eq]
  congr 1
  simp only [brec, orB_eq, outerAux_eq, uAux_eq]
  cases NT <;> cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;>
    cases Nat.beq (ncuts false ws) M60 <;> simp

theorem expand_refute (k : ℕ) (L : List (List ℕ))
    (h1 : L.all (fun ws => !(ws == [GoalE])) = true)
    (h2 : (expand (k + 1) L).all (fun c => !nopt (k + 1) c) = true) :
    L.all (fun ws => !nopt (k + 2) ws) = true := by
  rw [List.all_eq_true]; intro ws hws
  change !stepF (k + 1) (nopt (k + 1)) ws = true
  rw [stepF_eq]
  have hng : (ws == [GoalE]) = false := by simpa using List.all_eq_true.mp h1 ws hws
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL (k + 1) ws).any (nopt (k + 1))
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ expand (k + 1) L := List.mem_flatMap.mpr ⟨ws, hws, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

lemma bopP_sep (r : ℕ) (hr : r < P) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r ≠ z.testBit (P + r)) :
    a.testBit r ≠ a.testBit (P + r) ∨ b.testBit r ≠ b.testBit (P + r) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  have h1 : r < 2 * P := by omega
  have h2 : P + r < 2 * P := by omega
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [testBit_eAnd _ _ _ h1, testBit_eAnd _ _ _ h2, testBit_eOr _ _ _ h1, testBit_eOr _ _ _ h2] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma uopP_sep (r : ℕ) (hr : r < P) (a z : ℕ) (hz : z ∈ uopP a)
    (hd : z.testBit r ≠ z.testBit (P + r)) : a.testBit r ≠ a.testBit (P + r) := by
  unfold uopP at hz; split at hz
  · simp only [Finset.mem_filter, Finset.mem_singleton] at hz
    rcases hz with ⟨rfl, _⟩
    revert hd; rw [testBit_eNot a r (by omega), testBit_eNot a (P + r) (by omega)]
    cases a.testBit r <;> cases a.testBit (P + r) <;> simp
  · simp at hz

lemma bopP_mon (r : ℕ) (hr : r < P) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = true ∧ z.testBit (P + r) = false) :
    (a.testBit r = true ∧ a.testBit (P + r) = false) ∨ (b.testBit r = true ∧ b.testBit (P + r) = false) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  have h1 : r < 2 * P := by omega
  have h2 : P + r < 2 * P := by omega
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [testBit_eAnd _ _ _ h1, testBit_eAnd _ _ _ h2, testBit_eOr _ _ _ h1, testBit_eOr _ _ _ h2] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma bopP_anti (r : ℕ) (hr : r < P) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = false ∧ z.testBit (P + r) = true) :
    (a.testBit r = false ∧ a.testBit (P + r) = true) ∨ (b.testBit r = false ∧ b.testBit (P + r) = true) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  have h1 : r < 2 * P := by omega
  have h2 : P + r < 2 * P := by omega
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [testBit_eAnd _ _ _ h1, testBit_eAnd _ _ _ h2, testBit_eOr _ _ _ h1, testBit_eOr _ _ _ h2] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma ncuts1_of_live {k : ℕ} {ws : List ℕ} (h : live bopP uopP GoalE k ws.toFinset) :
    ncuts true ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : GoalE.testBit r ≠ GoalE.testBit (P + r) := by
      rw [testBit_GoalE r (by omega), testBit_GoalE (P + r) (by omega)]; simp [hr]
    obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r ≠ w.testBit (P + r)) hgd
      (bopP_sep r hr) (uopP_sep r hr) h
    refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
    change (nsep1 w).testBit r = true; rw [testBit_nsep1]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep1 w).testBit r = true at hw; rw [testBit_nsep1] at hw; simp [hr] at hw

lemma ncuts0_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP GoalE k ws.toFinset) (hc : NT = false ∨ ws.length = k + 1) :
    ncuts false ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : GoalE.testBit r = true ∧ GoalE.testBit (P + r) = false := by
      rw [testBit_GoalE r (by omega), testBit_GoalE (P + r) (by omega)]; simp [hr]
    rcases hc with hnt | hc
    · obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r hr) (by intro a z hz; simp [uopP, hnt] at hz) h
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
    · obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r hr) h (by rw [List.toFinset_card_of_nodup hn, hc])
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep0 w).testBit r = true at hw; rw [testBit_nsep0] at hw; simp [hr] at hw

theorem live_slack1_split : ∀ k (s : Finset ℕ), live bopP uopP GoalE k s → s.card = k →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r < P, (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true) := by
  intro k; induction k with
  | zero => intro s h hc; change s = {GoalE} at h; simp [h] at hc
  | succ k ih =>
    intro s h hc
    have hgd : ∀ r < P, GoalE.testBit r = true ∧ GoalE.testBit (P + r) = false := fun r hr => by
      rw [testBit_GoalE r (by omega), testBit_GoalE (P + r) (by omega)]; simp [hr]
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ | ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r hr) skip hc
      exact Or.inl ⟨w, hw, by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ k := by
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨insert a (insert b rest), ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r hr) tail ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopP_mon r hr a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
          · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
        · exact Or.inl ⟨w, by simp [hw'], by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : (insert a (insert b rest)).card = rest.card + 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = k := by rw [Finset.card_insert_of_notMem hzr]; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) tail ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz; rw [testBit_nsep0] at hw0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hw0
                rcases bopP_mon r hr a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
                · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => by simp [hu]),
              Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz; rw [testBit_nsepA] at hwA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hwA
                  rcases bopP_anti r hr a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, by rw [testBit_nsepA]; simp [hr, h1.1, h1.2]⟩
                  · exact Or.inr ⟨b, by simp, by rw [testBit_nsepA]; simp [hr, h2.1, h2.2]⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => by simp [hu]), hSrest.trans (fun u hu => by simp [hu]), hdisj, hcov⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      have ha_nr : a ∉ rest := by
        intro hm; rw [Finset.insert_eq_of_mem hm] at hc; omega
      have hsc : (insert a rest).card = rest.card + 1 := Finset.card_insert_of_notMem ha_nr
      have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      have hzeq : z = eNot a := by
        unfold uopP at hz; split at hz
        · exact (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
        · simp at hz
      refine ⟨rest, {a}, fun u hu => by simp [hu], Finset.singleton_subset_iff.mpr (by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r hr) tail ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, testBit_eNot a r (by omega), testBit_eNot a (P + r) (by omega)] at hd
        rw [testBit_nsepA]; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
        cases ha1 : a.testBit r <;> cases ha2 : a.testBit (P + r) <;> simp_all
      · exact Or.inl ⟨w, hw', by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩

lemma suf_eq_M60 (rest : List ℕ) (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ rest.toFinset) (hS : S ⊆ rest.toFinset)
    (hcov : ∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true))
    (hhi : ∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) M60 = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hR hu), ?_⟩
      rw [testBit_nsep0] at hu0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hu0
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, hu0.1, hu0.2]
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hS hu), ?_⟩
      rw [testBit_nsepA] at huA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at huA
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, huA.1, huA.2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (nsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (nsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hq
        change (nsep1 u).testBit r = true at hu; rw [testBit_nsep1] at hu; simp [hr] at hu
    simp [h1, h2, h3]

lemma disjPairGo_of_split : ∀ (ws : List ℕ), ws.Nodup →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ ws.toFinset → S ⊆ ws.toFinset → Disjoint R S →
      (∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true)) →
      (∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) M60 = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, testBit_M60]
    by_cases hr : r < P
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd R S r0 sA hR hS hdisj hcov hhi
    obtain ⟨hw_nr, hrest_nd⟩ := List.nodup_cons.mp hnd
    change (frcT (nsep0 w) (fun w0 => frcT (nsepA w) (fun wA => frcT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (frc (Nat.lor r0 w0) (fun r1 => frc (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) M60))))) r0 sA = true
    simp only [frcT_eq, frc_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) M60 = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ (w :: rest).toFinset → A.erase w ⊆ rest.toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, P ≤ r → (Nat.lor r0 (nsep0 w)).testBit r = false ∧ sA.testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsep0]
        simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, P ≤ r → r0.testBit r = false ∧ (Nat.lor sA (nsepA w)).testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsepA]
        simp [h1, h2, hlt]
      have hcov_R : w ∉ S → ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S, (nsepA u).testBit r = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
        · right; right; right; exact ⟨u, hu, huA⟩
      have hcov_S : w ∉ R → ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
          (∃ u ∈ R, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu0⟩
        · by_cases huw : u = w
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 (nsep0 w)) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 (nsep0 w) = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
            (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, hu0]; simp
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
          · by_cases huw : u = w
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
        have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hrest_nd (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (nsepA w)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (nsepA w) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
            · by_cases huw : u = w
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, huA]; simp
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
          have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hrest_nd (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w ∈ S
          · right
            have hwR : w ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_M60 rest R (S.erase w) r0 (Nat.lor sA (nsepA w)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd R (S.erase w) r0 (Nat.lor sA (nsepA w))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_M60 rest (R.erase w) S (Nat.lor r0 (nsep0 w)) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd (R.erase w) S (Nat.lor r0 (nsep0 w)) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP GoalE k ws.toFinset) (hc : ws.length = k) : disjPair ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) M60 = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨R, S, hR, hS, hdisj, hcov⟩ := live_slack1_split k ws.toFinset h (by rw [List.toFinset_card_of_nodup hn, hc])
    exact disjPairGo_of_split ws hn R S 0 0 hR hS hdisj (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma hNGOAL_inv (x : ℕ) (hx : M2 ^^^ x = M60) : x = NGOAL := by
  rw [← hNGOAL_def, ← hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

lemma reach1_complete {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP GoalE 1 ws.toFinset) : reach1 ws = true := by
  rcases h with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · have := singleton_list hn h0; subst this; simp [reach1, orB_eq]
  · change insert z rest = {GoalE} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {GoalE} := by simpa using tail
    have hs' : ws.toFinset = {a, b} := by simpa using hs
    have hzg : z = GoalE := Finset.singleton_injective tail'
    subst hzg
    have hlen : ws.length = 2 := by rw [← List.toFinset_card_of_nodup hn, hs', Finset.card_pair hab]
    match ws, hlen, hs' with
    | [x, y], _, hs' =>
      have hxy_fs : ({x, y} : Finset ℕ) = {a, b} := by simpa using hs'
      have hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        have hx : x ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        have hy : y ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        have hne : x ≠ y := by simpa using (List.nodup_cons.mp hn).1
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact absurd rfl hne | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
      simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hz.1 with he | he
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq]; left; exact he.symm
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq]; right; exact he.symm
      · rcases hz.1 with he | he
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq]; left; rw [eAnd_comm]; exact he.symm
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq]; right; rw [eOr_comm]; exact he.symm
  · change insert z rest = {GoalE} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {GoalE} := by simpa using tail
    have hs' : ws.toFinset = {a} := by simpa using hs
    have hzg : z = GoalE := Finset.singleton_injective tail'
    subst hzg
    unfold uopP at hz; split at hz
    · simp only [Finset.mem_filter, Finset.mem_singleton] at hz
      have := singleton_list hn hs'; subst this
      simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq]; right; exact hz.1.symm
    · simp at hz

lemma mem_innerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws pre : List ℕ} {preCut : ℕ} :
    ∀ (l1 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (eAnd a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (eOr a b)) →
      c ∈ innerKids d maxNext sz ws a (nsep d a) pre preCut (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, innerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, innerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_outerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (l1 post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (eAnd a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (eOr a b)) →
      c ∈ outerKids d maxNext sz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, outerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_innerKids_app l1 [] 0 post c (by simpa [lor_eq, Nat.zero_or] using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, outerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_uKids_app {d : Bool} {maxNext sz a : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      c ∈ kidsUOne d maxNext sz ws a (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d post))
            ((l0.reverse ++ acc).reverse ++ post) →
      c ∈ uKids d maxNext sz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, uKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    exact Or.inl hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, uKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma split_two {ws : List ℕ} {a b : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post,
      ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      obtain ⟨l1, post, hxs⟩ := List.append_of_mem hb'
      exact ⟨[], l1, post, Or.inl (by simp [hxs])⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨l1, post, hxs⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr (by simp [hxs])⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

lemma isFresh_true {w : ℕ} {ws : List ℕ} (hok : bhv w ≠ 0 ∧ bhv w ≠ M2 ∧ dpt w ≤ DM) (hm : w ∉ ws) :
    isFresh w ws = true := by
  unfold isFresh; simp only [brec, memN_eq]
  have hb0 : Nat.beq (bhv w) 0 = false := by
    cases h : Nat.beq (bhv w) 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) hok.1
  have hb1 : Nat.beq (bhv w) M2 = false := by
    cases h : Nat.beq (bhv w) M2
    · rfl
    · exact absurd (Nat.beq_eq.mp h) hok.2.1
  have hb2 : Nat.ble (dpt w) DM = true := Nat.ble_eq.mpr hok.2.2
  simp [hb0, hb1, hb2, hm]

lemma ncuts_ins (d : Bool) (w : ℕ) (l : List ℕ) : ncuts d (ins w l) = nsep d w ||| ncuts d l := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_lor, testBit_ncuts]
  cases h : (nsep d w).testBit r
  · simp only [Bool.false_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]
  · simp only [Bool.true_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]

theorem step_kidsL {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : live bopP uopP GoalE (k + 2) ws.toFinset)
    (hng : ws ≠ [GoalE]) :
    ∃ c ∈ kidsL (k + 1) ws, c.Nodup ∧ live bopP uopP GoalE (k + 1) c.toFinset := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ |
      ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · exact absurd (singleton_list hn done) hng
  · have hcard := live_card h; rw [List.toFinset_card_of_nodup hn] at hcard
    have htcard := live_card tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hzp : bhv z ≠ 0 ∧ bhv z ≠ M2 ∧ dpt z ≤ DM := (Finset.mem_filter.mp hz).2
    have hfr : isFresh z ws = true := isFresh_true hzp (fun hm => hout (List.mem_toFinset.mpr hm))
    have go : ∀ {d : Bool} {a b : ℕ} {l0 l1 post : List ℕ},
        ws = l0 ++ (a :: (l1 ++ (b :: post))) →
        ws.toFinset = insert a (insert b rest) →
        z ∈ bopP a b →
        (∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts d c = M60) →
        ∃ c ∈ outerKids d (k + 2) ws.length ws ws [] 0, c.Nodup ∧ live bopP uopP GoalE (k + 1) c.toFinset := by
      intro d a b l0 l1 post hws hset hz' hcut_c
      let r := l0 ++ (l1 ++ post)
      have hperm : ws.Perm (a :: b :: r) := by
        rw [hws]
        have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
        have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ (l1 ++ post))) := by
          simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
        exact p1.trans (p2.cons a)
      have habr := hperm.nodup_iff.mp hn
      have hr_nd : r.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2
      have ha_nr : a ∉ r := fun hm => (List.nodup_cons.mp habr).1 (List.mem_cons_of_mem _ hm)
      have hb_nr : b ∉ r := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
      have hab' : a ≠ b := fun he => (List.nodup_cons.mp habr).1 (by simp [he])
      have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
      have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
        simp [r, ncuts_append, Nat.or_assoc]
      have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a ∧ v ≠ b := by
        intro v
        have hbase : ws.toFinset = insert a (insert b r.toFinset) := by ext x; simp [hperm.mem_iff]
        have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b rest) := by rw [← hbase, ← hset]
        simp only [Finset.mem_insert, List.mem_toFinset] at he
        constructor
        · intro hv
          have hne1 : v ≠ a := fun h => ha_nr (h ▸ hv)
          have hne2 : v ≠ b := fun h => hb_nr (h ▸ hv)
          rcases he.mp (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact ⟨hr, hne1, hne2⟩
        · rintro ⟨hv, hne1, hne2⟩
          rcases he.mpr (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact hr
      have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
          ((kept = r ∧ ws.length - 1 ≤ k + 2) ∨
           (kept = ins a r ∧ ws.length ≤ k + 2) ∨
           (kept = ins b r ∧ ws.length ≤ k + 2) ∨
           (kept = ins a (ins b r) ∧ ws.length + 1 ≤ k + 2)) := by
        by_cases ha' : a ∈ rest <;> by_cases hb' : b ∈ rest
        · have hnd : (ins a (ins b r)).Nodup := ins_nodup (by simp [mem_ins, hab', ha_nr]) (ins_nodup hb_nr hr_nd)
          have hfs : (ins a (ins b r)).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 2 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length, ins_length]
          exact ⟨ins a (ins b r), hnd, hfs, Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))⟩
        · have hnd : (ins a r).Nodup := ins_nodup ha_nr hr_nd
          have hfs : (ins a r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins a r, hnd, hfs, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
        · have hnd : (ins b r).Nodup := ins_nodup hb_nr hr_nd
          have hfs : (ins b r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins b r, hnd, hfs, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
        · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all,
            Or.inl ⟨rfl, by omega⟩⟩
      obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
      have hz_nk : z ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
      let c := ins z kept
      have hnc : c.Nodup := ins_nodup hz_nk hnk
      have hfc : c.toFinset = insert z rest := by rw [ins_toFinset, hfk]
      have hlive_c : live bopP uopP GoalE (k + 1) c.toFinset := hfc ▸ tail
      have hcut : ncuts d c = M60 := hcut_c c hnc hfc
      have hmem_chk : ∀ chkT chkS : Bool,
          (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
          c ∈ keepChk chkT chkS c := by
        intro chkT chkS hT hS; unfold keepChk; cases chkT
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases chkS
          · simp
          · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
        · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
      have hbin : c ∈ kidsBOne d (k + 2) ws.length ws a b (nsep d a) (nsep d b) (ncuts d r) r z := by
        unfold kidsBOne
        simp only [hfr, ↓reduceIte, List.mem_append]
        rcases hform with ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩
        · have hq : nsep d z ||| ncuts d r = M60 := by simpa [c, ncuts_ins] using hcut
          left; left; left
          have hcond : (Nat.ble (Nat.sub ws.length 1) (k + 2) && Nat.beq (Nat.lor (nsep d z) (ncuts d r)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk false (d && Nat.beq ws.length (k + 2)) (by simp) (fun h => by
            have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2
            simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d a = M60 := by
            have hc' : nsep d z ||| (nsep d a ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d a).testBit i <;> rfl
          left; left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d a)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d b = M60 := by
            have hc' : nsep d z ||| (nsep d b ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d b).testBit i <;> rfl
          left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d b)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · right
          have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hle
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 2)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      have hmem : c ∈ outerKids d (k + 2) ws.length ws ws [] 0 := by
        have htmp : c ∈ outerKids d (k + 2) ws.length ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
          apply mem_outerKids_app l0 [] 0 l1 post c
          have hrEq : rOf (l0.reverse ++ []) l1.reverse post = r := by simp [rOf, r]
          rw [hrEq, hbase_cut]
          have hzop := (Finset.mem_filter.mp hz').1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzop
          rcases hzop with rfl | rfl
          · exact Or.inl hbin
          · exact Or.inr hbin
        rwa [← hws] at htmp
      exact ⟨c, hmem, hnc, hlive_c⟩
    unfold kidsL; simp only [len_eq]
    split_ifs with htight hcut0
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have hcut_child : ∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts false c = M60 := by
        intro c hnc hfc
        have hlc : live bopP uopP GoalE (k + 1) c.toFinset := hfc ▸ tail
        rcases htight with hnt | hlen
        · exact ncuts0_of_live hnc hlc (Or.inl hnt)
        · have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.toFinset_card_of_nodup hn, hs]
            have h1 := Finset.card_insert_le a (insert b rest)
            have h2 := Finset.card_insert_le b rest; omega
          have hclen : c.length = k + 2 := by
            rw [← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hnc hlc (Or.inr hclen)
      obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · exact go hws hs hz hcut_child
      · exact go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) hcut_child
    · exfalso
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have h0 := ncuts0_of_live hn h htight; simp [h0] at hcut0
    · obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws hs hz (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
  · have hnt : NT = true := by
      unfold uopP at hz; split at hz
      · assumption
      · simp at hz
    have hz_eq : z = eNot a ∧ (bhv z ≠ 0 ∧ bhv z ≠ M2 ∧ dpt z ≤ DM) := by
      unfold uopP at hz; simp only [hnt, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton] at hz; exact hz
    rcases hz_eq with ⟨rfl, hzok⟩
    have htcard := live_card tail
    have hzr : eNot a ∉ rest := fun hm => hout (by rw [hs]; exact Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hws_le : ws.length ≤ k + 2 := by
      rw [← List.toFinset_card_of_nodup hn, hs]; have := Finset.card_insert_le a rest; omega
    have hfr : isFresh (eNot a) ws = true := isFresh_true hzok (fun hm => hout (List.mem_toFinset.mpr hm))
    obtain ⟨l0, post, hws⟩ := List.append_of_mem (List.mem_toFinset.mp ha)
    let r := l0 ++ post
    have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
    have har := hperm.nodup_iff.mp hn
    have ha_nr : a ∉ r := (List.nodup_cons.mp har).1
    have hr_nd : r.Nodup := (List.nodup_cons.mp har).2
    have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
    have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by simp [r, ncuts_append]
    have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a := by
      intro v
      have hbase : ws.toFinset = insert a r.toFinset := by ext x; simp [hperm.mem_iff]
      have he : (v ∈ insert a r.toFinset) ↔ v ∈ insert a rest := by rw [← hbase, ← hs]
      simp only [Finset.mem_insert, List.mem_toFinset] at he
      constructor
      · intro hv; have hne : v ≠ a := fun h => ha_nr (h ▸ hv)
        rcases he.mp (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact ⟨hr, hne⟩
      · rintro ⟨hv, hne⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact hr
    have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
        (kept = r ∨ (ws.length + 1 ≤ k + 2 ∧ kept = ins a r)) := by
      by_cases ha' : a ∈ rest
      · have hnd := ins_nodup ha_nr hr_nd
        have hfs : (ins a r).toFinset = rest := by
          ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> simp_all
        have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
        exact ⟨ins a r, hnd, hfs, Or.inr ⟨by omega, rfl⟩⟩
      · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> simp_all, Or.inl rfl⟩
    obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
    have hz_nk : eNot a ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
    let c := ins (eNot a) kept
    have hnc : c.Nodup := ins_nodup hz_nk hnk
    have hfc : c.toFinset = insert (eNot a) rest := by rw [ins_toFinset, hfk]
    have hlive_c : live bopP uopP GoalE (k + 1) c.toFinset := hfc ▸ tail
    have hcut : ncuts true c = M60 := ncuts1_of_live hlive_c
    have hmem_chk : ∀ chkT chkS : Bool,
        (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
        c ∈ keepChk chkT chkS c := by
      intro chkT chkS hT hS; unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
      · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
    have hun : c ∈ kidsUOne true (k + 2) ws.length ws a (ncuts true r) r := by
      unfold kidsUOne
      simp only [hfr, ↓reduceIte, List.mem_append]
      rcases hform with rfl | ⟨hkeep, rfl⟩
      · have hq : nsep true (eNot a) ||| ncuts true r = M60 := by simpa [c, ncuts_ins] using hcut
        left
        have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (nsep true (eNot a)) (ncuts true r)) M60) = true := by
          simp [Nat.ble_eq, hws_le, hq]
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq ws.length (k + 2)) (true && Nat.beq (Nat.succ ws.length) (k + 2))
          (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      · right
        have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hkeep
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 2)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
    have hmem_un : c ∈ uKids true (k + 2) ws.length ws ws [] 0 := by
      have htmp : c ∈ uKids true (k + 2) ws.length ws (l0 ++ (a :: post)) [] 0 := by
        apply mem_uKids_app l0 [] 0 post c; rw [hbase_cut]; simpa [r] using hun
      rwa [← hws] at htmp
    unfold kidsL; simp only [len_eq, hnt, Bool.not_true, Bool.false_or]
    have hne_cap : Nat.beq ws.length (k + 3) = false := by
      cases hb : Nat.beq ws.length (k + 3)
      · rfl
      · have := Nat.beq_eq.mp hb; omega
    simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
    exact ⟨c, List.mem_append_right _ hmem_un, hnc, hlive_c⟩

theorem nopt_complete : ∀ k (ws : List ℕ), ws.Nodup → live bopP uopP GoalE k ws.toFinset →
    nopt k ws = true := by
  intro k; induction k with
  | zero => intro ws hn h; simp [nopt, isGoal_eq, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact fun ws hn h => reach1_complete hn h
    | succ k =>
      intro ws hn h
      change stepF (k + 1) (nopt (k + 1)) ws = true
      rw [stepF_eq, Bool.or_eq_true]
      by_cases hg : ws = [GoalE]
      · left; simp [hg]
      · right; rw [List.any_eq_true]
        obtain ⟨c, hc, hnc, hlc⟩ := step_kidsL hn h hg
        exact ⟨c, hc, ih c hnc hlc⟩

end FastP

section CircP

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega


def pt (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
def rows2P : List (Fin 6 → Bool) := [pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 12, pt 13, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 28, pt 29, pt 32, pt 33, pt 34, pt 35, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 12, pt 13, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 28, pt 29, pt 32, pt 33, pt 34, pt 35, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 12, pt 13, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 28, pt 29, pt 32, pt 33, pt 34, pt 35, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 12, pt 13, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 28, pt 29, pt 32, pt 33, pt 34, pt 35, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 12, pt 13, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 28, pt 29, pt 32, pt 33, pt 34, pt 35, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 12, pt 13, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 28, pt 29, pt 32, pt 33, pt 34, pt 35, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 12, pt 13, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 28, pt 29, pt 32, pt 33, pt 34, pt 35, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 12, pt 13, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 28, pt 29, pt 32, pt 33, pt 34, pt 35, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 12, pt 13, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 28, pt 29, pt 32, pt 33, pt 34, pt 35, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 12, pt 13, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 28, pt 29, pt 32, pt 33, pt 34, pt 35, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 12, pt 13, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 28, pt 29, pt 32, pt 33, pt 34, pt 35, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 12, pt 13, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 28, pt 29, pt 32, pt 33, pt 34, pt 35, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 12, pt 13, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 28, pt 29, pt 32, pt 33, pt 34, pt 35, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 12, pt 13, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 28, pt 29, pt 32, pt 33, pt 34, pt 35, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 12, pt 13, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 28, pt 29, pt 32, pt 33, pt 34, pt 35, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 12, pt 13, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 28, pt 29, pt 32, pt 33, pt 34, pt 35, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 12, pt 13, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 28, pt 29, pt 32, pt 33, pt 34, pt 35, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62]
def oneRow (p : Fin 6 → Bool) : List Bool := List.ofFn p
def X2P : List (List Bool) := rows2P.map oneRow

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_lt2P {W : List (List Bool)} (hN : W.length = 2 * P) (i r : ℕ) (hr : 2 * P ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x &&& M2 = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x ||| M2 = M2 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 ∧
  (NT = false → g.op ≠ GateOp.not)

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < 2 * P → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (2 * P ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

lemma tgd_ne {x d : ℕ} (h : x ≠ M60) : tgd x d = d := by
  have hb : Nat.beq x M60 = false := by
    cases hq : Nat.beq x M60
    · rfl
    · exact absurd (Nat.beq_eq.mp hq) h
  unfold tgd; rw [brec]; simp [hb]

lemma tgd_goal {d : ℕ} (h : d ≤ DM) : tgd M60 d = DM := by
  have hb : Nat.ble d DM = true := Nat.ble_eq.mpr h
  unfold tgd; rw [brec]; simp [hb]

lemma tgd_le {x d : ℕ} (h : d ≤ DM) : tgd x d ≤ DM := by
  unfold tgd; rw [brec]; split_ifs <;> omega

def avT (av : Finset ℕ) (x H : ℕ) : Prop := x = 0 ∨ x = M2 ∨ ∃ e ∈ av, bhv e = x ∧ (dpt e = 0 ∨ dpt e = H)

def bstepE (av : Finset ℕ) (E : ℕ) : Prop :=
  (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ E ∈ bopP a b) ∨ (∃ a ∈ av, E ∈ uopP a)

def cntN (gs : List Gate) : ℕ := PEqualNP.NotBracket.notCount ⟨gs, 0⟩

lemma cntN_cons_not {g : Gate} (gs : List Gate) (h : g.op = GateOp.not) : cntN (g :: gs) = cntN gs + 1 := by
  unfold cntN PEqualNP.NotBracket.notCount; simp [List.filter_cons, h]

lemma cntN_cons_other {g : Gate} (gs : List Gate) (h : g.op ≠ GateOp.not) : cntN (g :: gs) = cntN gs := by
  unfold cntN PEqualNP.NotBracket.notCount; simp [List.filter_cons, h]

lemma avT_sub {av av' : Finset ℕ} {x H : ℕ} (h : avT av x H) (hs : av ⊆ av') : avT av' x H := by
  rcases h with h0 | h1 | ⟨e, he, hb, hd⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨e, hs he, hb, hd⟩)

lemma avT_zero {av : Finset ℕ} {x H : ℕ} (h : avT av x 0) : avT av x H := by
  rcases h with h0 | h1 | ⟨e, he, hb, hd⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨e, he, hb, Or.inl (by rcases hd with h | h <;> exact h)⟩)

lemma avT_shift {av : Finset ℕ} {x H H' : ℕ} (h : avT av x H) (hH : H' = H ∨ H = 0) : avT av x H' := by
  rcases hH with rfl | rfl
  · exact h
  · exact avT_zero h

lemma build_goal {k : ℕ} {av : Finset ℕ} (h : GoalE ∈ av) : build bopP uopP GoalE k av := by
  induction k with
  | zero => exact h
  | succ k ih => exact Or.inl ih

lemma land_bhv (e1 e2 : ℕ) : Nat.land (Nat.land e1 e2) M2 = bhv e1 &&& bhv e2 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [land_eq, land_eq, Nat.testBit_land, Nat.testBit_land, Nat.testBit_land, testBit_bhv, testBit_bhv, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]

lemma lor_bhv (e1 e2 : ℕ) : Nat.land (Nat.lor e1 e2) M2 = bhv e1 ||| bhv e2 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [land_eq, lor_eq, Nat.testBit_land, Nat.testBit_lor, Nat.testBit_lor, testBit_bhv, testBit_bhv, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]

lemma eAnd_mkE (e1 e2 : ℕ) :
    eAnd e1 e2 = mkE (bhv e1 &&& bhv e2) (tgd (bhv e1 &&& bhv e2) (tU (dpt e1) (dpt e2))) := by
  unfold eAnd; rw [land_bhv]

lemma eOr_mkE (e1 e2 : ℕ) :
    eOr e1 e2 = mkE (bhv e1 ||| bhv e2) (tgd (bhv e1 ||| bhv e2) (tU (dpt e1) (dpt e2))) := by
  unfold eOr; rw [lor_bhv]

lemma eNot_mkE (e : ℕ) : eNot e = mkE (M2 ^^^ bhv e) (tgd (M2 ^^^ bhv e) (tN (M2 ^^^ bhv e) (dpt e))) := rfl

lemma okE_mkE {z dz : ℕ} (hlow : ∀ r, 2 * P ≤ r → z.testBit r = false) (h0 : z ≠ 0) (h1 : z ≠ M2)
    (hd : dz ≤ DM) :
    bhv (mkE z (tgd z dz)) ≠ 0 ∧ bhv (mkE z (tgd z dz)) ≠ M2 ∧ dpt (mkE z (tgd z dz)) ≤ DM := by
  rw [bhv_mkE _ _ hlow, dpt_mkE _ _ hlow]; exact ⟨h0, h1, tgd_le hd⟩

lemma le_DM_of_low {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x ≤ DM := by
  have h1 : x < 2 ^ (2 * P) := Nat.lt_pow_two_of_testBit x (fun i hi => hx i hi)
  have h2 : DM = 2 ^ (2 * P) - 1 := hM2_def
  omega

lemma not_caseT (av : Finset ℕ) {x : ℕ} (h : avT av x 0) (hnt : NT = true)
    (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) :
    avT av (M2 ^^^ x) 0 ∨ ((M2 ^^^ x) ≤ DM ∧ bstepE av (mkE (M2 ^^^ x) (tgd (M2 ^^^ x) (M2 ^^^ x)))) := by
  rcases h with h0 | h1 | ⟨e, he, hb, hd⟩
  · left; right; left; simp [h0]
  · left; left; simp [h1]
  · by_cases hz0 : M2 ^^^ x = 0
    · exact Or.inl (Or.inl hz0)
    · by_cases hz1 : M2 ^^^ x = M2
      · exact Or.inl (Or.inr (Or.inl hz1))
      · right
        have hlow : ∀ r, 2 * P ≤ r → (M2 ^^^ x).testBit r = false := fun r hr => by
          have h2 : ¬ r < 2 * P := by omega
          rw [Nat.testBit_xor, testBit_M2, hx r hr]; simp [h2]
        have hd0 : dpt e = 0 := by rcases hd with h | h <;> exact h
        refine ⟨le_DM_of_low hlow, Or.inr ⟨e, he, ?_⟩⟩
        unfold uopP; simp only [hnt, ↓reduceIte]
        refine Finset.mem_filter.mpr ⟨?_, okE_mkE hlow hz0 hz1 (le_DM_of_low hlow)⟩
        rw [Finset.mem_singleton, eNot_mkE, hb, hd0, tN_zero]

lemma and_caseT (av : Finset ℕ) {x y H : ℕ} (hx : avT av x H) (hy : avT av y H)
    (hxl : ∀ r, 2 * P ≤ r → x.testBit r = false) (hyl : ∀ r, 2 * P ≤ r → y.testBit r = false)
    (hH : H ≤ DM) :
    avT av (x &&& y) H ∨ ∃ t, (t = 0 ∨ t = H) ∧ bstepE av (mkE (x &&& y) (tgd (x &&& y) t)) := by
  by_cases hz0 : x &&& y = 0
  · exact Or.inl (Or.inl hz0)
  · by_cases hz1 : x &&& y = M2
    · exact Or.inl (Or.inr (Or.inl hz1))
    · rcases hx with hx0 | hx1 | ⟨e1, he1, hb1, hd1⟩
      · simp [hx0] at hz0
      · left; rw [hx1, Nat.and_comm, land_M2 hyl]; exact hy
      · rcases hy with hy0 | hy1 | ⟨e2, he2, hb2, hd2⟩
        · simp [hy0] at hz0
        · left; rw [hy1, land_M2 hxl]; exact Or.inr (Or.inr ⟨e1, he1, hb1, hd1⟩)
        · by_cases he : e1 = e2
          · left; rw [← hb1, ← hb2, ← he, Nat.and_self]; exact Or.inr (Or.inr ⟨e1, he1, rfl, hd1⟩)
          · right
            have hlow : ∀ r, 2 * P ≤ r → (x &&& y).testBit r = false := fun r hr => by
              rw [Nat.testBit_land, hxl r hr]; rfl
            have hin := tU_in hd1 hd2
            refine ⟨tU (dpt e1) (dpt e2), hin, Or.inl ⟨e1, he1, e2, he2, he, ?_⟩⟩
            unfold bopP
            refine Finset.mem_filter.mpr ⟨?_, okE_mkE hlow hz0 hz1 (by rcases hin with h | h <;> omega)⟩
            rw [eAnd_mkE, hb1, hb2]; simp

lemma or_caseT (av : Finset ℕ) {x y H : ℕ} (hx : avT av x H) (hy : avT av y H)
    (hxl : ∀ r, 2 * P ≤ r → x.testBit r = false) (hyl : ∀ r, 2 * P ≤ r → y.testBit r = false)
    (hH : H ≤ DM) :
    avT av (x ||| y) H ∨ ∃ t, (t = 0 ∨ t = H) ∧ bstepE av (mkE (x ||| y) (tgd (x ||| y) t)) := by
  by_cases hz0 : x ||| y = 0
  · exact Or.inl (Or.inl hz0)
  · by_cases hz1 : x ||| y = M2
    · exact Or.inl (Or.inr (Or.inl hz1))
    · rcases hx with hx0 | hx1 | ⟨e1, he1, hb1, hd1⟩
      · left; rw [hx0, Nat.zero_or]; exact hy
      · rw [hx1, Nat.or_comm, lor_M2 hyl] at hz1; exact absurd rfl hz1
      · rcases hy with hy0 | hy1 | ⟨e2, he2, hb2, hd2⟩
        · left; rw [hy0, Nat.or_zero]; exact Or.inr (Or.inr ⟨e1, he1, hb1, hd1⟩)
        · rw [hy1, lor_M2 hxl] at hz1; exact absurd rfl hz1
        · by_cases he : e1 = e2
          · left; rw [← hb1, ← hb2, ← he, Nat.or_self]; exact Or.inr (Or.inr ⟨e1, he1, rfl, hd1⟩)
          · right
            have hlow : ∀ r, 2 * P ≤ r → (x ||| y).testBit r = false := fun r hr => by
              rw [Nat.testBit_lor, hxl r hr, hyl r hr]; rfl
            have hin := tU_in hd1 hd2
            refine ⟨tU (dpt e1) (dpt e2), hin, Or.inl ⟨e1, he1, e2, he2, he, ?_⟩⟩
            unfold bopP
            refine Finset.mem_filter.mpr ⟨?_, okE_mkE hlow hz0 hz1 (by rcases hin with h | h <;> omega)⟩
            rw [eOr_mkE, hb1, hb2]; simp

theorem gate_stepT {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (av : Finset ℕ) (H : ℕ) (hH : H ≤ DM)
    (hinv : ∀ i, avT av (beh W i) H)
    (g : Gate) (hg : okGateN g) (hnot : g.op = GateOp.not → H = 0) :
    ∃ z H', beh (W.map (fun w => step w g)) L = z ∧ H' ≤ DM ∧ (H' = H ∨ H = 0) ∧
      (g.op = GateOp.not ∨ H' = H) ∧
      (avT av z H' ∨ ∃ t, (t = 0 ∨ t = H') ∧ bstepE av (mkE z (tgd z t))) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen, hnt_g⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen hnt_g hnot
  have hi := beh_lt2P hN
  have hmk : ∀ r, 2 * P ≤ r → M2.testBit r = false := fun r hr => by rw [testBit_M2]; simp; omega
  have hmk' : ∀ r, r < 2 * P → M2.testBit r = true := fun r hr => by rw [testBit_M2]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨M2, H, beh_new hl hN _ _ ?_, hH, Or.inl rfl, Or.inr rfl, Or.inl (Or.inr (Or.inl rfl))⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, H, beh_new hl hN _ _ ?_, hH, Or.inl rfl, Or.inr rfl, Or.inl (Or.inl rfl)⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨M2, H, beh_new hl hN _ _ ?_, hH, Or.inl rfl, Or.inr rfl, Or.inl (Or.inr (Or.inl rfl))⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, H, beh_new hl hN _ _ ?_, hH, Or.inl rfl, Or.inr rfl, Or.inl (hinv i)⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, H, beh_new hl hN _ _ ?_, hH, Or.inl rfl, Or.inr rfl, Or.inl (hinv i)⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      have hH0 : H = 0 := hnot rfl
      have h0 : avT av (beh W i) 0 := by rw [← hH0]; exact hinv i
      rcases not_caseT av h0 hnt_t (hi i) with hin | ⟨hle, hst⟩
      · refine ⟨M2 ^^^ beh W i, H, beh_new hl hN _ _ ?_, hH, Or.inl rfl, Or.inr rfl,
          Or.inl (by rw [hH0]; exact hin)⟩
        intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
      · refine ⟨M2 ^^^ beh W i, M2 ^^^ beh W i, beh_new hl hN _ _ ?_, hle, Or.inr hH0, Or.inl rfl,
          Or.inr ⟨_, Or.inr rfl, hst⟩⟩
        intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, H, beh_new hl hN _ _ ?_, hH, Or.inl rfl, Or.inr rfl,
        and_caseT av (hinv i) (hinv j) (hi i) (hi j) hH⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
        fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, H, beh_new hl hN _ _ ?_, hH, Or.inl rfl, Or.inr rfl,
        or_caseT av (hinv i) (hinv j) (hi i) (hi j) hH⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
        fun hr => by simp [hi i r hr, hi j r hr]⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      have hH0 : H = 0 := hnot rfl
      have h0 : avT av (beh W i) 0 := by rw [← hH0]; exact hinv i
      rcases not_caseT av h0 hnt_t (hi i) with hin | ⟨hle, hst⟩
      · refine ⟨M2 ^^^ beh W i, H, beh_new hl hN _ _ ?_, hH, Or.inl rfl, Or.inr rfl,
          Or.inl (by rw [hH0]; exact hin)⟩
        intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
      · refine ⟨M2 ^^^ beh W i, M2 ^^^ beh W i, beh_new hl hN _ _ ?_, hle, Or.inr hH0, Or.inl rfl,
          Or.inr ⟨_, Or.inr rfl, hst⟩⟩
        intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildT (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g) :
    ∀ (L : ℕ) (W : List (List Bool)) (H : ℕ) (av : Finset ℕ), (∀ w ∈ W, w.length = L) →
      W.length = 2 * P → (∀ e ∈ av, bhv e ≠ M60) → H ≤ DM → cntN gs ≤ 1 → (0 < cntN gs → H = 0) →
      (∀ i, avT av (beh W i) H) →
      ∀ o, beh (stepAll gs W) o = M60 → build bopP uopP GoalE gs.length av := by
  induction gs with
  | nil =>
    intro L W H av _ _ hnoG _ _ _ hinv o ho
    exfalso
    have h := hinv o
    rw [show beh W o = M60 from ho] at h
    rcases h with h0 | h1 | ⟨e, he, hb, _⟩
    · exact hM60_proper.1 h0
    · exact hM60_proper.2 h1
    · exact hnoG e he hb
  | cons g gs ih =>
    intro L W H av hl hN hnoG hH hc hc0 hinv o ho
    have hnot : g.op = GateOp.not → H = 0 := fun h => hc0 (by rw [cntN_cons_not gs h]; omega)
    obtain ⟨z, H', hbz, hH', hHH, hop', hcase⟩ := gate_stepT hl hN av H hH hinv g (hg g (by simp)) hnot
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = 2 * P := by simp [hN]
    have hzlow : ∀ r, 2 * P ≤ r → z.testBit r = false := fun r hr => hbz ▸ beh_lt2P hN' L r hr
    have hgs : ∀ g' ∈ gs, okGateN g' := fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')
    have hc' : cntN gs ≤ 1 := by
      by_cases hgn : g.op = GateOp.not
      · rw [cntN_cons_not gs hgn] at hc; omega
      · rw [cntN_cons_other gs hgn] at hc; exact hc
    have hc0' : 0 < cntN gs → H' = 0 := by
      intro hpos
      by_cases hgn : g.op = GateOp.not
      · rw [cntN_cons_not gs hgn] at hc; omega
      · have hH0 : H = 0 := hc0 (by rw [cntN_cons_other gs hgn]; exact hpos)
        rcases hop' with hn | heq
        · exact absurd hn hgn
        · rw [heq, hH0]
    have hnew : ∀ av' : Finset ℕ, av ⊆ av' → avT av' z H' →
        ∀ i, avT av' (beh (W.map (fun w => step w g)) i) H' := by
      intro av' hsub hz i
      by_cases hiL : i = L
      · rw [hiL, hbz]; exact hz
      · rw [beh_old hl g hiL]
        exact avT_shift (avT_sub (hinv i) hsub) hHH
    rw [List.length_cons]
    have ho' : beh (stepAll gs (W.map (fun w => step w g))) o = M60 := ho
    rcases hcase with hin | ⟨t, ht, hstep⟩
    · exact Or.inl (ih hgs (L + 1) _ H' av hl' hN' hnoG hH' hc' hc0' (hnew av (Finset.Subset.refl _) hin) o ho')
    · have htle : t ≤ DM := by rcases ht with h | h <;> omega
      by_cases hzg : z = M60
      · have hE : mkE z (tgd z t) = GoalE := by rw [hzg, tgd_goal htle, hGoalE_def]
        rw [hE] at hstep
        rcases hstep with ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
        · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, GoalE, hz, build_goal (Finset.mem_insert_self _ _)⟩)
        · exact Or.inr (Or.inr ⟨a, ha, GoalE, hz, build_goal (Finset.mem_insert_self _ _)⟩)
      · have hbE : bhv (mkE z (tgd z t)) = z := bhv_mkE _ _ hzlow
        have hdE : dpt (mkE z (tgd z t)) = t := by rw [dpt_mkE _ _ hzlow, tgd_ne hzg]
        have hnoG' : ∀ e ∈ insert (mkE z (tgd z t)) av, bhv e ≠ M60 := by
          intro e he; rcases Finset.mem_insert.mp he with rfl | he'
          · rw [hbE]; exact hzg
          · exact hnoG e he'
        have hinv' := hnew (insert (mkE z (tgd z t)) av) (Finset.subset_insert _ _)
          (Or.inr (Or.inr ⟨_, Finset.mem_insert_self _ _, hbE, by rw [hdE]; exact ht⟩))
        have hrest := ih hgs (L + 1) _ H' _ hl' hN' hnoG' hH' hc' hc0' hinv' o ho'
        rcases hstep with ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
        · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, _, hz, hrest⟩)
        · exact Or.inr (Or.inr ⟨a, ha, _, hz, hrest⟩)

def f (x : Fin 6 → Bool) : Bool := (9259542261992836096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def INP2P : List ℕ := [0x152a545555552a54a8aaaaaa54a951555554a952a2aaaaa952a545555552a54a8aaaaaa54a951555554a952a2aaaaa952a545555552a54a8aaaaaa54a951555554a952a2aaaaa952a545555552a54a8aaaaaa54a951555554a952a2aaaaa952a545555557fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000003fffffffffff800000000000fffffffffffe000000000003fffffffffff800000000000fffffffffffe000000000003fffffffffff800000000000, 0x264c996000664c9932c000cc9932658001993264cb00033264c996000664c9932c000cc9932658001993264cb00033264c996000664c9932c000cc9932658001993264cb00033264c996000664c9932c000cc9932658001993264cb00033264c996000667ffffffffffffffffffffffffffffffffffffffffffffff800000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x3870e186667870e1c30cccf0e1c3861999e1c3870c3333c3870e186667870e1c30cccf0e1c3861999e1c3870c3333c3870e186667870e1c30cccf0e1c3861999e1c3870c3333c3870e186667870e1c30cccf0e1c3861999e1c3870c3333c3870e18666787fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000fffffffffffffffffffffffc00000000000000000000000fffffffffffffffffffffffc00000000000000000000000, 0x3f80fe0787807f01fc0f0f00fe03f81e1e01fc07f03c3c03f80fe0787807f01fc0f0f00fe03f81e1e01fc07f03c3c03f80fe0787807f01fc0f0f00fe03f81e1e01fc07f03c3c03f80fe0787807f01fc0f0f00fe03f81e1e01fc07f03c3c03f80fe0787807fffffffffff000000000001fffffffffffc00000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffff, 0x3fff0007f8007ffe000ff000fffc001fe001fff8003fc003fff0007f8007ffe000ff000fffc001fe001fff8003fc003fff0007f8007ffe000ff000fffc001fe001fff8003fc003fff0007f8007ffe000ff000fffc001fe001fff8003fc003fff0007f8007ffffffffffffffffffffffe00000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000, 0x3ffffff800007ffffff00000ffffffe00001ffffffc00003ffffff800007ffffff00000ffffffe00001ffffffc00003ffffff800007ffffff00000ffffffe00001ffffffc00003ffffff800007ffffff00000ffffffe00001ffffffc00003ffffff800007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (10) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (10)) l) M60 &&
    (if NT && Nat.beq l.length 9 then disjPair l else true)
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 6 := by simp [X2P, oneRow]
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
lemma hINP2P_cov : (List.range 6).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
lemma hINP2P_bh : INP2P.all (fun x => Nat.beq (bhv x) x) = true := by decide +kernel
lemma hINP2P_dp : INP2P.all (fun x => Nat.beq (dpt x) 0) = true := by decide +kernel
lemma hINP2P_ng : INP2P.all (fun x => !Nat.beq (bhv x) M60) = true := by decide +kernel
lemma hGOAL_eq : enc (rows2P.map f) = M60 := by decide +kernel

def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => Bool.rec false (eqL s t) (Nat.beq a b)
  | _, _ => false

theorem eqL_eq : ∀ (a b : List ℕ), eqL a b = true → a = b
  | [], [] => fun _ => rfl
  | [], _ :: _ => fun h => by simp [eqL] at h
  | _ :: _, [] => fun h => by simp [eqL] at h
  | a :: s, b :: t => fun h => by
      simp only [eqL] at h
      cases hab : Nat.beq a b
      · rw [hab] at h; exact absurd h (by simp)
      · rw [hab] at h
        rw [Nat.beq_eq.mp hab, eqL_eq s t h]

def memL (c : List ℕ) : List (List ℕ) → Bool
  | [] => false
  | h :: t => orB (eqL c h) (memL c t)

theorem memL_mem (c : List ℕ) : ∀ l : List (List ℕ), memL c l = true → c ∈ l
  | [] => fun h => by simp [memL] at h
  | h :: t => fun hm => by
      simp only [memL, orB_eq, Bool.or_eq_true] at hm
      rcases hm with he | ht
      · rw [eqL_eq c h he]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (memL_mem c t ht)

def dedupGo : List (List ℕ) → List (List ℕ) → List (List ℕ)
  | [], acc => acc
  | c :: t, acc => Bool.rec (dedupGo t (c :: acc)) (dedupGo t acc) (memL c acc)

theorem dedupGo_sub : ∀ (l acc : List (List ℕ)) (x : List ℕ), x ∈ acc → x ∈ dedupGo l acc
  | [], acc, x, h => h
  | c :: t, acc, x, h => by
      simp only [dedupGo]
      cases hm : memL c acc
      · exact dedupGo_sub t (c :: acc) x (List.mem_cons_of_mem _ h)
      · exact dedupGo_sub t acc x h

theorem dedupGo_complete : ∀ (l acc : List (List ℕ)) (x : List ℕ), x ∈ l → x ∈ dedupGo l acc
  | [], acc, x, h => by simp at h
  | c :: t, acc, x, h => by
      simp only [dedupGo]
      rcases List.mem_cons.mp h with rfl | ht
      · cases hm : memL x acc
        · exact dedupGo_sub t (x :: acc) x List.mem_cons_self
        · exact dedupGo_sub t acc x (memL_mem x acc hm)
      · cases hm : memL c acc
        · exact dedupGo_complete t (c :: acc) x ht
        · exact dedupGo_complete t acc x ht

def ELEM : List ℕ := [3676025689652584775228147447793999496421338003853470557611844539192367882555669255946488884974793264016483673915150692582511637886167253846840969631836739881601872434091242352368069225943224073654139004270431876162512381417724635108943975735959349916986200730163304028559653113480900893893531298378328698705548224376993923256559223524640491577796126860284918826113623820574699581649395271432118121725365192876283270937537445633248875191142669353183584510506305609799180860484747264, 6651858055329583149780801283996787576364227303333292619609952693336361825864366366223714883001400045880526038352806746333433652427371052852200954420623754600892534700043120961056634438472636029156353394676174951852496735650997449290610082730631713635080155107342334808632212079375081343902327384613626803000874856398124264577995848630930564061758710281987632935715861329942777618667080841278326681455027934115818244713898668826031998436597867691671007502211050609599381587986743295, 9802736858210195651670319955560548532171395959296164823309152112077289998238093896587597115386567467002737548573295956531662046091709142648820409919603480405687021480210976010978537812710011116513022276452555920870985169797108174724826641403564412292133960874799310797072096015628011859028308755235286731949905564845647409922615893909506610413998863813834485356609965095043448351616665459677287140288213423955289516004552320611160469607318441851679323555813270625070323919803645952, 11029436682337803617391760934941342619813031700642109713190412539201321796821744972296885479347827832702579300861897268262470417838217592024397908141836668785517686682666098978893492435721272146737270612157708709547805578561730571927057923980496964382698832632708405923275590624435823413427938728442072231735633230925690829856672765123021553829317646238141294207982171697521649189389406742161564716287893469220520578488483215470395798589243251965895314449222771071781739856968810495, 11114925759133554845346230879053976719416090775942150036610301601212825260478338501433059752558734863787800112895271823224667116192669134352932400238073579771268410224055842108909952327913682244956767817988196922933475826936557409459301661030381860518752931003482227031804410922470449201342224644578840942130518187114537048655057734716873623911114785571793466426590454585395757868620389156518345934765635118180610972735790847468528218439867081852955130626135979549816914899856523264, 11115604036455885761975420870139453304014652182589892225729407234345807680707138104885152691241483495419667429350641818071852637930403706279262717538932160432378808361922264653163501304921072860050940572551855911968878820116923148268647249701388264788306222042268605357082808352777278885231693075045229240861070090319647884182788785150451733662393533771563884998656239686151797354169237221285210540779327539895843544227031920932174124447917800029751011034747333774973020232250032128, 920567937967201274644052572947877306225262983772603851691278910558806217181286310430524819823148954716733719748809646963048555461514602602122091304065463509245851896678648070469992988585385854023244994915826215416489840830689331465267532410552481183612045269968038933220486270859561424500870822960468520355823842792176041113553636979839763537482926879670253723657627937436742800778632839895433369237351789461599171579238571703406317980079207256762135744682782254782113654255638953736501285938426008205388904471536979934740362544987464280929451278710451449456711144826138203597938794905213043089175524913553002787760553951184898887905394750053259761995226713157066808095485429899853352301367248632513977927449488530197168590697838702215995300499897520366780429405183722168537396013296744665311073677899575535812444595895426233196798394299663983596598164069757736403524122372009664578391565892941492892905799529714291011439024345255433583640057725558194175, 7540382766049311179588392045162367511984817471042958962889384221292119498093763713531612691051284673052991966974986606415686927893796639602757358907209263649422363133923500138100711825000935975718988628341115379429459352209113915871766396385920127491537630479186340358593688965030027905805768582301538901899765279679420128832185383630569711148046543320738073950120602789337367328389865433677822671713634382928029640289321015286051648583934689895857573075324193608049128262563640453710806333235507543761632345824893177993214622748082434370526455518576479643883143245776511918425537547126987255345480739206937091150372065687745904591074179018262169616734905439797948758799350599098797957763934505792050887254786389684322679901991976057020148814578260709163179030150068162726703635718515184266285095183543499809192544235924270814228102376359587124937314596628556411632230513654661471614422115516666571619216993617650421057550798912141687512608577419278869856255, 957803116949791198464251419470318814475913568992272800045087167268508215391696015044498291799846085817809064953170461616182857978392810858122149955517983833958750365605799568272520231219110586182665478229773994066135988739122468204780861578551855901485405954736128792187742111272189188046540315457889316107064175359281687905259167904461955514371617400624419985582153192327171597741758838371494309386810310835051685360650919057488429774742569626171578552003657669675329794721513541247079603191265088642551615985708873796650342889467772142840366974022658104937710614071119151955911247533474467386906185213558579883359227350913062534328094135129678774994856418771915419915649136139384287055327886795093006800964794946097360786034423420735487805843044477825334504852640602575836973485461224446931878841099681710746986513052097204760782632239588105571152138568050686281829658870701985488155671303181259311191532079217507667711871588008963903165071391304207365570560, 14593312735134721969595306951385794596054777307186347272427241806492284636836893407641078841541276126751460762839824869426785592918336637825937051150233653262858340949470111164882653413979480357287474352108461592350775076992610020073446081046423438235769485465040117767218518357482874829330672979900975014012182966972114369173398556510936681310611041603350721536028546848817231529612675616441724337058142306631285022293948976830511371849240894401566884567177339491350996901641339510271986691068979338715508210645390579198424280603611416336999375670574084638263219217671934393726961307571840855405028022317241205156338140388634507665179349512474677575436871543909493329650482031056188497241466834756209034969281091462606127312289597383902375598736462121475644893889082252802039394749248272469875392836073967158347335193127747647673367052820341620953836004190469558517351443076395158890813190286553813902468263928875022376885727142183341178575936939687073751760895, 49617234135766047861495474403103813247291848044918228989447279486085674425138396281211163101874626554138808467671047089367907053170717646387501906510134937341970774604043613761234050202189842655132476509146282266210541655282862277478766587060960579630310771258674948540933783989708251399304356484404902239924632648866728132358265296734880350493457920941995882806106696453169244364299722952508592829881291112486006949951210667364680344514398183433015436512865751048528924721338331425623764825182240519634336263976794357614382604703248958520251408085626733854746385949665789258755117923660136095512291338087377796869672874757142608354549501634995269149891387593149173963696978100244998390026635473120788674136851256084328299067243637853320495001546619870093776403034433753136892715648924431610573884617963681124167953502055766619142987200861941685236018688290072247846374521534698371917106552693504552324500398751112761850271026888898513429809437645098034197954560, 82695408637952728564664465309628991280928094263725162704604800242173678561462609158243987853198038087634396025653034355311417624051280228845376280038890051170078738540192425766153638683155528237659857104196566719181040624721710414260909671703582337224767549873521371165114252211790968271739212533478111006194141127678442734581252492738158678797610744057269049434778994094620417399330848003056334071516373429611387706217953679984352521954933619210246714400611327728462382240327076285341477268177454112695505591615178066229352316070527517139754409307333750140513881283913624810089179427450964589773689149860706941763937588554906434096436460510336644974835756870233030799895470957970250840512506518808475784019130852948381536570819587347190468917605542153249072063854956863323033087564596016611043239482144398371197603492462645640134111516617097605996034446824635955563255186666605930298561135789991708374563462657991336363778958464739828398850024181777334068576255, 11115604118950083478410299537230160199725015870583542628568150429740941568920312579627791170456267571902511238169460165775959364980024085884469910487515975657812529800893054567959970826879833031490328152043248922523477355470978035711655558288843678773384609848867298469767766373075351662994587499017823799093149653103944975098730217070053810865726387410445583400402282335737196510065870502670862224721088347093740749835578339973963003148916228631734529923697020065817869727330992128, 11114925676639357128911352211963269823705727087948499633771558405817691372265164026690421273343950787304956304076453475520560389143048754747725207289489764545834688785085052194113482805954922073517380238496803912378877291582502522016293352442926446533674543196883533919119452902172376423579330220606246383898438624330239957739116302797271546707781931932911768024844411935810358712723755875132694250823874310982713767127244428426739339738868653250971611737186293258972065404775563264, 11115604114400771104342199610736187392976282578966245731352778562347827567732086046094189783734864038272942645771363565718747596944199432597418043229322015259351111339185106594717518463536519051447714866409532396206128171536011773536489658918211946384501610521297517599582934129308913825985604350636982187425939386427424848603990522434682738362544552908525978341282841632358885803971073855054904941664830856773567135860375128981944168147328306909142589513974777847603297150046306303, 11029436604392918275024982194344608530851401304265756207567041211199301909796797031087848386854447289849304084441175520615575458824421865706242582451446813958545383705403257037339475277105825955340496318300032225310556227142641946659215514763673282786503444153679493680775464847904188472674027452850319285170763934817913865435471027838790549129166627101179200865355569751314560739587570108391870315402390152342796986855140007420625754889832745086503735969995326999151462939172536320, 11115598901737995398792395834922225782854360599979230276683487945085896819579614236179939526527743158398188561466971265498074291255834034249561180560572937896945019001395546213872367846589449865554177343488686988103201896399202356402399948056764552103842541000808332796866351458474219813916159894604175588842897013934540033578819711663081770643881665298833667446294980149465049300405994478596851720370321799567257694988076582258311705963652851988523493284261968638631981078399680511, 11028763539733363063945595979073093556374761876605029473117226195328250237720469237550005705378819538092190852290197825989063242775052692127769127819337310659841077905326394873931076917045504526139861086657218644378079509099085624983959636954114272797609222635382300158213650088432052800854003478416737585023254404105687844932910788176813407096550766511101093188277646133452357757603801420083058930683206787833873856236197480680612311065457481830326951791096781982966673678425653248, 11115604102712829396632239549585422256970995297252807119590285673037018846346000710357445554349791459789642670468587050738427696232159927527433954265145365335637317074647103593462117933380321551054900900068909020675805226476427618298125935785163920588729704748882822247266402623032307283070025145255203280117598342957665223617921790300641888207870654432716362884970767875299586592016583805891599457340644525893021911914483425452058600620863332505371486394362788127887393056266125312, 9802736791953252017013501276114579579215052844633249929448273673386078832599231291115304252278259502632762307455350723865086987789952921400649173193390275502428512767486137070679921184250762425509061948935502812164058763437603704695347955319788756491710478168185093906888501745372983461189976685025312692693377312207630070487482888759316455868521743152682007470295436905895659113769318875070898223726896437958111148317100816091275993434372909376058848196197816272155951095787552768, 11115523371949904147190919965982225717262964022243142892117635995937933867093149739570426536427628705996742094283097438141840917778371260469199471417527695956187311687503368505053597402844470482318700607921323174050276210519395828042124368369826255638429317498305302335820955535331273487177709035698342839893254246323279685072424434765298097725884823489262564693978190876998180028796117342537432810027832651508038623699056777066409636777896751079752305655239335372270029530030145536, 9802139245393846349825630868632299534324522712995171967801817717352181391623282658450230331517673624793795567185470341614488244506007016532553338740149364220768120016763449614834892737779222879151089486519429669754184786214269756142003934064120017172457574379976235493055551402767187573192824364115784834187169505636904773505249193861082136599228825896365387089222228803441026191440937273658200265026015890627861865041286391013279051269288772624882148526709914802617209289630023680, 11105426236522745744752925569153668011087903294980776808792138331756351681524594945194111036269627113744570239626083084086502706259557484649409260386592492389807314796774165309211326513382607357391648353920945417558264515727694633635782782470591267773191567000469540558564578523031065911405042958514307255936162092262038372813554307256047562521874706985913679586076193354361863088997318207185926106786644769791569063483188465079364189250132414674947409307584492100431226308659249151, 9726747304025253524309155321348223140896524364957497727707426319522260113535243923690371558464768185960746609809110140707629757670369250023809057674847656801397393366102909680660703735048675905858644534689319212860526232631144113016101782913470108901641226507038176161783108117032769361051204525163051707749376703509299866965734351776480601721441803066062099978515943438203234452008753994652925749789462123384241031009847071002192078946429279142627228697451549596420837468113207296, 11115604036471997909966912057379119457705220612997703485573711676376158292794679740524750862819455132934605484782051743530388596275530585259654359568804930708790025885640813635568734990374580430396924827938475324666252765143359487113850962261659252173850182664887081664331379633640618352571099890362411388235724853730859356775452624100491968689811224106164376929620808390731953744160896049379149391132304241413596398451914160405101229632903385056422397298331388107167161076947091455, 6651858055313471001789310096757121422673658872925481359765648251306011213776824730584116711423428408365587982921396820874897694082244173871809312390750984324481317176324571978651400753019128458810369139289555539155122790624561110445406370170360726249536194484723858501383640798511741876562920569296444655626220092986912791985332009680890329034341019947387141004751292625362621228675422013184387831102051232598065390489016429353104893251612282664999621238626996277405240743289683968, 11115332228442735303810002492899516212302875097510986182467195720988993824199772064282979227889739162934651512588153655073355968817900774915156065257112908344732312265307908213646707291956601127756263747107229376039557805420073034551185013163907713487709451725374287836437521012861554168494414553859247828642525814190361454094154422278134820602120031377180641879942017825965331033340334916038084783029745264813872775713364589000348691453967363572010339641609987470623457889474314239, 6651451586020402691317029670151248083477442981764456473753058573560193262142932803373795407670395746733674638659924914484744799802139412289977289401584426027428632658791054856319879474429717146356857465557142498746414757167481824198726730597105860666123634385450274003999101988983976376750137475333219916488867229322299859138899161069669367370753464476600457482364298089373204453947135081758587833190917787482556441736324927294211525422497585972615798486737042688792838598368952320, 11081001966534616775819029567204348713148073971501406492051584665205817912886453272672754083601684618515805257186913939266898283882470048076012750229311148891532668929082073996345401511516406029390649832103155715545166304269099769673570533307906600381458540247910367915306692853035588303024475283951657527454905205045654551935679286463364257707467448225180158894157005273173301757567181943954655813031518260695010167093837566877203840117808817456518194993674285688816256829521657855, 6600292771132769991353532651733781483029185032473995840748780567331865709799658065847846278747543260067300082027790075329005786383118596800586112333149274494877552453627145943604725362677502146502974174730727945855136009943628251544097473403222077636320447492140372816601109850775316454305790829104041507281602882278160542498989327290587860183608908294948768249541027754291125050489305639485235584711403142641328656108544317419223956908032302201048126957759535992564864615433895935, 10853030653813250421051119818265133756345814749097232263854312163317446642141333561464628700179380286968434472879611768688753151989077234021146047868382445424730270751272733899459827420155289321225700719780145424991157329553883514221419236471212900540324906598926030328242163141602232872811058738740465979153157122807485935905213681792130538004450361192422384088943635102004381076886337089574761737429450471231129599433873756816773329182972843773315082037298381185590101423524151295, 5601564259726528380400001421292202352189808513532225179064792642096205181961126701346683298208587225914829114046490934176342546530002961479875316471844789581849285428981363072575344831027357824443674951348585447732324575894222109794017487662983225386889209383215615277462144953400860330119577401108447555797623298436285738595398060748306636471307212903399734203382191322981844893397409211380852084313790886839978161284577232620419138860943465770035249020725940049079604084266237952, 11115604091667636023994609300966045153974756479552937295146172927074216405197238074792514659776156068054214729973722169981468722052681898645818408629912855164053366967077490880509618051364538793189635317729799275200527206049877411698329922531945773928039914402297343504699248977862840863723527621497092585235433638901334779003198168641708331800627776653475672336143454244804957098209690302423346890713525568659924835986518664337428950516951698002720600092518938703522723944577630208, 3676025634440834513208959016967407646461233706890425488195078846463959158065569286039126916440120691381936373292070340672895553763889061480285278540856045149927313828936016125021952479499758140515444259092488512930863995484770371679261302905401840777252508370134565880943212488395338915401696751926465354331184675795307028436149840033383893439561883978373131488626409261921539837608942190293981771791167164112201979178050702227994049122108771380213995452734700681249477148157149184, 11115149201515574743363644573177604695371932743491425958588925324753242695497112786388411487502313023796234385882304410210239862470889617811489897094540242487423206457571501220289564619138152342734806152333665235734816117227444093952557781674812131024597178018084968257988557308894258564529817348490904330465527150829524847422212834717434037348961330193420123181031913505445850758178662700461719092854794733379942306924734217756871761375230761314436824299413805231877224501004468224, 3675802247270564877210733753670371520465496036304194635633220815651950447536894970991137150031215104008049400928118105596938891607946770388283472775370077165447076200575583240988456934718753975876100669924963563361172091126837950615687855091529079411141953715560562802375506727057091530705938594466265310370539260662006124489404123524080078139949582238658262071672164900524606692091121727488744963636205577676951936748594075344905332255778989891701890837228479927738871259336802304, 11057932104401127028802822932344289272445575255631855670850069388305434844892550178416171429317426827937582083411033683942426078292937944128986861725795923930039025512805708155777324802862245818848934008171831170000629193889110335390088181075652585699356324659071476216350286700872899238091896096486042644042439824490373512484407201206644529195449470942645458283549479983411433967127463754494888500493260463274396336542655452817125998701249570878018961412229007288787701082106101759, 3647530267589261363817085450391052843788794448863724599952187690088254834484864049827202935005194268781480891366014276902555977431446901742252016047877484737080533603951633175484236858802250401542475608256309415709688766090344871645913718640803728600328708703800233735484957037043825069229573930334358286398741630812311240628824787441017516211664302155780754750546315534684914803911338259098794337519998198822407512883365208286518675079136350441059937547500069392793219635347456000, 10677981698919072653892908996106410230027004405121694827672754552984710511040890005359996134491184058581904769714606882801405191439783710769004306090136628488489438006507061333114630220627518212010329219030032611501229322609939087183723053099337823095982494013140911984695678198813085188322399514893778415598378776948868355202015709460193686521860124798621175004797721216363520168819320610159389443292399892803284901983018428182662969867640744999875312236406109846927011369459908608, 2800780848943707773005558407248137798565729558027940553248242098284947369752873147174089865870176672437316452773839766312768492538092685726657073461303591798799455907795157030231976818025716978156832061692955185532268228604893722650047564040185939113137667591821702840936070930295827564599440538719837015057075012273772977977159407973953415469934865875498229177925867699254627764446740120950015818721178724028287884959071338061746374930820366204987595829913466387942493410828484608, 9627687881236688495701597490151076983765400040004679779308989705329973914704124231066552486143826088734034943636195571699979638008546635443520272381589642335580104467956062614496638476422689490824167629426805566320855790155460821930325293086223326987079391552542189296895225249759085872256051317913581213103600058050318815298281270280568823431215359305366284659447396354154140365712027008386589965219672881673375724673038802718094823919702240485754388975677504692079068775385661439, 700195863745479429307351241639710089020165267182083397912807527198755793715911391103651281832367221162974768631761867215965652304991671255521651670870852146914302666178300698928065187993170611986324769519801261694153326913261262469228765380367736564986964284963449540296639943096896365539807365078374288602823022724799372536273801875002232208339477836906267102382088796363336834604449104323854837960720245318725790978397311741186049708038296559100203037039851527319493673085829120, 9627687826019567517685245330244596415908439599572364289944122531924781652851510382612657793749829636927841624535978577970851567771226150083500700613984690845101806688227986726348777168161387700903478132453322398856749422547027778885574716068908822052164378984973959046862594197719077404651081166355990486271018275126027695328108769240498418829338837736831090466513996535194840681715996428908989914786572291033080162195776668779156242632566923955566559817724547271780341877592555520, 9627101034762504127336497142753067174103208177882918848991220591995281261033203268746638304262621824769758288150156186978026344062492560331947363292577195189988484368967579691379928043419027212090131033844512114871122137013532214372443350885956527234543165464138242689202641277974958259811528921496967266916634534517124652149671543501138871730994345206729130111848402420054906730395971131598426567574062674614592795735968874077089320767410583226175353246336333929475556132693999616, 9553055378602792408712351507205488907551749477919405089043201881911503101147716003480539079147732975157486227917194870617982207353184593616460642872274204021970975272986447967130570078040015479992505133015381788316915722355696465132737773788072002133906037585852394887717430366548987760387222761996061990250956448043180734070778285845543655947414733590410452221835123716444807809756039707936121672429063360360789937695170249453338518028839602044279585285401692712042781443123838975, 8402345108660126570352075162037020211184985330912127294763667247342501187266914900668476272108271890499635414392779374711206124028016036865894496894796839246429938184639391329533449532690089660422634539073465707650554250757038129639231349701233753433833876506158348265548287357915938871701043897086696447054042993293151694691348858769007105809397788750349021771360113040329015901588277653902529065529742765153348400312643869654251887941944412871863977425801486429069998782953816064, 92424283794709209877728003277219521011631279135182727552889628113168534986020538096671373747558888838802036534212917601595941352663504654062667647472379153345317632506505833209408740959141848475851506672268874447414890676050117094309873725734531296048613873516881449676593264450112884824626327853412094348868929772326518980696851530412116477633630424536265680451879960024924731375002825478998941681197957040392186511523089756196950204971236295353511620098761815953012779169541660079351236920076006846352543850551708386969970327262191608945738252519416924567420823036301692175042943221305883123790022898719296650859249994914971204192227126567693740857120156474071399524852961674517273177419620127860085837148172174680444594733966622675713761511810756076697234376956619879256570701582626113597437802864056040720357456553144866338162738052924075226661813861211072971151698540068357203797224571980633615947539785764065649620708513703797285763115055592407689462808575, 11115604080627181518413299989770099272652214259031835488303326193473281791133046508533347933313688804999650923429271973182902676798241187111376875356407630367884480837072157280029245723893905320720247457563224651106829757689926128288299707090572035321921877180011416617205204532947297817123914455185211933698755612206125709520668950685111440888681042747943567706862899976988977441273647382750786132410959834437084380614673293326525204265659321956986053304292444483544082585896353792, 2800780804772412016567679287617491829928167481585997290674323139157473259326964743525894623797971362857332958695209611201718453670255204894542915643828121863293783432645264403366232399052884517487525176681586446394317291031890742630395106651002168579522012454078891580813674750125808632707219158579854322219389490387295152639279242439293708243647356899118546469719207408417447677342329959484440227089546429487047048571429965667395295113078844277752553560368355679371431057182162944, 11115095369966503404821455539579527787577369672963881333430978806419584761931020572937898749091737258213070195214194471680615964913923128238225375255956571438287650069470344227536845271310284824441284764068700047224099324896138283705193187956546615784945549295414028096197548138844692987335326775807783385445953059711392085576018713070607953798551565214884212761968004048577524987264438477850246838705023117653694415503782734398399223369743273826473653636381186777652663354656817152, 2800611238110759213530333746722586730404450661006209256427564893078187868300191075669250869337174278012046370454917117856819643816838691841364098443420600131780216062380654911605083874629114398672315115612452061241644730645312848404156037114021183846945049299889901776542933713921583778606338407490894571741640139676917941056198429620219085582498086232407482842548318236072860645802690799618114914781790724555204442191079451131875370000944174231469072819668259160106744956028190720, 11051146849233950088635304300860507227200971700262733656808457760517388787614088102048115024134850000852969989638247509375910039723428937342528865866588783836650137864218415699129758195393136217270711117239947477161904605030003728871829196757897078549546195604510028203055026189289861943715628139013564643051470963998079875798966327886984755509032961628543624459217572178118896903014040108315745108259138403436251857722616876618018192559829924761128214426403556299163268250995785727, 2779070682047561301762015041328973191177789558407316609630196876968880378960530017422860321083154504286925763997489525199328870652881340408526115736551476747667004726242840309995711058353852907623391556610716417918169202136620565705276291262785824946290304620020080561156635365441789034311751128148344603741237279201383932034865845209990213790219550485095898926690467218657380050822106754795835426749933789812556605724937676914123980960233693409754695852732681160560965016801509376, 9452638904263181339732875024741605435359404120713194735308827298582657831170154565545507856901084710465332338699095186868297229925384128238220134843575804265473187455701149218014739140135367865135312982401055211770726410513813469135823944768882241682024822230285067796718354483890159885483793880591875694257294551254990220673946646651631033399849286128936920503693783047289948626857949283800003662670979812429188483741965305859864747517598814793499735907286596989589776286674321407, 10109583053484666503319939570552740648038437549367493038651364447084947852296891970492007852510152427551325777904915040079610340637893038351542134218803152137128773273872116362985142177872473968074925614038553742077702804833702001935411066193000468878969852849928525780749023017974042741588123800655317416907021881208609953252946131844290028548941609947945981907456756255871678428338837505226845714917645931004701027913625849819419103158867424837920007952098712140906496, 11115148373325104211906855298508433280949278497509445864533641896741508346891900029860689455148720048235432474684855079690819813861604780271632493644647965386059635447550270472681430758850715489466751808146909423115348612033333372938020295780916269764876533244755240478522620331849057572895212813421520639342325451458068981218432642667955421039810904296121531718034597498540894997036390400103744645807396014676839202554151606012533069600938664042303087727317571386377182503612973056, 9748457470921399995552698687267387748284464364578121671325471540838327104327587053441601103251790354111137298585460381821069379555580595341940015399599771852529844547655226400896969494720539976392085039771557980474625259099417269960873055690870223068488589478839798441562543681886807891338893935734544119065214436581688912908027914540443803401157118456464430229751343918800482165633387360807106141760707057599972310243980732149814472917015951937860128674632334823802365862140182528, 11057931276210656497346033657675117858022921009649875576794785960293700496287337421888449396963833852376780172213584353423006029683653106589129458275903646828675454502784477408169190942574808965580879663985075357381161688694999614375550695181756724439635679885741748436884349723827698246457291561416658952919238125118917646280627009157165912886299045045346866820552163976506478205985191454136914053445861744571293232172072841072787306926957473605885224840132773443287659084714606591, 9802308856226794909300855529157850602485801610016903264622494922558940893075964729955069328050676019219065649504392990070437093227261010417846313758032355887787359862177951733461785681175825458635606432599932794044808284173850630387895460990284772438650192671908036557448688619141431359185926495344727277502604378233759810426210172214816466486665605539456133424599778266622793310084986594990101168965403890100945307809278277943150056199164964598400671536955122030452957744430317568, 82695409251664687209465315072330706579512965080567151886340701369692952267333420612434861473547917969733699170142180854517848932750317203188444681453617587213721078037427023551919018996484187294583759786359896663065184235714937634720463981881937277593088338948218217810473541025448482178113495534058659646506488255293656731119303908974553245971788075318360087189472354740760217104893416000197628821660787058658219588214760954940405813366834497402964640836760104145157504643485641015517350927931025349611075678071495882418697148504780122054050262139513847409972766843482571354283830375032798337775485229476276896175424549921709468523982220317013426278416793031924085038777794211467338389600691433545757382933672008210606990469324861217250486020491508855021352708594651546109698799325681101560416321569254035680660706858537007925240913625636131346791283237598425037684804076612851850652594268052933444663377252001392149141445806033139656055676895061353775660793855, 9802736836124547773451380395745225547852614921075193192022192632513552943025139694763499494350464812212745801533980878976137026657790402232763331010865745437934185242636029697545665603223594886178368833946871551302009701010606684715000412708972527025326133305927905167010897925543002393082198065165295385531062834094107895825363054293976163094809252129061690178502097196732839200873729036536473815358528732499351984704742188485627073252114431303293890465742926980727013449433874432, 10853030587555359012983036951334478559054732314998563766473180522153861911085556742131183003448838696862286404971583599230499507902313549303540008669823783446388749243035039136666785280787010773142564847828585292007914808781059259553987390825068363128987073267451903067043947031296419800423349797041245931227531534697244321443727605872224678103619175647787509492984079130100569706089253552042348077368841319508297065045045699963994498245208821899012578467037430274409606404957536256, 10852368443186541511612530290235128179084118973273770358394405913177475064593219416877671711676157163751744194342300591269974265527397450052023437066715326225098956752362037223727505286373388744365330138975820590608881853135451096804960786263136625611881317629725237826025045735282105231270281480650614591224715730434866866621691259176958722035889211535397335772643148161354253047628781033484851697367476503717297194378474603616496976615318961265400360002903456528706505745591435264, 10768898794204111943996555213727241269795869370084970755194075882785186278240453091982136760372275016497688728024024363127999092362440607413375285937976489616378059542991406408598291950208281507938061509646802572732389813148559100102011910292399804231096049250929734012177073998710151012431966083691587655488002847726512130514238666226616130595403189022722077385074375265921683596586176402142524920683079887596308189633899455052003963303067612532111140683921005014797488115792478207, 3500976712679077619259424982384527948015342084561985513611682132445051799021699590425444255732051885747781068978050307750829229803004746641540832093822901811494955421836328955886169889655902447965284357244681521612383001776077282314442627418618264611931631407906182528382782347611974907121273861056623179859242717581665328632224599895702701546430053683855554670360010513710507842795317546845531819176672123632096030006463948775018798789039243660928931442115397907309888371773407232, 11115328584447630693377439516994271732018045562944437128208760483151630989236946963933264076408521103840291251136469735344003643857385833687494535490580943169162513217797290210584874801234565827632782647049822234373564635969816099007763308724821890306389176383039422426116921729498245784663112544647604399853636195559242995416201353218786170347936177523770673739519047062939131438308026046186269774732818805207543021462678814371983967261222153254489850803015895164380262698267443199, 11080998322539512165386466591299104232863244436934857437793149427368455077923628172323038932120466559421444995735230019537545958921955106848351220462779183715962869881571455993283569020794370729267168732045748573879173134818842834130148828868820777200138264905575502504986093569672279919193173274740014098666015586414536093257726217404015607453283594371770190753734034510147102162534873074102840804734591801088680412843151792248839115925063607138997706155080193382573061638314786815, 11115332228426623155818511305659850058612306667103174922622891278958643212112230428643381056311767525419713457156743729614820010472773895934764423227240138068321094741589359231241473606503093557410279491720609963342183860393636695705981300603636726102165491102755811529188949731998214701155007738542065681267871111162548778646152219192967881387004595713319676612024303140685978573335274362325779310704371405836400584982482841356621124136668309602284235410494805055168800156100329472, 11081001966518504627827538379964682559457505541093595232207280223175467300798911637033155912023712981000867201755504013808362325537343169095621108199438378615121451405363525013940167826062898459044665576716536302847792359242663430828366820747635612995914579625291891608058121572172248835685068468634475380080250502017841876487677083378197318492352012561319193626239290433979862592896186967277349949520152975624806451107304773345092879388994189055286817826539847141954307753261400063, 11114925676639357128911352211963269823705727087948499633771558405817691372265164026690421273343950787304956304076453475520560389143048754747725207289489764545834688785085052194113482805954922073517380238496803912378877291582502522016293352442926446533674543196883533919119452902172376423579330220606246383898438684713638754883777938662144842520084186603651294687891265955111162642710354149514327628851477153522994430621244920255938877606555184307916893769655165175711548516098637824, 11029436604392918275024982194344608530851401304265756207567041211199301909796797031087848386854447289849304084441175520615575458824421865706242582451446813958545383705403257037339475277105825955340496318300032225310556227142641946659215514763673282786503444153679493680775464847904188472674027452850319285170763995201312662580132663703663844941468881771918727528402423616701277964908233959808503302244001568790346125093489453361441899346003701711943745066444942784483654707609337855, 9802736791968416391593728275869559488570881955605307585772324912944055879269858712893749590233997514411527536096677712531944360350072336911606012750917588703756717495691830230590729358795240138775870659887615200585116594050720258902598508317690862266340088165943659843122451186185538253980006628853248831398934740146617268053793656939640985540585368603800102691614977827719793370811240750238812330580580973750209835840606503231308743854540005004048206249136374046083969745934090240, 3676025634451575945203286475127185082254945993828966328091281807817526232790597043132192364158768449725228410246343624311919525993973647467213039894104558667534792178081715446625441603135429854079433762683568121395779958835727930909397111278915832367615148785213550085775593342304231893627967962137920119247621204863914275879050561434610322003337295626350216564144792706195556287645023520048456921645241303753740562685157551167237399088992937849667141616137402521694594807388700672, 11115519396681138719939012446835142656101710974445811409624429260155540133800010773572696794997596458641188606459321617649196802134162286810754453530626705473626785024018540396266979397098206726432465888681232438740005677427014029794096095072832438915659052579598306803086306367951977650564143509469534441409457700399383776089389149420314804737250996091278164858398494358836417609209675055571941465876908862805631447252964624896316554214091335716418455938433238861713005587720044544, 3669240434485407835060628816310217451176734448484348543570232911404321825277207179578432479792216436931871580142364518015995599316658247060382973772629599788212984785503949895720502618474114472075916113338548183323787792558618028590684991418203842767176071675601856015264392601897863599517263340905850697714579363884700286571118350204980717891379617546183085001781716015282162517535971625252974729491243133038138792117498869434141069049723023236292837524680854620174748029374431232, 11105422261253980317501018050006584949926650247183445326298931595973957948231455979196381294839594866389016751802307263593858590615348510990964242499691501907246788133289337200424708507636343601505413634680854682247993982635312835387754509173597451050421302081762545025829929355651770074791477432285498857452365546338142463830519021911064269533240879587929279750496496836200100669410875920220434762635720981089161887037096312909271106686326999311613559590778395589874202366349148159, 3675971858103513436685958414195922588626774933325925932453898020858709948989577042495976146564217498433319483247040754052887740329200764273576447793253068832466316045990085359615349878115356555360617616005466687651795589086418824861579382017693834677334572007492363866768643943431335316699040725695207753685974133258861161410365101877814408027386361881749008407049714363706373810735171048820645867575593577150035379516585962274776337185655181865220413847473687155574619714137096192, 14593313471620677565459484996634944380936622366574770642145460120305901166069709723605469252265877848478915180548668359303444485905086257493346692339289187311735222481366420647877338319680301140088753608894226325352180611200140729371262077886965954586850004271430055344509593314384432351684954522072522016606370309942636004809626919924201084907373145227407891149831838310523098962047267289755700973664049829125958843955738827083210051547645209761314938416573498271471804815832612827341754202051704689326818400859040489714685783076036566387237484864839999232719672466071279188783573551014327317081289522019946382583020239269636557351944025451283651696863794087036608907022828165007403449209064122484096297550595705599913959419202068219262487645314239127627672222196927350914617080347718912558386481668086689808343856982099060866361939966512466362150858577874997032029573924640641302738888623816493727046108837746228393902133124803998283461267603270385726050533375, 3676025678612130269646838136598053615098795783332368750768997805591433268491477689687322158512326000961919867370700495783945592631726542312399436358331515085432986304085908751887696898472590601184751144103857252068814933057773351698913760294585611310868163507877377141065608668565357847293918132066448047168870197681784853774030005568043600665849392954752814196833069552758719924713352351759557363422799458653442815565692074622345128939850293307449037722279811389820539501803470848, 57996059271395591534490374736651060292890973965446819699704220676597450958464299745375422237316724047845734175443996740354565490454445557375865630824826671404016400154658835124955298411790660068468444304100058731181164951728687314596055438391336658786156843215478382160251829188153377023034393469124417191431335695186174890240605198611715195727883908060507575095537444202201050435368551347487088553460000105729813104551965483038378824107096610665861704698029027106828788202196911394408183757882049470037346954431215121427993518990785129055788119071216730752465168293312706418161171899194108666204518219662902658631776884968896647917277976018179302735798483455722638324488975735964858113631031722871231219996505254444511008843988187839950271324984112395950282866416534409899734428288442704062344643767994795376941298134237758605971024696036069088232205774711290841073970841304187586278528422393386085067814825089275338215280361547424345570155425768186839040, 11115604119253370970014839532329758386841598090024695755049175220900482502332861015196697929571027807477815810995999939113106816182412396103606701638062239684376624365006917766176134317769387296826502371085496690944633967733309119856666618246885794265976809804038617194446755189326447518795186375576546573204297004215712983531712863379078549032605176377240223737676911705701478110161127984314259350845772751375570222416881818039857557716588599524210480039089703478002237088626376703, 11115598818940510190752977172731920700027414692544426747363719958531221997953891325868394288198198846340040179821613144456820113003825344425217196461442858644947202998310893100859734833741135428778615544955046209127446748782816384814380579511267022626171953239038320959502404621925051180352666594072858256499670100038474934229895633434454955273670022693157328707274308129915368544414103715567802910303876588087531016798226685150628272694982052494064024279919598935602764222023335936, 11115602877006760826044303354069308844015613647776561759176694680868290552872753202177669267957775405753742049290747085990718406900043007908006198447473928379505545664880374322658985852335713621440412062728777723413472429491584154650428221353758368826612805919515328329601000625853515650529725420832983987326693559858435942561854997008065063632515492696818067281874676667626811719992436765562343064521245588269664871434168734428404788527458267351857343001068065149189005020709781503, 9802732882941430224418412436413465471010142911498833340815945376294896264944954930589867373956535219647184060749520136039017930447500168990375392032702489923126494816726147902191919806963747360626787557212465185560714636704726376476798368106570595569363695956092315264337446848248716022414743229006478333466109018921751500939580608564523317425365036415850085521030268576881685932030223172711795796137289635252882339558460168441067387043513026488345473839007174114513299977493544960, 11115602545733100009224958810827470263139190134545779330941923182923259654542439336529654678008961217492548822918655185227426616216348975477222710327104903072514818048906164216934200337311485165677658443546094129769195065849459291945821652495850375285162816343143198207186950741837528197747461903815819017631786632565658492256772780722430420898065519152243635586717950912491248895438303348448666728667248259173587449238762356886676430156398062306043982122856060944875176269606551551, 6651854411334478539348238308091543096079397768766743565351517455498998990901541265873999731520181986786165776901122826604081327466856111624539424654091789425322735652532502957994801947750600729032872294618767810186503566200740513747188378291545890453759879765007469398311612796011772960071025375401983374211985237767005805900042779571581913807574856428577664795292890566916578023634771971426511673158101474509488490463212894197667274243852657374150518663616958303356186396779872255, 11115599729928465930249185109591397197277014845961210370738771373097631168184826992707661558881336133958990472664420596017494339865118871789418584010465214998308590011416776961480501706876886718822231687675442800722669401593313077416937433950660413363563185774138060576332288435519420805550764429673559279966098713305995899782599903712560386953032091196132258909292296156370005061548266778954826167417720518270360799358659194002650397737944949260657229856358202484132023075791175679, 3676024861462114243771358173124828081998683757871490463556561111180633533950456499418766852621200288455681762717701362063091589276882416306983566181944462780238301424070011604759935365655787220386084660083676063543044876223613914094406489842063488657265555956833576249093716136435699902258926763308945007582346525005538057052779031475161875268645700962986327363116307813669743820507122971074143674677966474173180166566954833888910183416850572081049847938410071764299138863093252096, 11115598901434707907187855839822627595737778380538077150202463153926355886167065800611032767412982922822883988640431492160926840053445724030424389410026673870380924437281683015656204355699895600218003124446439219682045284136871272257388888098722436611250341045637014072187362642223123958115561018045452814731749662822772025145837065354057032477002876332039027109020350779500767700310736996953454594245637395285428222406773104192417151395980481096047543168869285226447613717104295936, 9802736854309160290906924268591966850384357161734332733946970735787694742219189644082533926272963936915382480591928121982602955000989502455173433745702159364006355149296410623923134911143119378626481384021643999553858244572874604909621882693247701768666788951408223700888602366598291413793105705498715049945272761170531401453376605759675915742520440728438424018415044669963789565725481679074091222094144416690442683349732919655847594678608090347151640367385040867048499181250412544, 3676025686404091408120144844031897039102320637807994491943993065131972416082201246845151644769041053284119850905884839104158859773086212359055495667782615034575515813777910752724630585243388934779960454997606169089030229764162788524489575716617628508049434022820507375943296339416428875904304268987633985374430893328291270431409160324070835118492848161257950838586148149308815425964257541539685323129772587506841620181184462997583540041364709252929560544715121061422550664624472064, 11115598896885395533119755913328654788989045088920780252987091286533241884978839267077431380691579389193315396242334892103715072017621070743372522151832713471919505975573735042413751992356581620175389838812722693364696100201905010082222988728090704222367341718067233202002530398456686121106577869664611203064539396146251898651097370718685959973821041830119422049900910076122456994215940349337497311189379904965254608431569893200398316394392559373455602759147043008233041139819610111, 9802736857948610190161404209787145095783343795028170251719268229702185943169770870909415035650086763819037354510405402028372369429649225084814927552257327682775489918662769002517096801817770562660572012528617220607737591720847614649754602189753087679773188413464048397036468161611441683400292224203388339279040974511747502649168361467972773745065908329974108065710597263449255471534505881759857119005673125262211595903178070725382573254221734142705001245403238547247774368209567744, 3676025689436966324165544795027878910268142832219525756754240976727381750207685602534219235916643409037165579171282572475633371796969314550423407173245255300216461454916542734886265494138931588141702645420083853300596352387473629974600175297038783433971433574533694622733184501927387433910293034574861726485904404445971354761235623414318216787280737829204354211332442002865718131581673155576265477371097374207170130274267004082372295279115105246446100024307091494880799532267864064, 82695408637952728564664465309628991280928094263725162704604800242173678561462609158243987853198038087634396025653034355311417624051280228845376280038890051170078738540192425766153638683155528237659857104196566719181040624721710414260909671703582337224767549873521371165114252211790968271739212533478111006194141127678442734581252492738158678797610744057269049434778994094620417399330848003056334071516373429611387706217953679984352521954933619210246714400611327728462382240327076285341477240571578981685911376201882141249300167589004982431371562943129387895463896330232640542752893110177314278233513195052664880624841405277060888606089094673057342397222643197174657578162504388622878251540824902984282817541999138107045121292065017480344288903236468345028759521073967617405759861632923829429299140338095559853749009663571394768439807925859111175395216951113048997799881155372305391334054698304366864409225695968498067187494649488278281033045988380461122055045120, 82695408637952728564664465309628991280928094263725162704604800242173678561462609158243987853198038087634396025653034355311417624051280228845376280038890051170078738540192425766153638683155528237659857104196566719181040624721710414260909671703582337224767549873521371165114252211790968271739212533478111006194141127678442734581252492738158678797610744057269049434778994094620417399330848003056334071516373429611387706217953679984352521954933619210246714400611327728462382240327076288142258117121161885701063998863315864795081874098468070387996507592281119893387028458003490680265851864767417363613455462629199479856623315211979895400028259309792552769992787102209848825612449114802312533467692051076704388912853502995945576756758700484858060739308383089320002359682521462763571807401611073686055513255122375530605577445878115574999987014846275531863733701452400402303376136682424651477285164077876667445901524404366267184145163452335658312316412124270744897060863, 82695408637952728564664465309628991280928094263725162704604800242173678561462609158243987853198038087634396025653034355311417624051280228845376280038890051170078738540192425766153638683155528237659857104196566719181040624721710414260909671703582337224767549873521371165114252211790968271739212533478111006194141127678442734581252492738158678797610744057269049434778994094620417399330848003056334071516373429611387706217953679984352521954933619210246714400611327728462382240327076284903854847823015611584211071342247217301548093157762514957953188853623493739115826897714115257780883637867354019118226014989134267726653528462958348829862419109128381826793095802186826841141923209316779551774161203686399377603674623500175688684114185422923899746804948341457980471318292216277653258318754192374437187871671758671289828148926116000787953071361779829662188509676119607430188891414857970208378841664432860908989541202517417876541646642990424920217131784748546937323520, 14593312735134721969595306951385794596054777307186347272427241806492284636836893407641078841541276126751460762839824869426785592918336637825937051150233653262858340949470111164882653413979480357287474352108461592350775076992610020073446081046423438235769485465040117767218518357482874829330672979900975014012182966972114369173398556510936681310611041603350721536028546848817231529612675616441724337058142306631285022293948976830511371849240894401566884567177339491350996901641339510271986674508297580343544243851471757214610949821958706072729275269172163541975869828921844700026066725726131038729732824468173323495270838726334597407342155259145482567436470823351002123700273326974398247379530694210036495042355976417282965251681688206846542169846130880408977520574512353382289926928270967452835350022469743364520400297792904018856842702752904017666649003108376407647480880034661247045263985898004897901891611869031857112235920816608095656621325503039973426724864, 14593312735134721969595306951385794596054777307186347272427241806492284636836893407641078841541276126751460762839824869426785592918336637825937051150233653262858340949470111164882653413979480357287474352108461592350775076992610020073446081046423438235769485465040117767218518357482874829330672979900975014012182966972114369173398556510936681310611041603350721536028546848817231529612675616441724337058142306631285022293948976830511371849240894401566884567177339491350996901641339513072767540012687111721066617893528377764153838631551969585241473955521454391136366391761800263903633744888293629244794335085733743249023867045707968968771148311930585370593901775886311355367460187888250190196652367024437639863003741510170167498228710521569967420439303057546575189716646852242578114586263329544887666609051944317755309146543217582539242551049519546821535258818234005257472393092213880069537218574438772973806325675249953197251932129779171092042324882180484580245503, 14593312735134721969595306951385794596054777307186347272427241806492284636836893407641078841541276126751460762839824869426785592918336637825937051150233653262858340949470111164882653413979480357287474352108461592350775076992610020073446081046423438235769485465040117767218518357482874829330672979900975014012182966972114369173398556510936681310611041603350721536028546848817231529612675616441724337058142306631285022293948976830511371849240894401566884567177339491350996901641339509834364270714540837604213690372459730270620057690846414155198155216863828236865164831472424841418665517988230284749564887445668531119054080296686422398605308111266414427394210475863289370896934282402717208503121519634132628553824862014400279425584195459635806427935868309684553301352417605756659565503406448233269341225601327458439559849591218008327208607565023844619990067041953210384285147824647198800630896160994966436894342473401103889648415320433937699943044542658286620508160, 957803116949791198464251419470318814475913568992272800045087167268508215391696015044498291799846085817809064953170461616182857978392810858122149955517983833958750365605799568272520231219110586182665478229773994066135988739122468204780861578551855901485405954736128792187742111272189188046540315457889316107064175359281687905259167904461955514371617400624419985582153192327171597741758838371494309386810310835051685360650919057488429774742569626171578552003657669675329794721513552275843142924628152588147595058802430171412219494497245260066562302272895825406948164076824530775449339724326757584732174276801354936051355120040881871638753976207584101389730349848832465420175276000470944273972264874602105886589778905734314900307221029958123188143202691475422936905441456579315390223046247701335984528944614621535163326459193755527293733332776383217285590925808290083249741929632668694943505177037495508672212691528573125193701914960754999947054357977885791223808, 957803116949791198464251419470318814475913568992272800045087167268508215391696015044498291799846085817809064953170461616182857978392810858122149955517983833958750365605799568272520231219110586182665478229773994066135988739122468204780861578551855901485405954736128792187742111272189188046540315457889316107064175359281687905259167904461955514371617400624419985582153192327171597741758838371494309386810310835051685360650919057488429774742569626171578552003657669675329794721513541247074385655749332430743934528593577696202314834238218971772538621498710242263887047815001636206715274233655649095825747011085721896398647815839447704063461189502410515437076108463337423093754931334037456971359173645590389648777784174786470326058029356515906302463262836707502573450601549290836854636792644728562812902305418814841414057599689586955124399476711826496239302948665924822631801081231103319880141150415416903771686272479685192581548414440608280390970699245129174089728, 7540382766049311179588392045162367511984817471042958962889384221292119498093763713531612691051284673052991966974986606415686927893796639602757358907209263649422363133923500138100711825000935975718988628341115379429459352209113915871766396385920127491537630479186340358593688965030027905805768582301538901899765279679420128832185383630569711148046543320738073950120602789337367328389865433677822671713634382928029640289321015286051648583934689895857573075324193608049128262563651482474346066598571489357611418918449552755091227777555551596721783768814200113120693251481890737963629737979277453171469802449712143842499834815565241901734020096167496011608836516714994263325490460185455176408312585301149972879770349321276794174789585279655531114736474359251611082950922166205120373303538438670390783028476410597369357643020821580739203469547864771070766954386160213052313572585344678402255989372902769099897605928715878539381125863932784294591544092957295509503, 7540382766049311179588392045162367511984817471042958962889384221292119498093763713531612691051284673052991966974986606415686927893796639602757358907209263649422363133923500138100711825000935975718988628341115379429459352209113915871766396385920127491537630479186340358593688965030027905805768582301538901899765279679420128832185383630569711148046543320738073950120602789337367328389865433677822671713634382928029640289321015286051648583934689895857573075324193608049128262563640453705588797719751331953950888709597077545186567518529263302698102994628616970059576989658996169229564247308168964265042536734079104189792530614131074326441233390993910058954595131219951936905145793751967873795221356289433735067775618373432219925597911837438645434796619591331247628111014877726584787049935465897219156389280603903620088783516653008569869613483308050024478977243794952434372724183779303338891962750824164199371186879827945927227625343786064738507885360200678375423, 920567937967201274644052572947877306225262983772603851691278910558806217181286310430524819823148954716733719748809646963048555461514602602122091304065463509245851896678648070469992988585385854023244994915826215416489840830689331465267532410552481183612045269968038933220486270859561424500870822960468520355823842792176041113553636979839763537482926879670253723657627937436742800778632839895433369237351789461599171579238571703406317980079207256762135744682782254782113654265441690528454537955439509481503484050752032779373612474435737954315530111309682740572015397104397706230701102360563766954262512703505924188409727144575174390333907517539396832675147897407829233604547378835356164465426012070117682622797443849985925082408316870401089207388399265739763890595160407193850088706674056872941144165382464295128900464417169385878805864595100889492257277839076611474422346098906102536502714210042308984181792964087200387497872541453249855796008821345746943, 920567937967201274644052572947877306225262983772603851691278910558806217181286310430524819823148954716733719748809646963048555461514602602122091304065463509245851896678648070469992988585385854023244994915826215416489840830689331465267532410552481183612045269968038933220486270859561424500870822960468520355823842792176041113553636979839763537482926879670253723657627937436742800778632839895433369237351789461599171579238571703406317980079207256762135744682782254782113654259314979370942120451634967222356312117998213641630788033182543127393410436776020735495838061266258894979875168197283383762071078677442064268045832492040944037832708578989275887017179192656824948610929688992341865232231244117284349606710791435599009367950347072350561181443110008762119344806880474095002750344481420460618102114049415569196338035457310211569929882926073245518138001678699926697505894163176828690593545070992195120899848651823062391653019797990134264889534873715343359, 920567937967201274644052572947877306225262983772603851691278910558806217181286310430524819823148954716733719748809646963048555461514602602122091304065463509245851896678648070469992988585385854023244994915826215416489840830689331465267532410552481183612045269968038933220486270859561424500870822960468520355823842792176041113553636979839763537482926879670253723657627937436742800778632839895433369237351789461599171579238571703406317980079207256762135744682782254782113654258439734541273697954993687493006396301465147416326359835661787420086924538037416192982605768624109566455271753600422654290893978583808207682303469595013020751199178182698524165361459112209951325583010606581439798695684539664404720557844595181199337170219851156294886881313572270492589062112402880748391718232686235052606226317178817975106152839542783132315344864018871392014045841412087695887964349461556094065438614464371458560301094642793135289191577905623789263011488782740357119, 920567937967201274644052572947877306225262983772603851691278910558806217181286310430524819823148954716733719748809646963048555461514602602122091304065463509245851896678648070469992988585385854023244994915826215416489840830689331465267532410552481183612045269968038933220486270859561424500870822960468520355823842792176041113553636979839763537482926879670253723657627937436742800778632839895433369237351789461599171579238571703406317980079207256762135744682782254782113654258439734524713016196621723526212477479481334085544707125397517319685522616941128843593855678930408671873426043783747359093044910702147140380641169684755183556945848987690523764640900621004001116878928816331577862555138367124477795442799272019138729261042795322865996550072505603119274492212983131280570740927669195009792622093384991040210817995913966607965277426415584205012963748261217825324922615549710544861050065548370881908241251477528485482866002660101834651574841682415321088, 920567937967201274644052572947877306225262983772603851691278910558806217181286310430524819823148954716733719748809646963048555461514602602122091304065463509245851896678648070469992988585385854023244994915826215416489840830689331465267532410552481183612045269968038933220486270859561424500870822960468520355823842792176041113553636979839763537482926879670253723657627937436742800778632839895433369237351789461599171579238571703406317980079207256762135744682782254782113654258439734513667822823984093277593100376485095267844837300953404573722720175792366208028924784356773280137998103288882478336085936522669111499025624049522673385361898880120911051688400738988218359013663233992468117079860346697927588843003258765920582600353004976280517807505351957949808072866485607522460046045504490953462177478661369381277261588671088828724586877588270574518334254454324321856670048922591587627952989620406120793611601373616850980215116358257985227210172570726825984, 920567937967201274644052572947877306225262983772603851691278910558806217181286310430524819823148954716733719748809646963048555461514602602122091304065463509245851896678648070469992988585385854023244994915826215416489840830689331465267532410552481183612045269968038933220486270859561424500870822960468520355823842792176041113553636979839763537482926879670253723657627937436742800778632839895433369237351789461599171579238571703406317980079207256762135744682782254782113654266754552555441796129178985378120825171564394627284789292351184239460673276664342775325105433024337049937978974726826187545995637917378347212977750412627757532852597748364152862854961546898202236874100974854899561428813997415330362741830068041464191216869791941254316260002302142291831609757850316241395652512966844703786007907795208970267399869565448926354127101573972113511966708483861451971327032675886252665922582691168178043534072224696343505503048625175032519242821947581530111, 920567937967201274644052572947877306225262983772603851691278910558806217181286310430524819823148954716733719748809646963048555461514602602122091304065463509245851896678648070469992988585385854023244994915826215416489840830689331465267532410552481183612045269968038933220486270859561424500870822960468520355823842792176041113553636979839763537482926879670253723657627937436742800778632839895433369237351789461599171579238571703406317980079207256762135744682782254782113654255638953736481145753436644221339321779423769396730598470182083728391513013601024404907213430353673656704266225615950636266005576982144404062271001413843936042391372845405073533988684606340182345163005110666579086429649817349468554370944847829858434358767887923942899916439183419287606095230925203022059711794978365880545229367896821679353770577001131653370591809402520626997407589063432044263142281965292340856551327479339308828644913460174908223952442744460394322318254657593409535, 7540382766049311179588392045162367511984817471042958962889384221292119498093763713531612691051284673052991966974986606415686927893796639602757358907209263649422363133923500138100711825000935975718988628341115379429459352209113915871766396385920127491537630479186340358593688965030027905805768582301538901899765279679420128832185383630569711148046543320738073950120602789337367328389865433677822671713634382928029640289321015286051648583934689895857573075324193608049128262563651568631347931274596678184829942686316493635962509668565873604299315819889095308561010049411554904093352047421064236088267203850271773324145463014369147906212501801217965901063505083547865619150102561569956070718154832116370292477234920034462601786116664768442127661828424002253718077312357102371163627992065984084333693437935661638336962407427767794141663079909898504609874735112415341590891070118544938457072573723559955046839715098267813009080580474412200718057702275100534898687, 957803116949791198464251419470318814475913568992272800045087167268508215391696015044498291799846085817809064953170461616182857978392810858122149955517983833958750365605799568272520231219110586182665478229773994066135988739122468204780861578551855901485405954736128792187742111272189188046540315457889316107064175359281687905259167904461955514371617400624419985582153192327171597741758838371494309386810310835051685360650919057488429774742569626171578552003657669675329794721513552276511067993552949822504869469936197509234015476347932162185077822820507064008859344700480984034547976812956510993094009481503560113990672213747589540732246707189093181536055001955773144365901668604649614680068721451168951379349711232710450823022412055348539010869186112298127009274014977229565296709024380361793738593135275487606537079153518904601362540770919808667936824597855314229373962645947391213349361670993905386987156668278274435833514309755057503162042480984986142900223, 14593312735134721969595306951385794596054777307186347272427241806492284636836893407641078841541276126751460762839824869426785592918336637825937051150233653262858340949470111164882653413979480357287474352108461592350775076992610020073446081046423438235769485465040117767218518357482874829330672979900975014012182966972114369173398556510936681310611041603350721536028546848817231529612675616441724337058142306631285022293948976830511371849240894401566884567177339491350996901641339511759900278949371608387183057074735830980741169893256963039837812594390685186942203233163271606978746376137461917278404930471015721137171686769863713169049024108305795926465918571747699479106816941927836323981616421658208420616635053165552623838112504748770259908037521622173300412106652911106438626848737856835069511777634025218031983115930580081932099319104553582731568001597900454469255615738162915792886076453493947042124832717275774387711472112041087020570210628464247792730112, 49617234135766047861495474403103813247291848044918228989447279486085674425138396281211163101874626554138808467671047089367907053170717646387501906510134937341970774604043613761234050202189842655132476509146282266210541655282862277478766587060960579630310771258674948540933783989708251399304356484404902239924632648866728132358265296734880350493457920941995882806106696453169244364299722952508592829881291112486006949951210667364680344514398183433015436512865751048528924721338331425623763251641829373855091558424923541798764111214568459607618817570465620954897662733124823224223981044720578728905130629237229899397653522883598760056250044259167048400951610344673086688910384018920751617349808425964455507241599788734721847693090425109376255833032248549575227834940778531153901808443684640781823449797628096181331440395253613185191182378067205829131868878870282518696046515560235786675290628870492960602855181309099132120351021235818996401127643196234147213344768, 82695408637952728564664465309628991280928094263725162704604800242173678561462609158243987853198038087634396025653034355311417624051280228845376280038890051170078738540192425766153638683155528237659857104196566719181040624721710414260909671703582337224767549873521371165114252211790968271739212533478111006194141127678442734581252492738158678797610744057269049434778994094620417399330848003056334071516373429611387706217953679984352521954933619210246714400611327728462382240327076280702679687500235505925007930277974282261611249917478798145285273346228235006768224658296731611566761509762710993501802108864073252202882332956695351833565611021018717206131145287602650182564763009958626485128611397237686790282945198768662365491580119564298208590899833141503825434961562386849975462706052356618896889770217790374211866549146641871655890233334779071432491975483296884244971114159355124352402942950686774499345053534797672198832204938858528933879282599411448790646784, 2800780848769317465332947910065868840973694781849277505521652843368211333040657796721968479379189536981516323398579396643908708096719407350653418549739489983525101533429685691257682810764223275588531885743662718690103176554053349266666204564311722704897152617598194574245652360951447447514096184698571419943165285384506373128194386346264191023979562219591310983992955811525165844391967069005062471199485191566235938224821838007121491208202832745575584287501726213001746729695969280, 2800780846343017532496627949269083344041037026320052493673454514091883865740270312170714406461107652379079740786261209946729098477612925597559089345369377771012345020518780105528374883647789152899138133405680571320850278455404676106577724899974798764159552976227644776813741830942680601109305172228789227053986476490362305664333215874066285688949250485234188285795920697896826338965066418255276576978204782332427443001419555053260276705191223062475743253402055825727698992784998400, 58916403339039562104296877078660662598555392525062007997923233629907426624101460716169621773942147610498521332382768052949566383725232089764923762819083550221471147273678609910006537521815056700554511770013473544757127214742423327720218478304199713002025216290759496600777018294767110358783150497592498501074983890455733417667755877760783633467641334990138630701056021321111731203967732391759425639757980110250004976545134997410261395111332657380151625397219688596440116546361814425642543183521020991888190297819025919022735954134632893797388325316938808675001611054556002589284093562676162472201158556274139377846098672931442281806926985774241293696319631921705992615258954333149882201844957324202871661429857664136373561714219471304176689712981566527810526099357987628597996818159364816195173800003578226982988951199847802109418358909770519413136177596902959755666922775306451106747501751810979266533797089598531205209666103903345659197060291153327292415, 9627684071603489778977676659311998220596039656241734706239497781890264210020256579411292928191889434527514299945021785866743303326174726707887261925079221739737591218441198461913179213643166820047075660532047262130969119666381742183996091468358331553814987255541378330681438570986737529301115054870111517299259755212028624352560734299248485031779395675414999895960950288615558874815586976206738371299581691214667960146455352904763562057052787117065835077380298526873382851193077759, 11115598901750632377609251668051375707317551525789278323620197311384211025138470420995310641490858168213826252001410422720455435055933547175358546858512365564718522941566957180464707992043181293276517935948780645120750088576799484908442075555016306916033882665607137743727975992484683337257618113746865766568817497877967309596026156894245614007042772355966683548826043893254100418098255505026627416263557527051863739761115682218841294232165139287430750763813750757375332985203589119, 2800780848931070794188702574118987874102538632217892506311532731986633164194016962358718750907061662621678762239400609090387348737993172800859707163364164131025951967623746063639636672571985550434491469232861528514720036427296594144005436541934184300946325927022897894074446396285364041257982319577146837331154528330345701959952962742789572106773758818365213075394803955465576646754479094520240122827942996543681840186032238101216786662308078906080338350361684269199141504024576000, 11115599647117553932216857124701370319707928579853230791548749684850997503152819386029784510903482123971727044826220870427460196325504449481414898219774493849301426071899999696463507289483982640091683009652952511165769299788230156791248304938270394397939297493519318482927865531584135949204432116377923491477326213553420237560340656246294455570224252203905115780340195232420863922218825554498856130413463757642740628893074507518793040422914561241206706451485806606888270840771641344, 9802732882954067203235268269542615395473333837308881387752654742593210470503811115405238488919650229462821751283959293261399074247599681916172758330641917590899998756897558868784259952417478788349128149672558842578262828882323504982840495604822350381555037620891120211199071382259179545756201448149168511192029502865178776956787053795687160788526143472983101623561332320670737049722484199141571492030525362737488384331499268401596975312025313787252731318558956233256651884297453568, 6651855073886854964513669727826880227617521165552327640595744197908386469785711471096177357403056367234807305859082291019617366354283981656425347414005611106413592460549487556081309035980550211647315769968172460282077570356029090558818367006662579461536395583671251621884362377647933992581995656639540798319736252931289939836055504699088841971473172549334939635226731271309151888912913109456449534582335462360213584557897830757039428348240511595116190176010078289893737661185654783, 11115599729915039140256275786891675402534874487288034320868517671405672324778542296341329749233026436029875426471578991468714374577513139305758882318904573101299242074984652809476140302332297076867244808186593290141524447404616128379267673483767923875609885255289330320291812368133304582767925416909240823820553127449485336909264734474921270940435894809581454519360867251970544678210716317527904940479908969122467307082924404626476473691585360735666175455828176309917487697147985919, 3676024806263790771745079064997958026780719819581621444010049120144183652866641225877736693734837413750249508287462614702255470442209956424087576782524409945573090755346909529418180023756910929202376794394582210892541444479356599702393577478398469005485164115653568357517751578736254146549931229621400119353528562280361725105704817221544393143007654467625344415560522159416044459804220351362928551681579994556992367083202879859829281394176262633071313281168493009963970529408843776, 10853025684731084730631292169270024907233205717093582324818816553478948737192566709412077857880774480718683920260223740239662350573845870825828985399138035621861663603968122053454256956608579054684609498468060102958583620841685404963196533099446156080519477949981927396382339042581252074245717633399625364592623118369955718698289900265169517480629351186239293820804435868103533085159881273895431891893531093066525951470729390506109322412231656442109457409438942602925049372508946431, 49617274640973043281728871681465875003666655835271543184169919632247768023239312190918956279510503608127707109283137907147302538192727456169472920822787252820518136575228969031163169642081190934170159572788910298242559810054836469395323406259500916202141234504081353732126352312412797153532093560401544500995244189434495737004983209266390496931565669079815647301548501391988344548871463544635648212242984460591054178732073228258031190312174681304803190776737574163293530070543545423986890674531321729094445466350867478499439106940307574246433764108549468902278709682804929339583866229925398902937402881799163695403997570144670679321885997046909939079307278906835327094846596772563040481619379834503241216693888836664342235182209642577892832545791411594658288748740214614233761452311334367179247350630760283465793165694712891503177391248864903014941872606721903002577125858880417553783431331610089659775867068800496655520033434147145133489191484049966331445903360, 11115604036455885761975420870139453304014652182589892225729407234345807680707138104885152691241483495419667429350641818071852637930403706279262717538932160432378808361922264653163501304921072860050940572551855911968878820116923148268647249701388264788306222042268605357082808352777278885231693075045229240861070150703046681327450421015325029474695788442303411661703093705452601284155835495666843918806930382436124207721032413153692520777271878826433132017695356698109718622575263743, 6651854411334478539348238308091543096079397768766743565351517455498998990901541265873999731520181986786165776901122826604081327466856111624539424654091789425322735652532502957994801947750600729032872294618767810186503566200740513747188378291545890453759879765007469398311612796011772960071025375401983374211985177383607008755381143706708617995272601757838138132246036547615774093648173697044878295130498631969207826969212401976148877914498578577468397680668935380219488006454640640, 11115602462919502653194048961397499026621675796703164541777850754338234220829174790578511268101445267919462385841887138727636479619213406672487084198102053544105784522102962121516333639009663158556112389625833938096065973206636981512598571390081858421948267958754710062574432624425020096844561787967319537913905015641780717459846499408636666312738440882706331579779564207662215679441352031707312446275429188716388580318030712527584288032095756581595247837877659832788516958858379264, 11115598818940510190752977172731920700027414692544426747363719958531221997953891325868394288198198846340040179821613144456820113003825344425217196461442858644947202998310893100859734833741135428778615544955046209127446748782816384814380579511267022626171953239038320959502404621925051180352666594072858256499670160421873731374557269299328251085972277363896855370321162149216172474400701989949436288331479430627811680292227177372146669024336131290746145262867621858739462612348567551, 11115602794190320149779600942185278874493881351626686159451862644866144422908746014643067357183558578972137131843730229115892512947885048694966164901434707625847473751538604759757842621306802043081339375504996458911394993608802490303345661560883207130655205660547109071944616988288653525978694690516746481601519936517885342685869503385124202126873925780717063521774340312454363363994592409930581934072007601522323851207987369966122874252162166410351679548918599670798091159190110208, 6651857061516182886612881154148761788412871319126974163067663819280257654208738480168893782132826486986328973557194538376986966656348663315328909838280335280584454216223337223837681980672189518501496892604180365130193560031181138280415652655858785898044991377105227409507037147733396381950551805501594586924137397884489956354107352448952836526571527673788942503156358614203692046527067312564488180070032344653621773196846454685461074229662095723799232591157708537491353479281639423, 3676024861474751222588214006253978006461874683681538510493270477478947739509312684234137967584315298271319453252140519285472733076981929232780932479883890448011805364241422571352275511109518648108425252543769720560593068401211042600448617340315243469456897621632381195955340670446163425600384982451635185308267008948965333069985476706325718631806808020119343465647371557458794938199383997503919370571202201657786211339993933849439771685362859379957105417961853883042490769897160704, 11115602876987805357819019604375583957320827259061489688771630631420819244534468924954612595513102891030285513489088350157146691199893738519310149000564786877845289754623257872770475634155116479856901174038637237887150141225188461891365030106380736608325793422317120909308563824837822159542187991048063813944746850413950442034793581613751017497085568386393402260795012332004044119986483172959630744138452813002050529397837267073806307520832965904811148553260969373827308015566454783, 9802732816703442057986877506661221404748586185550990517360130987051156407644376602340631183292899770000665355433233639206014587845893217130900204753398426521528242014258425411781813396685095811206338118385552562380110518611617599206382873270172571987227225746676305794446289379009381115563948588581424467591527475728219662031509018808647209015317840065122272655795404723356664294188830180708119199958765424523318313907340131275781391877192795459771192927198815536960624158620778496, 223870323230704837550230938275000560844424157415553472265957248830551544125339636325283197725392063946562810038334368047662190728070213063959309808584691791104777658873285418753878560989221937177529002411401840527577816953318341104492497689426967743672194686924492695297164245828088752113794492387210712175647522617513686402957830771325797725499950039198118139050818526062032179451795623096282939371784941407299586069057331523746975843160542472215045492120765170785310090735922502141860299454486354545561083726182339997927401139699539329245032988373526920268383582842032475017131423159237092535188302316283573438765988639264998256384993991268801474078247173712517325506832714829264087441647300873536494097078838334615720466555237989576912502443388506537196463730503470275006142374632532481917442316143929764791530285382729749464180565213658692626341878088821810572188369746144109418236475348311426923535020458424017053281989334119956735192340417740800, 9802736858191240183445036205866823645476609570581092752904088062629818689899809619364540442941894952279281012771637220698090330391559873260124360472694338904026765569953859561090027594529413974929511387762415435344662881530712481965763450156186780073846948377601103376779659214612318368040771325450366558567958855401161909395554478515192564278568939503409820335530300759420680751610711867074574819905420648687675173968220853256561988600693140404633129108006174849708626914660319232, 6651858055313471001789310096757121422673658872925481359765648251306011213776824730584116711423428408365587982921396820874897694082244173871809312390750984324481317176324571978651400753019128458810369139289555539155122790624561110445406370170360726249536194484723858501383640798511741876562920569296444655626220153370311589129993645545763624846643274618126667667798146644663425158662020287566021209129654075138346053983016921574623289580966361461681742221575019200541939133614915583, 3676025689639157985235238125094277701679197645180294507741590837500409039149384559580157075326483566087368627722309088033731672598561521363181267940276097984592524497659118200363707821398634431699152124781582365581367427229027686071274215269066860429032900211314573772519177046094784671110692285614010242560002638520483360383224054287001375565199930473734114436182194916175239198311844810005196894787553643728389778661802656257074951144783080828192530109976279435584645481841557504, 57996059271395591534490374736651060292890973965446819699704220676597450958464299745375422237316724047845734175443996740354565490454445557375865630824826671404016400154658835124955298411790660068468444304100058731181164951728687314596055438391336658786156843215478382160251829188153377023034393469124417191431335695186174890240605198611715195727883908060507575095537444202201050435368551347487088553460000105729813104551965483038378824107096610665861704698029027106828788202208026993227124268072802447210078875131242536120537945738148849014319341069170622078333562581510905264501212079015721810661338332666728003056994081430339506562225179016490195836658218289463773753267591280919904322758478471654047604810885833955778031470160141078988592284486517017875334046769201003972592684788112804100819577997890428811396253407907781299128353403310377218147574319125394556641773751608064174366059439191612770218443097784257390709344385827343944505758189990210174976, 57996059271395591534490374736651060292890973965446819699704220676597450958464299745375422237316724047845734175443996740354565490454445557375865630824826671404016400154658835124955298411790660068468444304100058731181164951728687314596055438391336658786156843215478382160251829188153377023034393469124417191431335695186174890240605198611715195727883908060507575095537444202201050435368551347487088553460000105729813104551965483038378824107096610665861704698029027106828788202196911394408163617697060106053297371739101910889983754915979748503250180806107303707915670578840241871267499329904846259381348271731494059906287332431555685071763954113531116507791941348905753861556495416731583847759314291588185796440000613744172274612058237061677175940923398294871108532242275890753256744070124325277578799457992041520482624115343464026144818111138925731633015199704965148933589000897470262556688183979783901003553939019735955427793779946629306308833622700222054400, 57996059271395591534490374736651060292890973965446819699704220676597450958464299745375422237316724047845734175443996740354565490454445557375865630824826671404016400154658835124955298411790660068468444304100058731181164951728687314596055438391336658786156843215478382160251829188153377023034393469124417191431335695186174890240605198611715195727883908060507575095537444202201050435368551347487088553460000105729813104551965483038378824107096610665861704698029027106828788202203563248819518236421397708345438497527294519196760262556136646511287118062118272018339168024832888404947337676095231492808599547129758770256316309622988437342600711670711805693793285403473239053521848030583625923817535289071971733743693632736056899297748067604957740723295725191962055826487559785301717802500427941829350449668037574948523211941812615034548689491328959655148783798346062812500482514462289060788016912856598979265482099333127995589430880211041303873511612164966711295, 92424284285699846941637455307385620868219175841441676466035106989044279338842415640647634021375289986620339479352146594847047281321337733840940741598416176044568886861103372864738530896275728997719026176792717602749161032188470900508417723628226306949334219387808074728120647754713923172862515548193125683931721558039518872875027779888262649350194480481347428175857764509356991455096393674279536207147907453174332509785805786836831378794385983857703095273051939870950537999298280063319217904964637850211615808384919894537167714061896136320565731429772994424818248849722660929380743677083153279020982851372557875528769517594431205968678978680939360707486147759797348872081807591148654089171165980956989159624750526977557276617347179564866342973370801273508120612205650176596962073865896367734844199140596043619839587638306651239198051472112179388449199891782980345866029090690531137805410298336218667399787881895011391933340548276455614859566241481572442655686655, 2800780804782521599621163954120811769498720222234035728223690632196124623774049691378191515768463370709843111122760936979623368710334815235180808682179663997512586584782393176640104515415869659665397650649661372008355844773968445435228808649603572429275085785917935538302974377334178494567239121131811748023094462474419550064611249994042998887659202402141974067929209521038857777243123647991032612249423757224901431516440793141845224428968074973233517625462202001951590628248780800, 11115598901434707907187855839822627595737778380538077150202463153926355886167065800611032767412982922822883988640431492160926840053445724030424389410026673870380924437281683015656204355699895600218003124446439219682045284136871272257388888098722436611250341045637014072187362642223123958115561018045452814731749662822772025145837065354057032477002876332039027109020350779500767700310736996953454594245637395285428222406773104584736009857648028835784382119348436232844828996106452991, 11115598896885395533119755913328654788989045088920780252987091286533241884978839267077431380691579389193315396242334892103715072017621070743372522151832713471919505975573735042413751992356581620175389838812722693364696100201905010082222988728090704222367341718067233202002530398456686121106577869664611203064539396146251898651097370718685959973821041830119422049900910230036543698881874772302497702375371331057986133687220939481100568267575681544697714645645450146037547761708040191, 11115602545716987861233467623587804109448621704137968071097618740892909042454897700890056506430989579977610767487245259768890657871222096496831068297232132796103600525187615234528966651857977595331674188159474717071821120823022953100617939935579387899618855720524721899938379460974188730408055088498636870257131929537845816808770577637263481682950083488382670318800236227211896435433242794736361256341874400196115258507880609635267721300766556076054716842220029535817733815234723839, 11115583000678098064364992758088873447565177519761962003034712241514298933077685793967465898763352180754739838813194972194355201239117555126737948570496289168031117075661926938636703998148872555276047177480436435283177594642791717617537407866691390987391091323738916602161704229769596044317660797327851715498425575049625900731656375805084419355854925222635424474751742292145037906151489396928926129291689707529839729828045634358140564236779777029664228032671465624035458526774034431, 11113563572864776404026497890484126257250368047650721282815153209895084255773858589726826576856327296923574493098096645374133676049622855436851607602998214791001290743642814623749457442121569693483818600978966239773999386254856876788242546787543316232122261331760599307480855668306924475241690278150109940840253501569134418040723999161574940714543808401658510643712232299703498677963111613914471687498344674690738340325313150924501157698407295875893631174740708659909301113685278719, 9452638860085883018356989384374613252601826354511478650439971390463484473103789474110011335221399771222920941616606432076616147752499378766352228034579106187775100608969836382017633152072012976297894315971141985549440081656451853075801476818028887612618279801762824186836686650065171348112185647686668279848659238044425320168734649721680381790155932320980173462732556164494022249662673982747081605846248144108049176074452521467036491830760938535074271439251278271404732659397558272, 9452062824131161904847363416873834813881893642770665730180623466638381130443123879043046277007570024745721009114842032341564443618978104131341387845005026159208848721171709767924963349058831545029172581169594559988059487812794672602882767707793037296628756548300249885349731153182728946430233478878149699646099563397344530794093893141195603814177295849131709675883531470693903516401565716242763742641956931639050276831091378175735159551045169501138839497514651915401950029850607616, 9379363453180331293115547693062754674206974590881312450378977444300746088760188083270706599830697764354225846025279600528334657035999937209112228069700751242544557179869986253600436421031355054126365731341444363773305212080248817249373764662673895366170848664666613613651752616065206159723240998829072272752536192577061601175822219914606707124805095446797641006563259428711497414553886147923428475359187639277981678458781075841077294504722509088423469441867182007386613615672950783, 11115604078026491277904369531791044818127521727323947428728538609280218287120443673529972473904619784941414211441693416816863282737761426982278891240473416340097369949795780355325643789515977495462553529275950036895411807540437081744829867950360894972943762564417358553082875433594150853633779088694164145695667076422715037207842758585224311107695427357679526814732952975631176015791973680056046890667985892741223938657021510318039106040030178814474200727781033921329288167852867584, 11115095369953866426004599706450377863114178747153833286494269440121270556372164388122527634128622248397432504679755314458234821113823615312428008958017143770514146129298933260944505125856553396718944171608606390206551132718541155199151060458294860972754207630615223149335923604834229463993868556665093207720032575767964809558812267839444110435390458157751196659436940304788473869572177451420471142811787390169088370730743634437869635101230986527566396156829404658909311447852908544, 11115604080452791210740689492587830315060179482853172440576736938556545754420831158081226546822701669543850794054011603514042892356867908735373220444843528552610126462706685941054951716632411618151947281613932184264664705639085754904918347614697818913681362205787908350514785963602917700038570101163946338584845885316859104671703929057422216442725739092036649512929988089259515521218874330805832784889266301975032433880423793271900320543041788497574041761880704308603335904763838464, 11051146849221313109818448467731357302737780774452685609871748394219074582055231917232743909171734991037332299103808352153528895923329424416731499568649356168876633924047004732537418049939404789548370524779853820144356412852406600365787069259645323737354853939711223256193401655279398420374169919870874465325550480054652599781759882655820912145871854571410608356686508434329845785321779081885969412365902675951645812949577776657488604291317637462220956946851774180419916344191877119, 92424283794709209877728003277219521011631279135182727552889628113168534986020538096671373747558888838802036534212917601595941352663504654062667647472379153345317632506505833209408740959141848475851506672268874447414890676050117094309873725734531296048613873516881449676593264450112884824626327853412094348868929772326518980696851530412116477633630424536265680451879960024924731375002825478998941681197957040392186511523089756196950204971236295353511620098761815953012779169541660079351236881429677209761640323942466580667375958259567267394508672554277948258179271823453981445239393849468426267799650145345209335279442277195592385196654964561528308274173442320640698832486522635782040421873314418338444510719757049808892738081473446690830359211514794774432476918632584033726131163770302389737667008510937719673690906127362703519734528930061459515506728549519829077345404836213298362266983911654553400136831008170826129152048158992788950170816799812450118768001024, 11115508795974540496987410395612907765908922254300965893858578791107808209465391812097714376488002473545556124690137422113384075456351300728872298870575606321017517073529460879443203498137821852913712444675732070193322809589406937270854401612783664838024752794885362673283208215482228470831810777951985192513143407809441020857946925514983237211899836040479336210703002453956410013040005001126657738491154134780686137146277326296202459729509285743845612457179944147214741618355601407, 11104065375338500987657086087047851932857321878964439330386708439180082905694285548227639328391984292072607372889724183511231513811207725115824527194641686503284302628120849473676101571324423486791841139674374183361858975872415848978316241660783293802607782302397389366239598828873573182341831021316121758783936538094538720138455213576726382913682308323145841882107998269692400254448954010432181415158411800074398600939768318921820842617456437038681564241201376886612341265038049279, 11115598863099168968374000459233416744201785843176321963000929551360381902820943544701218415307289146104385983365804142345489008071563312331533987980978900912679371533289374761133139107260236461725581837506321291247849494178222236327990909402199038347596266711982327272763176268084607784919863021022894167082724482295295759216401522039571965076337582129253901401427858863670703564847878148631570288346980365783695625161647079308580365174973373456601603584259979127266028572240773120, 11115598901737995398792395834922225782854360599979230276683487945085896819579614236179939526527743158398188561466971265498074291255834034249561180560572937896945019001395546213872367846589449865554177343488686988103201896399202356402399948056764552103842541000808332796866351458474221009932593160556918984314186358248310309244651879964702916583422822815683573534772934336172255351427619776624819202675029010206787511736894703982442306894414938322733287798609020240467534981774704639, 11115498195267942274035808344390672875716133534156120378092728322060076285130772850622731957978408488449923642920953226577571348778540314646990144210524507168408249123040381362619427599177436979394959000670231701646639941751799844747612708152734890760390453010172418543480110063012479291099478046434435943616829115219498265626504701609651669686548675989680507563007510549076402416870334946681374011105399406755740827039590027696088365244927235771272768956119608804150393250605170687, 11102708489423021657813154124089118915787993510745433334474485282386207863157115117258897361944373717756197993977141103428604437007066939240684811889591871099321817122952361746927494635012503372078268644667893684475723969109518862568877974147969136554794262523032233706649268302095376289892184610346744660115507529850934976446391405242388496294123737058362404013719499703184699839487032100643928059910427050156719031164592698032613810440626066296928322834853870234130554621895114751, 9452635260265549333536940882210530970181936400984636071663050187485632155095558228232718482427243649407844539140523435694468676204849284425399131817455953556348687620156249021634438620322586279467363763851629338701223602628037107891193814830146067538266278554990441397025430293724759036187486880733744701132410491502305747765540860033973649589611186267018750812300587434374548064651511506405791818981721220214180131134890558403295306356105323419456477827498281169735428380599255039, 2800780804772412016567679287617491829928167481585997290674323139157473259326964743525894623797971362857332958695209611201718453670255204894542915643828121863293783432645264403366232399052884517487525176681586446394317291031890742630395106651002168579522012454078891580813674750125807436690785892627110926748100146073524876973447074137672562304106199382268640381241253221710241626320704661456472744784839218847517231822611843943264694182316757943542759046021304077535877153807138816, 2800780848931070794188702574118987874102538632217892506311532731986633164194016962358718750907061662621678762239400609090387348737993172800859707163364164131025951967623746063639636672571985550434491469232861528514720036427296594144005436541934184300946325927022897894074446396285365237274415585529890232802443872644115977625785131044410718046314916335215119163872758142172782697776104392548207605132650207183211656934850359825347387593070165240290132864708735871034695407399600128, 58916403339039562104296877078660662598555392525062007997923233629907426624101460716169621773942147610498521332382768052949566383725232089764923762819083550221471147273678609910006537521815056700554511770013473544757127214742423327720218478304199713002025216290759496600777018294767110358783150497592498501074983890455733417667755877760783633467641334990138630701056021321111731203967732391759425639757980110250004976545134997410261395111332657380151625397219688596440116546361814425559725558127992209241950410044085762577291386530507745258295712230203658720140568101753993730332272611741541944336734430090722089296265136294971239709415147866508454355300456802040793715550912215382967156997484745303440266285333654890537298004618932764133582491556905590182183131620235808920201801597819523514342856344651394897903461810741864923915813585852704036987306265904743300497492124833288571545934835207527185361852770260321022927720053298208250232709271228986163200, 58916403339039562104296877078660662598555392525062007997923233629907426624101460716169621773942147610498521332382768052949566383725232089764923762819083550221471147273678609910006537521815056700554511770013473544757127214742423327720218478304199713002025216290759496600777018294767110358783150497592498501074983890455733417667755877760783633467641334990138630701056021321111731203967732391759425639757980110250004976545134997410261395111332657380151625397219688596440116546361814420425007667764809184206733182522925470994680724581461825969035801369076134851435354937040253393310793743857871391762956083416152417266563599316612017173981358505981735916009323343709170721054148986319798233131807821585719474419086353245913585320155251722673309931340448695879124060304702628479148149579646447129235005740682321410533498792229996451185596033491444500300558212141500557809133304424282831217348985968571846687990351776056074886492535547722885096368232075135811583, 6651857061501018512032654154393781879057042208154916506743612579722280607538111058390448444177088475207563744915867549710129594096229247804372070280753022079256249488017644063926873806127711805234688181652067976709135729418064584073165099657956680123415381379346661473273087706920841589160521861673658448218580030328901555932458220133501599618227588225449210486292627145705477966522304438482318323763798124439530299567781280801782289424361854566162277032912031917201995875166978047, 18411375439877913270888555201654907791213714750193217800554884302108390149427053194701046123446339025508066491813019324958982503668032574921062277951451870612932845740535779418901649276384810395040611165183370648074777302804069425573903531965779424112974747641317843626610551480409545092708844890925337658104156640869180710704346733878962586357683915185674547390628442875748009089119166772875540972761372490974349953653096892429682616194135398059865525610498620603227539580436040037794907590551124471769452673565121808392497237439818471072828798608281975172804686621341447466957842005007264750331474921017458080009462157651386357310120179099504892846185208366313813010447041757230152868753528189501013453044555313270926288285868143157024106451258956726270050075667875162637554413137695848755146537355089516914608127299192073889169927292892984486171846839650700061778034806820381697256119755883806549005286533721228182016050482874753573116043576728413536255, 9802736791953252017013501276114579579215052844633249929448273673386078832599231291115304252278259502632762307455350723865086987789952921400649173193390275502428512767486137070679921184250762425509061948935502812164058763437603704695347955319788756491710478168185093906888501745372983461189976685025312692693377372591028867632144524624189748632241429155460370674751246359221579290806477876156642474274346753536118362211541329347629959049239763846411250690890697425794612141819428864, 3676025634440834513208959016967407646461233706890425488195078846463959158065569286039126916440120691381936373292070340672895553763889061480285278540856045149927313828936016125021952479499758140515444259092488512930863995484770371679261302905401840777252508370134565880943212488395338915401696751926465354331184736178705825580382426044499029193260338517109573052199649582675987980974983150906919940094992064435425768864569719666298259851905267029674298095713381582322966504474148864, 6651855073876113532519342269667102791823808878613786800699541236554819395060683714003111909684408608891515268904809007380593394124199395669497586060757097588806114111403788234477819912344878498083326266377092851817161607005071531328682558633148587871173755168592267417051981523739041014355724446428086033403299784246081489537387369308977549161396215440094296123281588147789583582242872740314912553032086223041898790737309999256100289111152840775123346655586057350522109358271102975, 11115604080614544539596444156640949348189023333221787441366616827174967585574190323717976818350573795184013232894832815960521532998141674185579509058468202700110976896900746313436905578440173892997906865103130994089281565512328999782257579592320280509730535515212611670343579998936835489798889501995265151444124472576468709169294673755568743465061093207660457692809790419907132374603011654348977918822431317592008152590452315090126216927909120992288590339087713966636284582467469312, 11115598818940510190752977172731920700027414692544426747363719958531221997953891325868394288198198846340040179821613144456820113003825344425217196461442858644947202998310893100859734833741135428778615544955046209127446748782816384814380579511267022626171953239038320959502404621925052376369099860025601651970959444352245209895727801736076101213211180210007234795752262316622574595435729013595770392608583798727060833547044806874758873625744138828273818794266650537438318125398360064, 6651854411344588122401722974594863035649950509414782002900884948537650355348626213726296623490673994638675929328674152381986242506935721965177317692443331559541538804669631731268674064113585871210744768586842735800542119942818216552022080290147294303512953096846513355800912423220144017947478603898185987601911280588867067686796507244437023614681717477202479346853729460816428174152904090313890533659005069385415936879863021329992145543616663616535006901974516908488385588715585535, 2800780804772412016567679287617491829928167481585997290674323139157473259326964743525894623797971362857332958695209611201718453670255204894542915643828121863293783432645264403366232399052884517487525176681586446394317291031890742630395106651002168579522012454078891580813674750125808632707219158579854322219389550770693949783511828450408840948763242769915486056686721875373381723906615065269586041378600943748840449097064010552726034558767914201475547253298417588425352225505673216, 57996059271395591534490374736651060292890973965446819699704220676597450958464299745375422237316724047845734175443996740354565490454445557375865630824826671404016400154658835124955298411790660068468444304100058731181164951728687314596055438391336658786156843215478382160251829188153377023034393469124417191431335695186174890240605198611715195727883908060507575095537444202201050435368551347487088553460000105729813104551965483038378824107096610665861704698029027106828788202203563248819498096236408344361388914835181308658750498481331265958749179797008844973789670310360423858053665106805969085985429599198350171530826757085647474497086689766063619465786743296656354590589367711350351657945817857788926310187188992035718165065818116826684645339235011090882881492313301266155240118282109563044584605358034821092064537922918320454722482906431816298549593223339737120360100674055571737066176674442996795201221213263588612801944298610246264612189809097001926655, 6651854411334478539348238308091543096079397768766743565351517455498998990901541265873999731520181986786165776901122826604081327466856111624539424654091789425322735652532502957994801947750600729032872294618767810186503566200740513747188378291545890453759879765007469398311612796011774156087458641346228561798206368885141467405697085700802865675785757844975991335611241815150952120816395507592443962788182255909354954460486238740872955673416502844777036529810732494962147185972477951, 58425553169629444467066742496255541368867702626600574238873093388142106269094974865079382021075255043750368182015423352898899240647479272490759425755479881518828615476868063357979209996468711830108609121526318977516614007801764120720664857017339417420228750650609568899163584104573119246383813415742855135618479139989511328437199234541707901284778919877733365441286287613832304008904656845467575317856176339116938997509675701228766870976298684284567744713610532494188107571924974866619782778587407872152817046207130051731621223662875132696096319071701567187647966326481095083714601551453109857090880315160727134291067066099008113875288334660424664992233327617644230446879895866882729409929078709382903968720915581313837391021152471028904668122688249532402908251155536964893337081171031100799670227807622207709795423316302301057802756173806513146285292806000771744683718445055420893795683099449941645215343656025917976479911191136184342101671639241180839935, 58916403339039562104296877078660662598555392525062007997923233629907426624101460716169621773942147610498521332382768052949566383725232089764923762819083550221471147273678609910006537521815056700554511770013473544757127214742423327720218478304199713002025216290759496600777018294767110358783150497592498501074983890455733417667755877760783633467641334990138630701056021321111731203967732391759425639757980110250004976545134997410261395111332657380151625397219688596440116546361814425559725558127992209241950410044085762577291386530507745258295712230203658720140568101753993730332272611741541944336734430090722089296265136294971239709415147866508454355300456802040793715550912215382967156997484745303440266285333654890537298004618932764133582491556905590182183131620235808920201801597819583897741653489313030762776757623044119594655340248899558056288110195891341574879125502860891414086215498701527677583371166589675101724402174281156273155845969619311394815, 920567937967201274644052572947877306225262983772603851691278910558806217181286310430524819823148954716733719748809646963048555461514602602122091304065463509245851896678648070469992988585385854023244994915826215416489840830689331465267532410552481183612045269968038933220486270859561424500870822960468520355823842792176041113553636979839763537482926879670253723657627937436742800778632839895433369237351789461599171579238571703406317980079207256762135744682782254782113654258439734541253557770004323508956813609351936878316595760856406867548986272927989148433108054151645019561599184311160247467724030652399608956813917057672057905685156278050337937354917005393066862650530287348165532823967108381359297001339954480860602938289900378021791497252858169413414727938144361601914034014367856267840382007176064118647478820648488552489138279121728035414855266405762003747582509054838770343598376050769274496040208573253752501704996304828750001689685714775572479, 58916403339039562104296877078660662598555392525062007997923233629907426624101460716169621773942147610498521332382768052949566383725232089764923762819083550221471147273678609910006537521815056700554511770013473544757127214742423327720218478304199713002025216290759496600777018294767110358783150497592498501074983890455733417667755877760783633467641334990138630701056021321111731203967732391759425639757980110250004976545134997410261395111332657380151625397219688596440116546361814420425007667764809184206733182522925470994680724581461825969035801369076134851435354937040253393310793743857871391762956083416152417266563599316612017173981358505981735916009323343709170721054148986319798233131807821585719474419086353245913585320155251722673309931340448695879125256321135894431891545050935791443005281406514489712154644731771153968035502121969398687007764263163125855837100786728990041856878802717389968412120952706818161220702330062069936698203785978510835711]
def dec (l : List (List ℕ)) : List (List ℕ) := l.map (fun s => s.map (fun i => ELEM.getD i 0))
def F8 : List (List ℕ) := dec [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 6], [0, 1, 2, 3, 4, 5, 7], [0, 1, 2, 3, 5, 7], [0, 1, 2, 3, 4, 5, 8], [0, 1, 2, 4, 5, 8], [0, 1, 2, 3, 4, 5, 9], [0, 1, 3, 4, 5, 9], [0, 1, 2, 3, 4, 5, 10], [0, 2, 3, 4, 5, 10], [0, 1, 2, 3, 4, 5, 11], [1, 2, 3, 4, 5, 11], [0, 1, 2, 3, 4, 5, 12], [0, 1, 2, 3, 13, 4, 5], [0, 1, 2, 3, 4, 5, 14], [0, 1, 2, 15, 3, 4, 5], [0, 1, 2, 3, 4, 16, 5], [0, 1, 2, 4, 16, 5], [0, 1, 2, 3, 16, 5], [0, 1, 2, 16, 5], [0, 1, 2, 17, 3, 4, 5], [0, 1, 2, 3, 4, 5, 18], [0, 1, 19, 2, 3, 4, 5], [0, 1, 19, 3, 4, 5], [0, 1, 2, 3, 4, 20, 5], [0, 1, 21, 2, 3, 4, 5], [0, 1, 2, 3, 22, 4, 5], [0, 1, 23, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5, 24], [0, 25, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 26, 5], [0, 27, 1, 2, 3, 4, 5], [0, 1, 2, 3, 28, 4, 5], [0, 29, 1, 2, 3, 4, 5], [0, 1, 2, 30, 3, 4, 5], [0, 31, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5, 32], [33, 0, 1, 2, 3, 4, 5], [33, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 34, 5], [35, 0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 36, 4, 5], [37, 0, 1, 2, 3, 4, 5], [0, 1, 2, 38, 3, 4, 5], [39, 0, 1, 2, 3, 4, 5], [39, 1, 2, 3, 4, 5], [39, 0, 1, 3, 4, 5], [39, 1, 3, 4, 5], [0, 1, 40, 2, 3, 4, 5], [41, 0, 1, 2, 3, 4, 5]]
def F7 : List (List ℕ) := dec [[0, 1, 42, 2, 3, 4], [0, 1, 43, 2, 3, 5], [0, 1, 44, 2, 4, 5], [0, 1, 45, 3, 4, 5], [39, 1, 3, 4, 5, 46], [1, 3, 4, 5, 46], [39, 1, 3, 4, 5, 47], [48, 39, 1, 3, 4, 5], [39, 1, 3, 4, 49, 5], [50, 39, 1, 3, 4, 5], [39, 1, 3, 51, 4, 5], [52, 39, 1, 3, 4, 5], [39, 1, 53, 3, 4, 5], [54, 39, 1, 3, 4, 5], [0, 1, 3, 4, 5, 46], [39, 1, 40, 3, 4, 5], [41, 39, 1, 3, 4, 5], [1, 2, 3, 4, 5, 46], [39, 1, 38, 3, 4, 5], [39, 37, 1, 3, 4, 5], [0, 1, 2, 3, 55, 5], [0, 1, 56, 3, 4, 5], [39, 1, 3, 36, 4, 5], [39, 35, 1, 3, 4, 5], [0, 1, 2, 57, 4, 5], [0, 1, 58, 3, 4, 5], [39, 1, 3, 4, 34, 5], [1, 2, 3, 4, 5, 59], [48, 33, 1, 3, 4, 5], [39, 33, 1, 3, 4, 5], [0, 1, 60, 3, 4, 5], [39, 1, 3, 4, 5, 32], [39, 31, 1, 3, 4, 5], [0, 1, 2, 61, 3, 4], [0, 1, 2, 62, 3, 5], [0, 1, 2, 63, 4, 5], [64, 1, 2, 3, 4, 5], [39, 1, 30, 3, 4, 5], [0, 1, 2, 3, 65, 5], [39, 29, 1, 3, 4, 5], [39, 1, 3, 28, 4, 5], [0, 1, 2, 66, 4, 5], [39, 27, 1, 3, 4, 5], [39, 1, 3, 4, 26, 5], [0, 1, 2, 3, 67, 5], [0, 1, 2, 68, 4, 5], [33, 25, 1, 2, 3, 4], [39, 25, 1, 3, 4, 5], [0, 1, 2, 3, 69, 5], [0, 1, 2, 70, 4, 5], [0, 1, 71, 3, 4, 5], [72, 1, 2, 3, 4, 5], [39, 1, 3, 4, 5, 24], [0, 1, 2, 3, 73, 5], [39, 1, 23, 3, 4, 5], [74, 1, 2, 3, 4, 5], [39, 1, 3, 22, 4, 5], [0, 1, 2, 75, 4, 5], [39, 1, 21, 3, 4, 5], [76, 1, 2, 3, 4, 5], [39, 1, 3, 4, 20, 5], [0, 1, 3, 4, 5, 77], [0, 25, 1, 19, 3, 4], [33, 1, 19, 3, 4, 5], [48, 1, 19, 3, 4, 5], [48, 0, 1, 3, 4, 5], [48, 1, 3, 4, 5], [39, 1, 19, 3, 4, 5], [48, 1, 2, 3, 4, 5], [78, 1, 2, 3, 4, 5], [39, 1, 3, 4, 5, 18], [39, 1, 17, 3, 4, 5], [0, 1, 2, 16, 5, 79], [0, 1, 2, 5, 79], [0, 1, 2, 16, 5, 80], [0, 1, 2, 81, 16, 5], [0, 1, 2, 16, 5, 18], [0, 1, 19, 2, 16, 5], [0, 1, 19, 16, 5], [0, 1, 2, 16, 82, 5], [0, 1, 83, 2, 16, 5], [0, 1, 2, 16, 5, 24], [0, 25, 1, 2, 16, 5], [0, 1, 2, 16, 84, 5], [0, 85, 1, 2, 16, 5], [0, 85, 2, 16, 5], [0, 1, 2, 30, 16, 5], [0, 31, 1, 2, 16, 5], [0, 1, 2, 16, 5, 32], [33, 0, 1, 2, 16, 5], [33, 1, 2, 16, 5], [0, 1, 2, 16, 86, 5], [87, 0, 1, 2, 16, 5], [0, 1, 2, 38, 16, 5], [39, 0, 1, 2, 16, 5], [39, 1, 2, 16, 5], [39, 0, 1, 16, 5], [39, 1, 16, 5], [0, 1, 40, 2, 16, 5], [41, 0, 1, 2, 16, 5], [0, 1, 2, 3, 5, 79], [0, 1, 2, 3, 16, 5, 80], [0, 1, 2, 3, 81, 16, 5], [0, 1, 19, 3, 16, 5], [0, 1, 2, 22, 16, 5], [0, 1, 23, 2, 16, 5], [0, 85, 2, 3, 16, 5], [0, 1, 2, 28, 16, 5], [0, 29, 1, 2, 16, 5], [33, 1, 2, 3, 16, 5], [0, 1, 2, 36, 16, 5], [37, 0, 1, 2, 16, 5], [39, 1, 2, 3, 16, 5], [39, 0, 1, 3, 16, 5], [39, 1, 3, 16, 5], [0, 1, 2, 4, 5, 79], [0, 1, 2, 4, 16, 5, 80], [0, 1, 2, 4, 81, 16, 5], [0, 1, 19, 4, 16, 5], [0, 1, 2, 20, 16, 5], [0, 1, 21, 2, 16, 5], [0, 85, 2, 4, 16, 5], [0, 1, 2, 26, 16, 5], [0, 27, 1, 2, 16, 5], [33, 1, 2, 4, 16, 5], [0, 1, 2, 34, 16, 5], [35, 0, 1, 2, 16, 5], [39, 1, 2, 4, 16, 5], [39, 0, 1, 4, 16, 5], [39, 1, 4, 16, 5], [0, 1, 2, 3, 4, 81, 5], [0, 1, 2, 17, 16, 5], [0, 1, 19, 3, 4, 16, 5], [0, 85, 2, 3, 4, 5], [33, 1, 2, 3, 4, 16, 5], [39, 1, 3, 4, 16, 5], [0, 1, 2, 15, 16, 5], [0, 1, 2, 3, 88, 5], [39, 1, 15, 3, 4, 5], [0, 1, 2, 4, 16, 5, 14], [0, 1, 2, 16, 5, 14], [0, 1, 89, 3, 4, 5], [90, 1, 2, 3, 4, 5], [39, 1, 3, 4, 5, 14], [0, 1, 2, 13, 16, 5], [0, 1, 2, 4, 91, 5], [39, 1, 3, 13, 4, 5], [0, 1, 2, 3, 4, 5, 80], [0, 1, 2, 3, 16, 5, 12], [0, 1, 2, 16, 5, 12], [0, 1, 92, 3, 4, 5], [93, 1, 2, 3, 4, 5], [39, 1, 3, 4, 5, 12], [1, 2, 3, 4, 5, 94], [1, 2, 4, 16, 5, 11], [1, 2, 3, 16, 5, 11], [1, 2, 16, 5, 11], [1, 3, 4, 5, 11, 95], [1, 2, 3, 4, 5, 96], [1, 19, 3, 4, 5, 11], [0, 1, 2, 16, 5, 11], [0, 1, 3, 4, 5, 95], [39, 1, 3, 4, 5, 11], [2, 3, 4, 5, 10, 11], [0, 2, 4, 16, 5, 10], [0, 2, 3, 16, 5, 10], [0, 2, 16, 5, 10], [0, 19, 3, 4, 5, 10], [33, 2, 3, 4, 5, 10], [39, 2, 3, 4, 5, 10], [39, 0, 3, 4, 5, 10], [39, 3, 4, 5, 10], [0, 1, 2, 16, 5, 10], [39, 1, 3, 4, 5, 10], [0, 3, 4, 5, 9, 10], [1, 3, 4, 5, 9, 11], [0, 1, 3, 4, 5, 97], [0, 1, 4, 16, 5, 9], [0, 1, 3, 16, 5, 9], [0, 1, 16, 5, 9], [1, 3, 4, 5, 9, 98], [0, 1, 3, 4, 5, 99], [33, 1, 3, 4, 5, 9], [0, 1, 2, 16, 5, 9], [1, 2, 3, 4, 5, 98], [39, 1, 3, 4, 5, 9], [0, 1, 4, 5, 8, 9], [0, 2, 4, 5, 8, 10], [1, 2, 4, 5, 8, 11], [0, 1, 2, 4, 5, 100], [0, 1, 2, 5, 101, 8], [0, 1, 19, 4, 5, 8], [33, 1, 2, 4, 5, 8], [39, 1, 2, 4, 5, 8], [39, 0, 1, 4, 5, 8], [39, 1, 4, 5, 8], [0, 1, 2, 3, 5, 101], [0, 1, 2, 16, 5, 8], [39, 1, 3, 4, 5, 8], [0, 1, 2, 5, 7, 8], [0, 1, 3, 5, 7, 9], [0, 2, 3, 5, 7, 10], [1, 2, 3, 5, 7, 11], [0, 1, 2, 3, 5, 102], [0, 1, 2, 5, 103, 7], [0, 1, 19, 3, 5, 7], [33, 1, 2, 3, 5, 7], [39, 1, 2, 3, 5, 7], [39, 0, 1, 3, 5, 7], [39, 1, 3, 5, 7], [0, 1, 2, 4, 5, 103], [0, 1, 2, 16, 5, 7], [39, 1, 3, 4, 5, 7], [0, 1, 2, 3, 6, 7], [0, 1, 2, 4, 6, 8], [0, 1, 3, 4, 6, 9], [0, 2, 3, 4, 6, 10], [1, 2, 3, 4, 6, 11], [0, 1, 2, 4, 16, 6], [0, 1, 2, 3, 16, 6], [0, 1, 2, 16, 6], [0, 1, 3, 4, 6, 104], [1, 2, 3, 4, 6, 105], [39, 1, 2, 3, 4, 6], [39, 0, 1, 3, 4, 6], [39, 1, 3, 4, 6], [0, 1, 2, 16, 5, 6], [0, 1, 3, 4, 5, 104], [0, 1, 19, 3, 4, 6], [1, 2, 3, 4, 5, 105], [33, 1, 2, 3, 4, 6], [39, 1, 3, 4, 5, 6]]
def F6 : List (List ℕ) := dec [[1, 3, 4, 5, 106], [1, 3, 4, 5, 107], [1, 3, 4, 5, 108], [0, 1, 2, 16, 5, 109], [0, 1, 2, 16, 5, 110], [0, 1, 16, 5, 104], [1, 2, 16, 5, 105], [1, 3, 4, 6, 106], [1, 3, 4, 6, 107], [1, 3, 4, 6, 108], [0, 1, 2, 16, 6, 109], [0, 1, 2, 16, 110, 6], [0, 1, 16, 6, 104], [1, 2, 16, 6, 105], [0, 1, 2, 5, 111], [39, 1, 4, 5, 103], [39, 1, 3, 6, 7], [39, 1, 5, 103, 7], [39, 1, 3, 5, 102], [0, 1, 2, 5, 112], [39, 1, 3, 5, 101], [39, 1, 4, 6, 8], [39, 1, 5, 7, 8], [39, 1, 5, 101, 8], [39, 1, 4, 5, 100], [1, 3, 4, 5, 113], [1, 2, 16, 5, 98], [0, 1, 16, 6, 9], [1, 16, 5, 9, 98], [0, 1, 16, 5, 99], [0, 1, 16, 5, 97], [39, 3, 4, 6, 10], [39, 3, 5, 7, 10], [39, 4, 5, 8, 10], [0, 2, 16, 6, 10], [0, 16, 5, 9, 10], [0, 2, 16, 5, 114], [1, 3, 4, 5, 115], [0, 1, 16, 5, 95], [1, 2, 16, 6, 11], [1, 16, 5, 9, 11], [2, 16, 5, 10, 11], [1, 16, 5, 11, 95], [1, 2, 16, 5, 96], [1, 2, 16, 5, 94], [116, 1, 3, 4, 5], [0, 1, 92, 16, 5], [93, 1, 2, 16, 5], [39, 1, 4, 91, 5], [117, 1, 3, 4, 5], [0, 1, 89, 16, 5], [90, 1, 2, 16, 5], [0, 1, 2, 16, 5, 80], [39, 1, 3, 88, 5], [39, 1, 3, 4, 5, 80], [39, 1, 3, 16, 5, 12], [39, 1, 4, 16, 5, 14], [0, 85, 2, 16, 5], [33, 85, 2, 3, 4, 5], [39, 85, 3, 4, 5], [0, 85, 19, 3, 4, 5], [0, 1, 2, 3, 4, 5, 118], [0, 1, 2, 81, 16, 5], [0, 1, 19, 3, 4, 81], [33, 1, 2, 3, 4, 81], [39, 1, 3, 4, 81, 5], [39, 1, 4, 16, 6], [39, 1, 16, 5, 7], [39, 4, 16, 5, 10], [39, 1, 16, 5, 12], [39, 1, 13, 16, 5], [0, 85, 2, 16, 5, 12], [33, 85, 2, 4, 16, 5], [39, 85, 4, 16, 5], [0, 85, 19, 4, 16, 5], [0, 1, 2, 4, 16, 5, 118], [0, 1, 19, 4, 81, 16], [0, 85, 2, 4, 81, 5], [33, 1, 2, 4, 81, 16], [39, 1, 4, 81, 16, 5], [39, 1, 4, 16, 5, 80], [39, 1, 4, 5, 79], [39, 1, 3, 16, 6], [39, 1, 16, 5, 8], [39, 3, 16, 5, 10], [39, 1, 16, 5, 14], [39, 1, 15, 16, 5], [0, 85, 2, 16, 5, 14], [33, 85, 2, 3, 16, 5], [39, 85, 3, 16, 5], [0, 85, 19, 3, 16, 5], [0, 1, 2, 3, 16, 5, 118], [0, 1, 19, 3, 81, 16], [0, 85, 2, 3, 81, 5], [33, 1, 2, 3, 81, 16], [39, 1, 3, 81, 16, 5], [39, 1, 3, 16, 5, 80], [39, 1, 3, 5, 79], [0, 1, 119, 2, 5], [39, 1, 16, 5, 6], [39, 1, 16, 6], [39, 1, 16, 5, 10], [39, 16, 5, 10], [39, 1, 16, 120, 5], [121, 39, 1, 16, 5], [39, 0, 1, 16, 6], [39, 0, 16, 5, 10], [39, 1, 16, 5, 11], [39, 1, 2, 16, 6], [39, 1, 16, 5, 9], [39, 2, 16, 5, 10], [39, 87, 1, 16, 5], [0, 1, 2, 16, 122], [0, 1, 123, 16, 5], [0, 124, 2, 16, 5], [39, 1, 16, 86, 5], [33, 1, 2, 16, 6], [33, 1, 16, 5, 9], [33, 2, 16, 5, 10], [33, 1, 2, 16, 125, 5], [126, 33, 1, 2, 16, 5], [87, 33, 1, 2, 16, 5], [0, 1, 2, 16, 125, 5], [0, 1, 2, 127, 5], [0, 85, 2, 16, 5, 6], [0, 85, 2, 16, 6], [0, 85, 16, 5, 9], [0, 2, 16, 5, 128], [85, 2, 16, 5, 11], [0, 85, 2, 16, 5, 129], [0, 130, 85, 2, 16, 5], [33, 0, 85, 2, 16, 5], [33, 85, 2, 16, 5], [87, 0, 85, 2, 5], [39, 85, 2, 16, 5], [39, 0, 85, 16, 5], [39, 85, 16, 5], [0, 1, 2, 16, 5, 129], [33, 85, 1, 2, 16, 5], [39, 85, 1, 16, 5], [0, 1, 2, 16, 131, 5], [33, 1, 2, 16, 84, 5], [39, 1, 16, 84, 5], [0, 85, 25, 2, 16, 5], [0, 1, 2, 132, 5], [0, 85, 83, 2, 5], [33, 1, 83, 2, 16, 5], [39, 1, 83, 16, 5], [0, 1, 2, 16, 133], [0, 134, 2, 16, 5], [135, 1, 2, 16, 5], [39, 1, 16, 82, 5], [0, 1, 19, 16, 6], [0, 19, 16, 5, 10], [1, 19, 16, 5, 11], [0, 1, 19, 16, 136, 5], [0, 1, 137, 19, 16, 5], [0, 1, 19, 16, 84, 5], [0, 85, 1, 19, 16, 5], [0, 85, 19, 16, 5], [87, 0, 1, 19, 16, 5], [0, 1, 83, 19, 16, 5], [0, 1, 2, 16, 136, 5], [0, 85, 19, 2, 16, 5], [0, 1, 2, 81, 16, 6], [0, 1, 2, 81, 16, 5, 118], [0, 1, 2, 16, 5, 118], [0, 1, 81, 16, 5, 9], [0, 2, 81, 16, 5, 10], [1, 2, 81, 16, 5, 11], [0, 1, 19, 81, 16, 5], [0, 1, 19, 2, 81, 16], [0, 1, 19, 81, 16], [0, 85, 2, 81, 16, 5], [0, 85, 1, 2, 81, 5], [0, 85, 2, 81, 5], [33, 1, 2, 81, 16, 5], [33, 0, 1, 2, 81, 16], [33, 1, 2, 81, 16], [39, 1, 2, 81, 16, 5], [39, 0, 1, 81, 16, 5], [39, 1, 81, 16, 5], [0, 1, 2, 16, 5, 138], [0, 1, 2, 16, 80, 6], [0, 1, 16, 5, 80, 9], [0, 2, 16, 5, 80, 10], [1, 2, 16, 5, 80, 11], [0, 1, 139, 16, 5, 80], [0, 1, 139, 16, 5], [0, 1, 19, 16, 5, 80], [0, 1, 83, 2, 5, 80], [0, 140, 2, 16, 5, 80], [0, 140, 2, 16, 5], [0, 25, 1, 2, 16, 80], [0, 1, 2, 84, 5, 80], [0, 85, 2, 16, 5, 80], [141, 1, 2, 16, 5, 80], [141, 1, 2, 16, 5], [33, 1, 2, 16, 5, 80], [87, 0, 1, 2, 5, 80], [39, 1, 2, 16, 5, 80], [39, 0, 1, 16, 5, 80], [39, 1, 16, 5, 80], [0, 1, 2, 6, 79], [0, 1, 5, 79, 9], [0, 2, 5, 79, 10], [1, 2, 5, 79, 11], [0, 1, 2, 5, 79, 142], [0, 1, 2, 5, 143, 79], [0, 1, 19, 5, 79], [0, 2, 5, 79, 144], [33, 1, 2, 5, 79], [39, 1, 2, 5, 79], [39, 0, 1, 5, 79], [39, 1, 5, 79], [0, 1, 2, 16, 5, 6, 79], [0, 1, 2, 16, 5, 142], [0, 1, 2, 16, 5, 143], [0, 1, 2, 5, 80, 79], [0, 1, 2, 81, 5, 79], [0, 1, 19, 16, 5, 79], [0, 2, 16, 5, 144], [0, 85, 2, 5, 79], [33, 1, 2, 16, 5, 79], [39, 1, 16, 5, 79], [39, 1, 17, 16, 5], [39, 1, 16, 5, 18], [78, 1, 2, 16, 5], [48, 1, 2, 16, 5], [39, 1, 19, 16, 5], [48, 1, 3, 4, 6], [48, 1, 3, 5, 7], [48, 1, 4, 5, 8], [48, 3, 4, 5, 10], [1, 3, 4, 5, 145], [48, 1, 3, 4, 16, 5], [48, 1, 4, 16, 5], [48, 1, 3, 16, 5], [48, 1, 16, 5], [48, 0, 1, 16, 5], [48, 1, 19, 16, 5], [33, 1, 19, 16, 5], [0, 25, 1, 19, 16], [0, 1, 16, 5, 77], [39, 1, 20, 16, 5], [76, 1, 2, 16, 5], [39, 1, 21, 16, 5], [39, 1, 75, 4, 5], [39, 1, 22, 16, 5], [74, 1, 2, 16, 5], [39, 1, 23, 16, 5], [39, 1, 3, 73, 5], [39, 1, 16, 5, 24], [72, 1, 2, 16, 5], [0, 1, 71, 16, 5], [146, 1, 3, 4, 5], [0, 1, 2, 147, 5], [39, 1, 70, 4, 5], [0, 1, 2, 148, 5], [39, 1, 3, 69, 5], [39, 25, 1, 16, 5], [33, 25, 1, 2, 16], [48, 25, 1, 3, 4], [39, 1, 68, 4, 5], [0, 1, 2, 149, 5], [39, 1, 3, 67, 5], [39, 1, 26, 16, 5], [39, 27, 1, 16, 5], [39, 1, 66, 4, 5], [39, 1, 28, 16, 5], [39, 29, 1, 16, 5], [39, 1, 3, 65, 5], [39, 1, 30, 16, 5], [64, 1, 2, 16, 5], [0, 1, 2, 150, 5], [39, 1, 63, 4, 5], [0, 1, 2, 151, 5], [39, 1, 62, 3, 5], [0, 1, 2, 61, 16], [39, 1, 61, 3, 4], [39, 31, 1, 16, 5], [39, 1, 16, 5, 32], [0, 1, 60, 16, 5], [39, 33, 1, 16, 5], [48, 1, 3, 4, 5], [48, 33, 1, 16, 5], [1, 2, 16, 5, 59], [39, 1, 34, 16, 5], [0, 1, 58, 16, 5], [39, 35, 1, 16, 5], [39, 1, 57, 4, 5], [39, 1, 36, 16, 5], [0, 1, 56, 16, 5], [0, 1, 2, 16, 5], [39, 37, 1, 16, 5], [39, 1, 3, 55, 5], [39, 1, 38, 16, 5], [1, 2, 16, 5, 46], [41, 39, 1, 16, 5], [39, 1, 40, 16, 5], [0, 1, 16, 5, 46], [54, 39, 1, 16, 5], [39, 1, 53, 16, 5], [39, 1, 152, 3, 4], [39, 1, 153, 3, 5], [39, 1, 154, 4, 5], [52, 39, 1, 16, 5], [39, 1, 3, 4, 155], [39, 1, 3, 156, 5], [39, 1, 51, 16, 5], [50, 39, 1, 16, 5], [39, 1, 3, 4, 157], [39, 1, 158, 4, 5], [39, 1, 49, 16, 5], [48, 39, 1, 16, 5], [39, 1, 16, 5, 47], [1, 3, 4, 6, 46], [1, 3, 5, 7, 46], [1, 4, 5, 8, 46], [3, 4, 5, 10, 46], [1, 3, 4, 5, 159], [1, 4, 16, 5, 46], [1, 3, 16, 5, 46], [1, 16, 5, 46], [39, 1, 16, 5, 46], [0, 1, 45, 16, 5], [39, 1, 3, 4, 5], [0, 1, 2, 160, 5], [39, 1, 44, 4, 5], [0, 1, 2, 161, 5], [39, 1, 43, 3, 5], [0, 1, 42, 2, 16], [39, 1, 42, 3, 4]]
def F5 : List (List ℕ) := dec [[39, 1, 161, 5], [39, 1, 160, 5], [1, 16, 5, 159], [39, 1, 162, 16, 5], [39, 1, 16, 163, 5], [39, 1, 16, 157], [39, 1, 16, 155], [39, 1, 164, 5], [39, 1, 165, 5], [39, 1, 152, 16], [39, 1, 166, 5], [39, 1, 42, 16], [39, 1, 151, 5], [39, 1, 150, 5], [39, 1, 61, 16], [39, 1, 149, 5], [39, 1, 148, 5], [39, 1, 147, 5], [146, 1, 16, 5], [48, 25, 1, 16], [48, 1, 16, 163, 5], [167, 48, 1, 16, 5], [1, 16, 5, 145], [48, 1, 16, 5], [33, 2, 16, 5, 144], [39, 16, 5, 144], [0, 19, 16, 5, 144], [48, 1, 16, 5, 79], [0, 2, 5, 80, 144], [0, 85, 2, 5, 143], [39, 1, 16, 5, 143], [0, 1, 19, 16, 142], [33, 1, 2, 16, 142], [39, 1, 16, 5, 142], [0, 1, 2, 16, 6, 143], [0, 2, 16, 5, 6, 144], [1, 5, 79, 46], [33, 2, 5, 79, 144], [39, 5, 79, 144], [0, 19, 5, 79, 144], [48, 1, 5, 79], [39, 1, 5, 143, 79], [0, 1, 19, 79, 142], [0, 2, 5, 144, 142], [33, 1, 2, 79, 142], [39, 1, 5, 79, 142], [39, 1, 5, 80, 79], [1, 16, 5, 80, 46], [39, 1, 16, 47, 80], [141, 85, 2, 16, 5], [39, 25, 1, 16, 80], [33, 140, 2, 16, 5], [39, 140, 16, 5], [141, 140, 2, 16, 5], [39, 140, 16, 5, 80], [0, 140, 19, 16, 5], [48, 1, 16, 5, 80], [0, 85, 139, 16, 5], [168, 1, 16, 5], [0, 140, 139, 16, 5], [168, 1, 16, 5, 80], [0, 1, 2, 80, 6, 79], [39, 1, 16, 5, 138], [39, 1, 81, 5, 79], [1, 81, 16, 5, 46], [48, 39, 1, 81, 16], [33, 1, 2, 81, 79], [1, 2, 81, 16, 59], [48, 33, 1, 81, 16], [39, 33, 1, 81, 16], [0, 1, 19, 81, 79], [0, 1, 81, 16, 77], [48, 1, 19, 81, 16], [48, 0, 1, 81, 16], [48, 1, 81, 16], [39, 1, 19, 81, 16], [48, 1, 2, 81, 16], [33, 1, 19, 81, 16], [48, 1, 81, 16, 5], [0, 1, 2, 16, 169, 118], [0, 1, 2, 5, 170, 118], [0, 1, 19, 16, 5, 118], [0, 1, 19, 2, 16, 118], [0, 1, 19, 16, 118], [0, 85, 2, 16, 5, 118], [0, 85, 1, 2, 5, 118], [0, 85, 2, 5, 118], [33, 1, 2, 16, 5, 118], [33, 0, 1, 2, 16, 118], [33, 1, 2, 16, 118], [39, 1, 2, 16, 5, 118], [39, 0, 1, 16, 5, 118], [39, 1, 16, 5, 118], [0, 1, 19, 81, 16, 118], [0, 85, 2, 81, 5, 118], [33, 1, 2, 81, 16, 118], [39, 1, 81, 16, 5, 118], [0, 85, 19, 2, 81], [39, 1, 16, 136, 5], [0, 85, 19, 5, 79], [0, 85, 16, 5, 77], [0, 85, 19, 81, 5], [0, 85, 19, 81, 16], [0, 85, 19, 81], [48, 85, 19, 16, 5], [0, 85, 1, 19, 81], [0, 85, 137, 19, 5], [48, 1, 137, 16, 5], [0, 171, 19, 16, 5], [48, 1, 16, 136, 5], [1, 19, 81, 16, 11], [0, 19, 81, 16, 10], [0, 1, 19, 16, 6, 79], [39, 134, 16, 5], [39, 1, 16, 133], [39, 1, 83, 5, 80], [48, 1, 83, 16, 5], [0, 85, 83, 19, 5], [39, 1, 132, 5], [0, 85, 25, 19, 16], [39, 1, 84, 5, 80], [48, 1, 16, 84, 5], [0, 1, 2, 16, 5, 172], [0, 1, 19, 16, 131], [33, 1, 2, 16, 131], [39, 1, 16, 131, 5], [39, 85, 1, 81, 5], [39, 85, 25, 16, 5], [33, 85, 1, 2, 81], [33, 85, 25, 2, 16], [48, 85, 1, 16, 5], [39, 1, 16, 5, 129], [39, 85, 5, 79], [85, 16, 5, 46], [39, 85, 16, 5, 80], [39, 85, 81, 16, 5], [39, 85, 81, 5], [39, 85, 16, 5, 47], [48, 39, 85, 16, 5], [39, 0, 85, 81, 5], [39, 85, 2, 81, 5], [39, 85, 19, 16, 5], [39, 85, 83, 5], [87, 0, 85, 19, 5], [33, 85, 2, 5, 79], [85, 2, 16, 5, 59], [33, 85, 2, 81, 5], [33, 85, 2, 81, 16], [33, 85, 2, 81], [33, 85, 19, 16, 5], [33, 85, 83, 2, 5], [48, 85, 2, 16, 5], [48, 33, 85, 16, 5], [48, 85, 16, 5], [33, 0, 85, 2, 81], [39, 33, 85, 16, 5], [48, 0, 85, 16, 5], [0, 130, 85, 19, 16], [33, 130, 85, 2, 16], [39, 130, 85, 16, 5], [0, 85, 2, 81, 129], [0, 85, 173, 16, 5], [174, 85, 2, 16, 5], [39, 85, 16, 5, 129], [85, 2, 81, 5, 11], [85, 19, 16, 5, 11], [0, 2, 81, 5, 128], [0, 19, 16, 5, 128], [33, 2, 16, 5, 128], [39, 16, 5, 128], [0, 85, 81, 5, 9], [0, 85, 2, 5, 6, 79], [0, 85, 2, 81, 6], [0, 85, 19, 16, 6], [39, 1, 127, 5], [39, 1, 16, 125, 5], [87, 33, 85, 2, 5], [126, 33, 85, 2, 5], [48, 126, 1, 16, 5], [33, 175, 2, 16, 5], [48, 1, 16, 125, 5], [33, 2, 81, 16, 10], [33, 1, 81, 16, 9], [33, 85, 16, 5, 9], [33, 1, 2, 16, 6, 79], [33, 85, 2, 16, 6], [39, 124, 16, 5], [39, 1, 16, 122], [39, 87, 1, 5, 80], [39, 87, 85, 5], [48, 87, 1, 16, 5], [121, 39, 1, 5, 80], [121, 39, 85, 5], [48, 121, 1, 16, 5], [39, 1, 16, 176], [39, 1, 177, 16], [39, 178, 16, 5], [39, 5, 79, 10], [16, 5, 10, 46], [39, 16, 5, 80, 10], [39, 81, 16, 5, 10], [48, 16, 5, 10], [39, 1, 6, 79], [1, 16, 6, 46], [39, 85, 16, 6], [39, 1, 16, 5, 6, 79], [39, 1, 16, 80, 6], [39, 1, 81, 16, 6], [39, 85, 16, 5, 6], [48, 1, 16, 6], [39, 1, 119, 5], [48, 1, 3, 81, 16], [0, 1, 19, 3, 16, 118], [0, 85, 2, 3, 5, 118], [33, 1, 2, 3, 16, 118], [39, 1, 3, 16, 5, 118], [0, 85, 19, 3, 81], [39, 85, 3, 81, 5], [33, 85, 2, 3, 81], [48, 85, 3, 16, 5], [39, 85, 16, 5, 14], [48, 1, 4, 81, 16], [0, 1, 19, 4, 16, 118], [0, 85, 2, 4, 5, 118], [33, 1, 2, 4, 16, 118], [39, 1, 4, 16, 5, 118], [0, 85, 19, 4, 81], [39, 85, 4, 81, 5], [33, 85, 2, 4, 81], [48, 85, 4, 16, 5], [39, 85, 16, 5, 12], [48, 1, 3, 4, 81], [0, 1, 19, 81, 16], [33, 1, 2, 81, 16], [39, 1, 81, 16, 5], [0, 1, 2, 16, 5, 118], [0, 1, 19, 3, 4, 118], [33, 1, 2, 3, 4, 118], [39, 1, 3, 4, 5, 118], [48, 85, 3, 4, 5], [0, 85, 2, 81, 5], [0, 85, 19, 16, 5], [33, 85, 2, 16, 5], [39, 85, 16, 5], [39, 1, 16, 5, 80], [90, 85, 2, 16, 5], [0, 85, 89, 16, 5], [117, 1, 16, 5], [39, 1, 16, 5], [93, 85, 2, 16, 5], [0, 85, 92, 16, 5], [116, 1, 16, 5], [1, 16, 5, 115], [0, 2, 5, 80, 114], [0, 19, 16, 5, 114], [33, 2, 16, 5, 114], [39, 16, 5, 114], [39, 16, 6, 10], [1, 16, 5, 113], [39, 1, 5, 112], [39, 1, 5, 111], [39, 1, 16, 110, 6], [0, 85, 2, 6, 109], [39, 1, 16, 6, 109], [1, 16, 6, 108], [1, 16, 6, 107], [1, 16, 6, 106], [0, 1, 2, 5, 110, 79], [0, 1, 19, 16, 110], [33, 1, 2, 16, 110], [39, 1, 16, 5, 110], [0, 85, 2, 5, 109], [39, 1, 16, 5, 109], [1, 16, 5, 108], [1, 16, 5, 107], [1, 16, 5, 106]]
def F4 : List (List ℕ) := dec [[1, 16, 106, 109], [0, 85, 2, 5, 118], [39, 1, 16, 5, 118], [39, 85, 81, 5], [33, 1, 2, 16, 118], [33, 85, 2, 81], [0, 1, 19, 16, 118], [0, 85, 19, 81], [48, 1, 3, 4, 118], [116, 85, 16, 5], [33, 85, 2, 4, 118], [39, 85, 4, 5, 118], [0, 85, 19, 4, 118], [48, 1, 4, 16, 118], [48, 85, 4, 81], [117, 85, 16, 5], [33, 85, 2, 3, 118], [39, 85, 3, 5, 118], [0, 85, 19, 3, 118], [48, 1, 3, 16, 118], [48, 85, 3, 81], [48, 1, 16, 110], [39, 85, 5, 109], [85, 16, 5, 106], [1, 16, 80, 106], [39, 1, 5, 110, 79], [1, 16, 5, 106, 79], [39, 85, 6, 109], [85, 16, 6, 106], [48, 16, 5, 114], [39, 5, 80, 114], [33, 1, 2, 110, 79], [48, 175, 16, 5], [179, 85, 16, 5], [0, 85, 173, 81], [174, 85, 2, 81], [48, 85, 16, 6], [48, 16, 5, 128], [48, 130, 85, 16], [48, 126, 85, 5], [33, 85, 81, 9], [33, 2, 81, 128], [33, 85, 2, 6, 79], [48, 87, 85, 5], [48, 121, 85, 5], [39, 85, 81, 6], [39, 81, 5, 128], [39, 85, 81, 129], [39, 85, 5, 6, 79], [0, 1, 19, 16, 172], [33, 1, 2, 16, 172], [39, 1, 16, 5, 172], [48, 1, 16, 131], [48, 85, 83, 5], [0, 1, 19, 110, 79], [48, 171, 16, 5], [48, 85, 137, 5], [0, 19, 81, 128], [85, 19, 81, 11], [0, 85, 19, 6, 79], [33, 85, 2, 81, 118], [39, 85, 81, 5, 118], [0, 85, 19, 81, 118], [0, 85, 2, 129, 118], [33, 85, 2, 5, 118], [33, 0, 85, 2, 118], [33, 85, 2, 118], [39, 85, 2, 5, 118], [39, 0, 85, 5, 118], [39, 85, 5, 118], [33, 85, 1, 2, 118], [39, 85, 1, 5, 118], [33, 85, 2, 16, 118], [39, 85, 16, 5, 118], [0, 85, 19, 16, 118], [0, 85, 1, 19, 118], [0, 85, 19, 118], [0, 85, 19, 2, 118], [0, 85, 19, 5, 118], [0, 1, 19, 170, 118], [33, 1, 2, 170, 118], [39, 1, 5, 170, 118], [0, 85, 2, 169, 118], [39, 1, 16, 169, 118], [48, 1, 16, 5, 118], [48, 85, 81, 5], [33, 1, 19, 16, 118], [33, 85, 19, 81], [48, 1, 2, 16, 118], [48, 85, 2, 81], [39, 1, 19, 16, 118], [39, 85, 19, 81], [48, 1, 81, 16, 118], [48, 1, 16, 118], [48, 81, 16, 10], [48, 85, 81, 16], [48, 85, 1, 81], [48, 85, 81], [48, 0, 1, 16, 118], [48, 0, 85, 81], [48, 1, 19, 16, 118], [48, 85, 19, 81], [0, 85, 81, 77], [39, 33, 1, 16, 118], [39, 33, 85, 81], [48, 33, 1, 16, 118], [48, 33, 85, 81], [85, 2, 81, 59], [48, 39, 1, 16, 118], [48, 39, 85, 81], [85, 81, 5, 46], [168, 140, 16, 5], [48, 140, 16, 5], [168, 85, 16, 5], [39, 1, 80, 6, 79], [48, 1, 79, 142], [0, 19, 144, 142], [39, 5, 144, 142], [33, 2, 144, 142], [48, 5, 79, 144], [0, 2, 5, 110, 144], [39, 1, 16, 6, 143], [0, 85, 2, 6, 143], [39, 85, 5, 143], [0, 2, 80, 6, 144], [0, 2, 5, 180], [48, 1, 16, 6, 79], [48, 1, 16, 142], [48, 1, 81, 79], [48, 85, 5, 79], [0, 19, 16, 6, 144], [39, 16, 5, 6, 144], [39, 5, 80, 144], [33, 2, 16, 6, 144], [48, 16, 5, 144], [48, 1, 81, 16], [48, 85, 16, 5], [1, 81, 16, 145], [85, 16, 5, 145], [167, 48, 85, 5], [48, 1, 81, 163], [48, 181, 16, 5], [48, 85, 25, 16], [39, 1, 16, 5, 182], [39, 85, 162, 5], [1, 16, 80, 159], [85, 16, 5, 159]]
def F3 : List (List ℕ) := dec [[39, 85, 5, 182], [48, 181, 81], [48, 16, 6, 144], [39, 5, 180], [0, 2, 6, 180], [48, 144, 142], [39, 80, 6, 144], [85, 81, 145], [48, 1, 163, 118], [48, 1, 170, 118], [48, 85, 19, 118], [48, 85, 16, 118], [48, 85, 1, 118], [39, 85, 169, 118], [48, 39, 85, 118], [39, 85, 19, 118], [48, 85, 2, 118], [48, 33, 85, 118], [48, 85, 118], [39, 33, 85, 118], [48, 0, 85, 118], [33, 85, 19, 118], [48, 85, 5, 118], [0, 85, 2, 183], [48, 85, 81, 118], [0, 19, 110, 144], [48, 1, 16, 172], [39, 85, 6, 143], [39, 85, 129, 118], [48, 81, 128], [48, 85, 6, 79], [174, 85, 2, 118], [0, 85, 173, 118], [179, 85, 81], [33, 2, 110, 144], [1, 16, 106, 143], [16, 5, 106, 144], [39, 5, 110, 144], [1, 80, 106, 79], [85, 5, 106, 79], [48, 1, 110, 79], [1, 16, 184], [48, 85, 3, 118], [48, 85, 4, 118], [48, 85, 81], [48, 1, 16, 118], [0, 85, 19, 118], [33, 85, 2, 118], [39, 85, 5, 118], [85, 106, 109]]
def F2 : List (List ℕ) := dec [[1, 184, 79], [179, 85, 118], [85, 106, 143], [39, 85, 183], [48, 85, 118], [48, 1, 185], [80, 106, 144], [39, 6, 180], [48, 110, 144], [48, 181, 118]]
def F1 : List (List ℕ) := dec [[106, 180], [184, 144]]
theorem expand_split (k c : ℕ) (L : List (List ℕ)) (g : List ℕ → Bool)
    (h1 : (expand k (L.take c)).all g = true) (h2 : (expand k (L.drop c)).all g = true) :
    (expand k L).all g = true := by
  have e : expand k L = expand k (L.take c) ++ expand k (L.drop c) := by
    unfold expand
    rw [← List.flatMap_append, List.take_append_drop]
  rw [e, List.all_append, h1, h2]; rfl

def lv (k : ℕ) (F G : List (List ℕ)) : Bool :=
  (F.all fun ws => !(ws == [GoalE])) && (expand k F).all (fun c => memL c G)

theorem lv_sound (k : ℕ) (F G : List (List ℕ)) (h : lv (k + 1) F G = true)
    (hG : G.all (fun ws => !nopt (k + 1) ws) = true) : F.all (fun ws => !nopt (k + 2) ws) = true := by
  simp only [lv, Bool.and_eq_true] at h
  apply expand_refute k F h.1
  rw [List.all_eq_true]; intro c hc
  exact List.all_eq_true.mp hG c (memL_mem c G (List.all_eq_true.mp h.2 c hc))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem leaf : F1.all (fun c => !nopt 1 c) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl8 : lv 8 ROOTS F8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl7 : lv 7 F8 F7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ng6 : F7.all (fun ws => !(ws == [GoalE])) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl6paa : (expand 6 ((F7.take 116).take 58)).all (fun x => memL x F6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl6pab : (expand 6 ((F7.take 116).drop 58)).all (fun x => memL x F6) = true := by decide +kernel
theorem lvl6pa : (expand 6 (F7.take 116)).all (fun x => memL x F6) = true :=
  expand_split 6 58 (F7.take 116) _ lvl6paa lvl6pab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl6pba : (expand 6 ((F7.drop 116).take 58)).all (fun x => memL x F6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl6pbb : (expand 6 ((F7.drop 116).drop 58)).all (fun x => memL x F6) = true := by decide +kernel
theorem lvl6pb : (expand 6 (F7.drop 116)).all (fun x => memL x F6) = true :=
  expand_split 6 58 (F7.drop 116) _ lvl6pba lvl6pbb
theorem lvl6p : (expand 6 F7).all (fun x => memL x F6) = true :=
  expand_split 6 116 F7 _ lvl6pa lvl6pb
theorem lvl6 : lv 6 F7 F6 = true := by
  simp only [lv, Bool.and_eq_true]
  exact ⟨ng6, lvl6p⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ng5 : F6.all (fun ws => !(ws == [GoalE])) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5paa : (expand 5 ((F6.take 166).take 83)).all (fun x => memL x F5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5pab : (expand 5 ((F6.take 166).drop 83)).all (fun x => memL x F5) = true := by decide +kernel
theorem lvl5pa : (expand 5 (F6.take 166)).all (fun x => memL x F5) = true :=
  expand_split 5 83 (F6.take 166) _ lvl5paa lvl5pab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5pba : (expand 5 ((F6.drop 166).take 83)).all (fun x => memL x F5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5pbb : (expand 5 ((F6.drop 166).drop 83)).all (fun x => memL x F5) = true := by decide +kernel
theorem lvl5pb : (expand 5 (F6.drop 166)).all (fun x => memL x F5) = true :=
  expand_split 5 83 (F6.drop 166) _ lvl5pba lvl5pbb
theorem lvl5p : (expand 5 F6).all (fun x => memL x F5) = true :=
  expand_split 5 166 F6 _ lvl5pa lvl5pb
theorem lvl5 : lv 5 F6 F5 = true := by
  simp only [lv, Bool.and_eq_true]
  exact ⟨ng5, lvl5p⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ng4 : F5.all (fun ws => !(ws == [GoalE])) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl4pa : (expand 4 (F5.take 138)).all (fun x => memL x F4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl4pb : (expand 4 (F5.drop 138)).all (fun x => memL x F4) = true := by decide +kernel
theorem lvl4p : (expand 4 F5).all (fun x => memL x F4) = true :=
  expand_split 4 138 F5 _ lvl4pa lvl4pb
theorem lvl4 : lv 4 F5 F4 = true := by
  simp only [lv, Bool.and_eq_true]
  exact ⟨ng4, lvl4p⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl3 : lv 3 F4 F3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl2 : lv 2 F3 F2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl1 : lv 1 F2 F1 = true := by decide +kernel
theorem roots_chain : ROOTS.all (fun l => !nopt 9 l) = true := by
  have s1 := lv_sound 0 F2 F1 lvl1 leaf
  have s2 := lv_sound 1 F3 F2 lvl2 s1
  have s3 := lv_sound 2 F4 F3 lvl3 s2
  have s4 := lv_sound 3 F5 F4 lvl4 s3
  have s5 := lv_sound 4 F6 F5 lvl5 s4
  have s6 := lv_sound 5 F7 F6 lvl6 s5
  have s7 := lv_sound 6 F8 F7 lvl7 s6
  have s8 := lv_sound 7 ROOTS F8 lvl8 s7
  exact s8

lemma roots_ok : ROOTS.all (fun l => !nopt 9 l) = true := roots_chain
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP GoalE 9 l.toFinset := by
  intro l hl hnd hlive; have h1 := nopt_complete 9 l hnd hlive
  have h2 := List.all_eq_true.mp roots_ok l hl; rw [h1] at h2; exact Bool.noConfusion h2

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 9)
    (hn : cntN C.gates ≤ 1)
    (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = f x) : False := by
  have hbh : ∀ x ∈ INP2P, bhv x = x := fun x hx => Nat.beq_eq.mp (List.all_eq_true.mp hINP2P_bh x hx)
  have hdp : ∀ x ∈ INP2P, dpt x = 0 := fun x hx => Nat.beq_eq.mp (List.all_eq_true.mp hINP2P_dp x hx)
  have hnoG : ∀ e ∈ INP2P.toFinset, bhv e ≠ M60 := by
    intro e he hm
    have h := List.all_eq_true.mp hINP2P_ng e (List.mem_toFinset.mp he)
    rw [hm] at h; simp at h
  have hinv : ∀ i, avT INP2P.toFinset (beh X2P i) 0 := by
    intro i
    by_cases h : i < 6
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨beh X2P i, List.mem_toFinset.mpr hmem, hbh _ hmem, Or.inl (hdp _ hmem)⟩)
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X2P) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X2P; rw [List.map_map]
    apply List.map_congr_left; intro p _
    exact hrep p
  have hb := build_mono (to_buildT C.gates hF 6 X2P 0 INP2P.toFinset hX2P_wlen hX2P_len
    hnoG (Nat.zero_le _) hn (fun _ => rfl) hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := INP2P.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ INP2P.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP GoalE 9 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 9 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : okRoot l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (10)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ ROOTS := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hlive'

end CircP
end PEqualNP.Outside.L_meta_135856

theorem PEqualNP.Outside.L_meta_135856 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 9 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (9259542261992836096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, hfan, _, hsz, hnc, hev⟩
  exact PEqualNP.Outside.L_meta_135856.refute_core C
    (fun g hg => ⟨(hfan g hg).1, (hfan g hg).2, by simp [PEqualNP.Outside.L_meta_135856.NT]⟩)
    (le_of_eq hsz) hnc hev
