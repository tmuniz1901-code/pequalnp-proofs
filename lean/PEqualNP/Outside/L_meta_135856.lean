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
def tU0 (s t : ℕ) : ℕ := Bool.rec (Bool.rec (Bool.rec INV s (Nat.beq s t)) s (Nat.beq t 0)) t (Nat.beq s 0)
def tU (s t : ℕ) : ℕ := Bool.rec (tU0 s t) INV (Nat.beq s DM || Nat.beq t DM)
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

lemma hDM0 : DM ≠ 0 := by decide +kernel

lemma tU0_spec (s t : ℕ) : tU0 s t = if s = 0 then t else if t = 0 then s else if s = t then s else INV := by
  unfold tU0
  by_cases h1 : s = 0
  · rw [if_pos h1, beqT h1] <;> rfl
  · rw [if_neg h1, beqF h1]
    by_cases h2 : t = 0
    · rw [if_pos h2, beqT h2] <;> rfl
    · rw [if_neg h2, beqF h2]
      by_cases h3 : s = t
      · rw [if_pos h3, beqT h3] <;> rfl
      · rw [if_neg h3, beqF h3] <;> rfl

lemma tU_spec (s t : ℕ) : tU s t =
    if s = DM ∨ t = DM then INV else if s = 0 then t else if t = 0 then s else if s = t then s else INV := by
  unfold tU
  by_cases h : s = DM ∨ t = DM
  · have hb : (Nat.beq s DM || Nat.beq t DM) = true := by
      rcases h with h | h
      · rw [beqT h] <;> rfl
      · rw [beqT h, Bool.or_true]
    rw [if_pos h, hb] <;> rfl
  · have hb : (Nat.beq s DM || Nat.beq t DM) = false := by
      rw [beqF (fun e => h (Or.inl e)), beqF (fun e => h (Or.inr e))] <;> rfl
    rw [if_neg h, hb, tU0_spec] <;> rfl

lemma tU_comm (s t : ℕ) : tU s t = tU t s := by
  rw [tU_spec, tU_spec]; split_ifs <;> omega

lemma tU_in {s t H : ℕ} (hH : H ≠ DM) (hs : s = 0 ∨ s = H) (ht : t = 0 ∨ t = H) :
    tU s t = 0 ∨ tU s t = H := by
  have h0 := hDM0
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
    avT av (M2 ^^^ x) 0 ∨ ((M2 ^^^ x) < DM ∧ bstepE av (mkE (M2 ^^^ x) (tgd (M2 ^^^ x) (M2 ^^^ x)))) := by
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
        refine ⟨lt_of_le_of_ne (le_DM_of_low hlow) hz1, Or.inr ⟨e, he, ?_⟩⟩
        unfold uopP; simp only [hnt, ↓reduceIte]
        refine Finset.mem_filter.mpr ⟨?_, okE_mkE hlow hz0 hz1 (le_DM_of_low hlow)⟩
        rw [Finset.mem_singleton, eNot_mkE, hb, hd0, tN_zero]

lemma and_caseT (av : Finset ℕ) {x y H : ℕ} (hx : avT av x H) (hy : avT av y H)
    (hxl : ∀ r, 2 * P ≤ r → x.testBit r = false) (hyl : ∀ r, 2 * P ≤ r → y.testBit r = false)
    (hH : H < DM) :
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
            have hin := tU_in (Nat.ne_of_lt hH) hd1 hd2
            refine ⟨tU (dpt e1) (dpt e2), hin, Or.inl ⟨e1, he1, e2, he2, he, ?_⟩⟩
            unfold bopP
            refine Finset.mem_filter.mpr ⟨?_, okE_mkE hlow hz0 hz1 (by rcases hin with h | h <;> omega)⟩
            rw [eAnd_mkE, hb1, hb2]; simp

lemma or_caseT (av : Finset ℕ) {x y H : ℕ} (hx : avT av x H) (hy : avT av y H)
    (hxl : ∀ r, 2 * P ≤ r → x.testBit r = false) (hyl : ∀ r, 2 * P ≤ r → y.testBit r = false)
    (hH : H < DM) :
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
            have hin := tU_in (Nat.ne_of_lt hH) hd1 hd2
            refine ⟨tU (dpt e1) (dpt e2), hin, Or.inl ⟨e1, he1, e2, he2, he, ?_⟩⟩
            unfold bopP
            refine Finset.mem_filter.mpr ⟨?_, okE_mkE hlow hz0 hz1 (by rcases hin with h | h <;> omega)⟩
            rw [eOr_mkE, hb1, hb2]; simp

theorem gate_stepT {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (av : Finset ℕ) (H : ℕ) (hH : H < DM)
    (hinv : ∀ i, avT av (beh W i) H)
    (g : Gate) (hg : okGateN g) (hnot : g.op = GateOp.not → H = 0) :
    ∃ z H', beh (W.map (fun w => step w g)) L = z ∧ H' < DM ∧ (H' = H ∨ H = 0) ∧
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
      W.length = 2 * P → (∀ e ∈ av, bhv e ≠ M60) → H < DM → cntN gs ≤ 1 → (0 < cntN gs → H = 0) →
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

lemma hINV : INV = DM + 1 := rfl

lemma low_M60 : ∀ r, 2 * P ≤ r → M60.testBit r = false := fun r hr => by
  rw [testBit_M60]; simp only [decide_eq_false_iff_not]; omega

lemma dpt_GoalE : dpt GoalE = DM := by rw [hGoalE_def, dpt_mkE _ _ low_M60]

lemma tgd_valid {x u : ℕ} (h : tgd x u ≤ DM) : u ≤ DM := by
  unfold tgd at h; rw [brec] at h
  split_ifs at h with hc
  · simp only [Bool.and_eq_true] at hc; exact Nat.ble_eq.mp hc.2
  · exact h

lemma tU_DM_left (t : ℕ) : tU DM t = INV := by rw [tU_spec]; simp

lemma tU_DM_right (s : ℕ) : tU s DM = INV := by rw [tU_spec]; simp

lemma bop_info {a b z : ℕ} (hz : z ∈ bopP a b) :
    tU (dpt a) (dpt b) ≤ DM ∧ (bhv z ≠ M60 → dpt z = tU (dpt a) (dpt b)) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  obtain ⟨hz1, _, _, hd⟩ := hz
  rcases hz1 with rfl | rfl
  · have hlow : ∀ r, 2 * P ≤ r → (bhv a &&& bhv b).testBit r = false := fun r hr => by
      rw [Nat.testBit_land, bhv_low a r hr]; rfl
    rw [eAnd_mkE, dpt_mkE _ _ hlow] at hd
    refine ⟨tgd_valid hd, fun hne => ?_⟩
    rw [eAnd_mkE, bhv_mkE _ _ hlow] at hne
    rw [eAnd_mkE, dpt_mkE _ _ hlow, tgd_ne hne]
  · have hlow : ∀ r, 2 * P ≤ r → (bhv a ||| bhv b).testBit r = false := fun r hr => by
      rw [Nat.testBit_lor, bhv_low a r hr, bhv_low b r hr]; rfl
    rw [eOr_mkE, dpt_mkE _ _ hlow] at hd
    refine ⟨tgd_valid hd, fun hne => ?_⟩
    rw [eOr_mkE, bhv_mkE _ _ hlow] at hne
    rw [eOr_mkE, dpt_mkE _ _ hlow, tgd_ne hne]

lemma uop_ok {a z : ℕ} (hz : z ∈ uopP a) : bhv z ≠ 0 ∧ bhv z ≠ M2 ∧ dpt z ≤ DM := by
  unfold uopP at hz; split at hz
  · exact (Finset.mem_filter.mp hz).2
  · simp at hz

lemma uop_info {a z : ℕ} (hz : z ∈ uopP a) : dpt a = 0 ∧ (bhv z ≠ M60 → dpt z = bhv z) := by
  have hd := (uop_ok hz).2.2
  unfold uopP at hz; split at hz
  · simp only [Finset.mem_filter, Finset.mem_singleton] at hz
    obtain ⟨rfl, _⟩ := hz
    have hlow : ∀ r, 2 * P ≤ r → (M2 ^^^ bhv a).testBit r = false := fun r hr => by
      have h2 : ¬ r < 2 * P := by omega
      rw [Nat.testBit_xor, testBit_M2, bhv_low a r hr]; simp [h2]
    rw [eNot_mkE, dpt_mkE _ _ hlow] at hd
    have hv := tgd_valid hd
    have ha0 : dpt a = 0 := by
      by_contra hne
      unfold tN at hv; rw [beqF hne] at hv; change DM + 1 ≤ DM at hv; omega
    refine ⟨ha0, fun hne => ?_⟩
    rw [eNot_mkE, bhv_mkE _ _ hlow] at hne
    rw [eNot_mkE, dpt_mkE _ _ hlow, bhv_mkE _ _ hlow, tgd_ne hne, ha0, tN_zero]
  · simp at hz

lemma bop_goal_l {b z : ℕ} (hz : z ∈ bopP GoalE b) : False := by
  have h := (bop_info hz).1; rw [dpt_GoalE, tU_DM_left, hINV] at h; omega

lemma bop_goal_r {a z : ℕ} (hz : z ∈ bopP a GoalE) : False := by
  have h := (bop_info hz).1; rw [dpt_GoalE, tU_DM_right, hINV] at h; omega

lemma uop_goal {z : ℕ} (hz : z ∈ uopP GoalE) : False := by
  have h := (uop_info hz).1; rw [dpt_GoalE] at h; exact hDM0 h

lemma goal_of_bop {a b z : ℕ} (hz : z ∈ bopP a b) (hg : bhv z = M60) : z = GoalE := by
  have hv := (bop_info hz).1
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl
  · have hlow : ∀ r, 2 * P ≤ r → (bhv a &&& bhv b).testBit r = false := fun r hr => by
      rw [Nat.testBit_land, bhv_low a r hr]; rfl
    rw [eAnd_mkE, bhv_mkE _ _ hlow] at hg
    rw [eAnd_mkE, hg, tgd_goal hv, hGoalE_def]
  · have hlow : ∀ r, 2 * P ≤ r → (bhv a ||| bhv b).testBit r = false := fun r hr => by
      rw [Nat.testBit_lor, bhv_low a r hr, bhv_low b r hr]; rfl
    rw [eOr_mkE, bhv_mkE _ _ hlow] at hg
    rw [eOr_mkE, hg, tgd_goal hv, hGoalE_def]

lemma goal_of_uop {a z : ℕ} (hz : z ∈ uopP a) (hg : bhv z = M60) : z = GoalE := by
  have ha0 := (uop_info hz).1
  unfold uopP at hz; split at hz
  · simp only [Finset.mem_filter, Finset.mem_singleton] at hz
    obtain ⟨rfl, _⟩ := hz
    have hlow : ∀ r, 2 * P ≤ r → (M2 ^^^ bhv a).testBit r = false := fun r hr => by
      have h2 : ¬ r < 2 * P := by omega
      rw [Nat.testBit_xor, testBit_M2, bhv_low a r hr]; simp [h2]
    rw [eNot_mkE, bhv_mkE _ _ hlow] at hg
    rw [eNot_mkE, ha0, tN_zero, hg, tgd_goal (le_DM_of_low low_M60), hGoalE_def]
  · simp at hz

theorem goal_alone : ∀ (k : ℕ) (s : Finset ℕ), live bopP uopP GoalE k s → GoalE ∈ s → s = {GoalE} := by
  intro k; induction k with
  | zero => intro s h _; exact h
  | succ k ih =>
    intro s h hg
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨a, ha, z, hz, hout, rest, hs, tail⟩
    · exact ih s skip hg
    · have hga : a ≠ GoalE := fun he => by subst he; exact bop_goal_l hz
      have hgb : b ≠ GoalE := fun he => by subst he; exact bop_goal_r hz
      have hgr : GoalE ∈ rest := by
        rw [hs] at hg; simp only [Finset.mem_insert] at hg
        rcases hg with h | h | h
        · exact absurd h.symm hga
        · exact absurd h.symm hgb
        · exact h
      have h2 := ih _ tail (Finset.mem_insert_of_mem hgr)
      have hzg : z = GoalE := by
        have hm : z ∈ insert z rest := Finset.mem_insert_self z rest
        rw [h2] at hm; exact Finset.mem_singleton.mp hm
      exfalso; apply hout; rw [hs, hzg]; simp [hgr]
    · have hga : a ≠ GoalE := fun he => by subst he; exact uop_goal hz
      have hgr : GoalE ∈ rest := by
        rw [hs] at hg; simp only [Finset.mem_insert] at hg
        rcases hg with h | h
        · exact absurd h.symm hga
        · exact h
      have h2 := ih _ tail (Finset.mem_insert_of_mem hgr)
      have hzg : z = GoalE := by
        have hm : z ∈ insert z rest := Finset.mem_insert_self z rest
        rw [h2] at hm; exact Finset.mem_singleton.mp hm
      exfalso; apply hout; rw [hs, hzg]; simp [hgr]

theorem compat_live : ∀ (k : ℕ) (s : Finset ℕ), live bopP uopP GoalE k s →
    ∀ e1 ∈ s, ∀ e2 ∈ s, dpt e1 = 0 ∨ dpt e2 = 0 ∨ dpt e1 = dpt e2 := by
  intro k; induction k with
  | zero =>
    intro s h e1 he1 e2 he2
    change s = {GoalE} at h; subst h
    rw [Finset.mem_singleton] at he1 he2; subst he1; subst he2; right; right; rfl
  | succ k ih =>
    intro s h
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨a, ha, z, hz, hout, rest, hs, tail⟩
    · exact ih s skip
    · have hI := ih _ tail
      have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
      obtain ⟨hv, hdz⟩ := bop_info hz
      have hsp := tU_spec (dpt a) (dpt b)
      have hINV' := hINV
      by_cases hzg : bhv z = M60
      · have hzG : z = GoalE := goal_of_bop hz hzg
        have h2 := goal_alone k _ tail (by rw [hzG]; exact Finset.mem_insert_self _ _)
        have hr : ∀ x ∈ rest, False := by
          intro x hx
          have hm : x ∈ insert z rest := Finset.mem_insert_of_mem hx
          rw [h2, Finset.mem_singleton] at hm
          apply hzr; rw [hzG, ← hm]; exact hx
        intro e1 he1 e2 he2
        rw [hs] at he1 he2
        simp only [Finset.mem_insert] at he1 he2
        rcases he1 with rfl | rfl | he1
        · rcases he2 with rfl | rfl | he2
          · right; right; rfl
          · split_ifs at hsp <;> omega
          · exact (hr _ he2).elim
        · rcases he2 with rfl | rfl | he2
          · split_ifs at hsp <;> omega
          · right; right; rfl
          · exact (hr _ he2).elim
        · exact (hr _ he1).elim
      · have hdz' := hdz hzg
        have hmap : ∀ e ∈ s, dpt e = 0 ∨ ∃ w ∈ insert z rest, dpt e = dpt w := by
          intro e he; rw [hs] at he
          rcases Finset.mem_insert.mp he with rfl | he
          · split_ifs at hsp <;>
              first
              | exact Or.inl (by omega)
              | exact Or.inr ⟨z, Finset.mem_insert_self _ _, by omega⟩
          · rcases Finset.mem_insert.mp he with rfl | he
            · split_ifs at hsp <;>
                first
                | exact Or.inl (by omega)
                | exact Or.inr ⟨z, Finset.mem_insert_self _ _, by omega⟩
            · exact Or.inr ⟨e, Finset.mem_insert_of_mem he, rfl⟩
        intro e1 he1 e2 he2
        rcases hmap e1 he1 with h1 | ⟨w1, hw1, h1⟩
        · exact Or.inl h1
        · rcases hmap e2 he2 with h2 | ⟨w2, hw2, h2⟩
          · exact Or.inr (Or.inl h2)
          · rcases hI w1 hw1 w2 hw2 with h3 | h3 | h3 <;> omega
    · have hI := ih _ tail
      have ha0 := (uop_info hz).1
      intro e1 he1 e2 he2
      rw [hs] at he1 he2
      rcases Finset.mem_insert.mp he1 with rfl | he1
      · exact Or.inl ha0
      · rcases Finset.mem_insert.mp he2 with rfl | he2
        · exact Or.inr (Or.inl ha0)
        · exact hI e1 (Finset.mem_insert_of_mem he1) e2 (Finset.mem_insert_of_mem he2)

lemma zmono_of_goal {z : ℕ} (hg : bhv z = M60) (r : ℕ) (hr : r < P) :
    z.testBit r = true ∧ z.testBit (P + r) = false := by
  have hr1 : r < 2 * P := by omega
  have hr2 : P + r < 2 * P := by omega
  have e1 : z.testBit r = (bhv z).testBit r := by rw [testBit_bhv]; simp [hr1]
  have e2 : z.testBit (P + r) = (bhv z).testBit (P + r) := by rw [testBit_bhv]; simp [hr2]
  rw [e1, e2, hg, testBit_M60, testBit_M60]
  constructor
  · simp [hr]
  · simp only [decide_eq_false_iff_not]; omega

theorem hclaim : ∀ (k : ℕ) (s : Finset ℕ), live bopP uopP GoalE k s → ∀ h : ℕ, h ≠ 0 → h ≠ DM →
    (∀ e ∈ s, dpt e = 0 ∨ dpt e = h) → (∃ e ∈ s, dpt e = h) →
    ∀ r < P, (h.testBit r = true ∧ h.testBit (P + r) = false) ∨
      ∃ w ∈ s, w.testBit r = true ∧ w.testBit (P + r) = false := by
  intro k; induction k with
  | zero =>
    intro s hl h _ hD _ hex
    change s = {GoalE} at hl; subst hl
    obtain ⟨e, he, hde⟩ := hex
    rw [Finset.mem_singleton] at he; subst he
    rw [dpt_GoalE] at hde; exact absurd hde.symm hD
  | succ k ih =>
    intro s hl h h0 hD hall hex r hr
    rcases hl with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨a, ha, z, hz, hout, rest, hs, tail⟩
    · exact ih s skip h h0 hD hall hex r hr
    · have hrs : rest ⊆ s := by rw [hs]; intro x hx; simp [hx]
      by_cases hzg : bhv z = M60
      · rcases bopP_mon r hr a b z hz (zmono_of_goal hzg r hr) with h1 | h1
        · exact Or.inr ⟨a, ha, h1⟩
        · exact Or.inr ⟨b, hb, h1⟩
      · obtain ⟨hv, hdz⟩ := bop_info hz
        have hdz' := hdz hzg
        have hsp := tU_spec (dpt a) (dpt b)
        have hINV' := hINV
        have hta := hall a ha
        have htb := hall b hb
        have hzt : dpt z = 0 ∨ dpt z = h := by split_ifs at hsp <;> omega
        have hall' : ∀ e ∈ insert z rest, dpt e = 0 ∨ dpt e = h := by
          intro e he; rcases Finset.mem_insert.mp he with rfl | he
          · exact hzt
          · exact hall e (hrs he)
        have hex' : ∃ e ∈ insert z rest, dpt e = h := by
          obtain ⟨e, he, hde⟩ := hex
          rw [hs] at he
          rcases Finset.mem_insert.mp he with rfl | he
          · exact ⟨z, Finset.mem_insert_self _ _, by split_ifs at hsp <;> omega⟩
          · rcases Finset.mem_insert.mp he with rfl | he
            · exact ⟨z, Finset.mem_insert_self _ _, by split_ifs at hsp <;> omega⟩
            · exact ⟨e, Finset.mem_insert_of_mem he, hde⟩
        rcases ih _ tail h h0 hD hall' hex' r hr with hm | ⟨w, hw, hwm⟩
        · exact Or.inl hm
        · rcases Finset.mem_insert.mp hw with rfl | hw'
          · rcases bopP_mon r hr a b _ hz hwm with h1 | h1
            · exact Or.inr ⟨a, ha, h1⟩
            · exact Or.inr ⟨b, hb, h1⟩
          · exact Or.inr ⟨w, hrs hw', hwm⟩
    · have hrs : rest ⊆ s := by rw [hs]; intro x hx; simp [hx]
      obtain ⟨ha0, hdz⟩ := uop_info hz
      obtain ⟨e, he, hde⟩ := hex
      have her : e ∈ rest := by
        rw [hs] at he; rcases Finset.mem_insert.mp he with rfl | he
        · rw [ha0] at hde; exact absurd hde.symm h0
        · exact he
      by_cases hzg : bhv z = M60
      · exfalso
        have hzG := goal_of_uop hz hzg
        have h2 := goal_alone k _ tail (by rw [hzG]; exact Finset.mem_insert_self _ _)
        have hm : e ∈ insert z rest := Finset.mem_insert_of_mem her
        rw [h2, Finset.mem_singleton] at hm
        rw [hm, dpt_GoalE] at hde; exact hD hde.symm
      · have hdz' := hdz hzg
        have hz0 : bhv z ≠ 0 := (uop_ok hz).1
        have hzh : bhv z = h := by
          by_contra hne
          have hc := compat_live k _ tail z (Finset.mem_insert_self _ _) e (Finset.mem_insert_of_mem her)
          rw [hdz', hde] at hc
          rcases hc with h1 | h1 | h1
          · exact hz0 h1
          · exact h0 h1
          · exact hne h1
        have hall' : ∀ e ∈ insert z rest, dpt e = 0 ∨ dpt e = h := by
          intro e' he'; rcases Finset.mem_insert.mp he' with rfl | he'
          · right; rw [hdz', hzh]
          · exact hall e' (hrs he')
        have hex' : ∃ e ∈ insert z rest, dpt e = h := ⟨z, Finset.mem_insert_self _ _, by rw [hdz', hzh]⟩
        rcases ih _ tail h h0 hD hall' hex' r hr with hm | ⟨w, hw, hwm⟩
        · exact Or.inl hm
        · rcases Finset.mem_insert.mp hw with hwz | hw'
          · left
            rw [hwz] at hwm
            have hr1 : r < 2 * P := by omega
            have hr2 : P + r < 2 * P := by omega
            rw [← hzh, testBit_bhv, testBit_bhv]
            simp [hr1, hr2, hwm.1, hwm.2]
          · exact Or.inr ⟨w, hrs hw', hwm⟩

def cmpT (s t : ℕ) : Bool := Bool.rec (Bool.rec (Nat.beq s t) true (Nat.beq t 0)) true (Nat.beq s 0)

lemma cmpT_true {s t : ℕ} (h : s = 0 ∨ t = 0 ∨ s = t) : cmpT s t = true := by
  unfold cmpT
  by_cases hs : s = 0
  · rw [beqT hs] <;> rfl
  · rw [beqF hs]
    by_cases ht : t = 0
    · rw [beqT ht] <;> rfl
    · rw [beqF ht]
      have hst : s = t := by omega
      rw [beqT hst] <;> rfl

def okWith (t : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun e _ ih => Bool.rec false ih (cmpT t (dpt e))) ws

lemma okWith_true : ∀ (ws : List ℕ) (t : ℕ), (∀ e ∈ ws, t = 0 ∨ dpt e = 0 ∨ t = dpt e) → okWith t ws = true := by
  intro ws; induction ws with
  | nil => intro _ _; rfl
  | cons e rest ih =>
    intro t h
    change Bool.rec (motive := fun _ => Bool) false (okWith t rest) (cmpT t (dpt e)) = true
    rw [cmpT_true (h e (List.mem_cons.mpr (Or.inl rfl)))]
    exact ih t (fun e' he' => h e' (List.mem_cons.mpr (Or.inr he')))

def tagsOK (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun e rest ih => Bool.rec false ih (okWith (dpt e) rest)) ws

lemma tagsOK_true : ∀ ws : List ℕ, (∀ e1 ∈ ws, ∀ e2 ∈ ws, dpt e1 = 0 ∨ dpt e2 = 0 ∨ dpt e1 = dpt e2) →
    tagsOK ws = true := by
  intro ws; induction ws with
  | nil => intro _; rfl
  | cons e rest ih =>
    intro h
    change Bool.rec (motive := fun _ => Bool) false (tagsOK rest) (okWith (dpt e) rest) = true
    rw [okWith_true rest (dpt e) (fun e' he' => h e (List.mem_cons.mpr (Or.inl rfl)) e' (List.mem_cons.mpr (Or.inr he')))]
    exact ih (fun e1 h1 e2 h2 => h e1 (List.mem_cons.mpr (Or.inr h1)) e2 (List.mem_cons.mpr (Or.inr h2)))

def foldT (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun e _ ih => Bool.rec ih (dpt e) (Nat.beq ih 0)) ws

lemma foldT_cons (e : ℕ) (rest : List ℕ) :
    foldT (e :: rest) = if foldT rest = 0 then dpt e else foldT rest := by
  change Bool.rec (motive := fun _ => ℕ) (foldT rest) (dpt e) (Nat.beq (foldT rest) 0) = _
  by_cases h : foldT rest = 0
  · rw [beqT h, if_pos h]
  · rw [beqF h, if_neg h]

lemma foldT_mem : ∀ ws : List ℕ, foldT ws = 0 ∨ ∃ e ∈ ws, dpt e = foldT ws := by
  intro ws; induction ws with
  | nil => left; rfl
  | cons e rest ih =>
    rw [foldT_cons]
    by_cases h : foldT rest = 0
    · rw [if_pos h]; right; exact ⟨e, List.mem_cons.mpr (Or.inl rfl), rfl⟩
    · rw [if_neg h]
      rcases ih with h1 | ⟨e', he', hde'⟩
      · exact absurd h1 h
      · right; exact ⟨e', List.mem_cons.mpr (Or.inr he'), hde'⟩

lemma foldT_all : ∀ ws : List ℕ, (∀ e1 ∈ ws, ∀ e2 ∈ ws, dpt e1 = 0 ∨ dpt e2 = 0 ∨ dpt e1 = dpt e2) →
    ∀ e ∈ ws, dpt e = 0 ∨ dpt e = foldT ws := by
  intro ws; induction ws with
  | nil => intro _ e he; exact absurd he (by simp)
  | cons x rest ih =>
    intro hc e he
    have hc' : ∀ e1 ∈ rest, ∀ e2 ∈ rest, dpt e1 = 0 ∨ dpt e2 = 0 ∨ dpt e1 = dpt e2 :=
      fun e1 h1 e2 h2 => hc e1 (List.mem_cons.mpr (Or.inr h1)) e2 (List.mem_cons.mpr (Or.inr h2))
    rw [foldT_cons]
    rcases List.mem_cons.mp he with rfl | he'
    · by_cases h : foldT rest = 0
      · rw [if_pos h]; right; rfl
      · rw [if_neg h]
        rcases foldT_mem rest with h1 | ⟨e', he', hde'⟩
        · exact absurd h1 h
        · rcases hc e (List.mem_cons.mpr (Or.inl rfl)) e' (List.mem_cons.mpr (Or.inr he')) with h2 | h2 | h2
          · left; exact h2
          · exact absurd (hde' ▸ h2) h
          · right; rw [h2, hde']
    · by_cases h : foldT rest = 0
      · rw [if_pos h]
        rcases ih hc' e he' with h1 | h1
        · left; exact h1
        · left; rw [h1, h]
      · rw [if_neg h]; exact ih hc' e he'

def hOK (ws : List ℕ) : Bool :=
  Bool.rec (Bool.rec (Nat.beq (Nat.lor (ncuts false ws) (nsep0 (foldT ws))) M60) true (Nat.beq (foldT ws) DM))
    true (Nat.beq (foldT ws) 0)

lemma hOK_true {ws : List ℕ}
    (h : foldT ws = 0 ∨ foldT ws = DM ∨ Nat.lor (ncuts false ws) (nsep0 (foldT ws)) = M60) : hOK ws = true := by
  unfold hOK
  by_cases h0 : foldT ws = 0
  · rw [beqT h0] <;> rfl
  · rw [beqF h0]
    by_cases h1 : foldT ws = DM
    · rw [beqT h1] <;> rfl
    · rw [beqF h1]
      rcases h with h | h | h
      · exact absurd h h0
      · exact absurd h h1
      · rw [beqT h] <;> rfl

lemma hOK_of_live {k : ℕ} {ws : List ℕ} (hl : live bopP uopP GoalE k ws.toFinset) : hOK ws = true := by
  have hc : ∀ e1 ∈ ws, ∀ e2 ∈ ws, dpt e1 = 0 ∨ dpt e2 = 0 ∨ dpt e1 = dpt e2 :=
    fun e1 h1 e2 h2 => compat_live k _ hl e1 (List.mem_toFinset.mpr h1) e2 (List.mem_toFinset.mpr h2)
  apply hOK_true
  by_cases hf0 : foldT ws = 0
  · exact Or.inl hf0
  · by_cases hfD : foldT ws = DM
    · exact Or.inr (Or.inl hfD)
    · right; right
      have hall := foldT_all ws hc
      have hex : ∃ e ∈ ws.toFinset, dpt e = foldT ws := by
        rcases foldT_mem ws with h0 | ⟨e0, he0, hde0⟩
        · exact absurd h0 hf0
        · exact ⟨e0, List.mem_toFinset.mpr he0, hde0⟩
      apply Nat.eq_of_testBit_eq; intro r
      rw [lor_eq, Nat.testBit_lor, testBit_ncuts, testBit_M60]
      by_cases hr : r < P
      · simp only [hr, decide_true]
        rcases hclaim k _ hl (foldT ws) hf0 hfD (fun e he => hall e (List.mem_toFinset.mp he)) hex r hr with
          hm | ⟨w, hw, hwm⟩
        · have h1 : (nsep0 (foldT ws)).testBit r = true := by rw [testBit_nsep0]; simp [hr, hm.1, hm.2]
          rw [h1]; simp
        · have h1 : (ws.any fun w => (nsep false w).testBit r) = true := List.any_eq_true.mpr
            ⟨w, List.mem_toFinset.mp hw, by
              change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hwm.1, hwm.2]⟩
          rw [h1]; simp
      · simp only [hr, decide_false]
        have h1 : (nsep0 (foldT ws)).testBit r = false := by rw [testBit_nsep0]; simp [hr]
        have h2 : (ws.any fun w => (nsep false w).testBit r) = false := by
          cases hh : ws.any (fun w => (nsep false w).testBit r)
          · rfl
          · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hh
            change (nsep0 w).testBit r = true at hw; rw [testBit_nsep0] at hw; simp [hr] at hw
        rw [h1, h2]; rfl

def keepC (ws : List ℕ) : Bool := Bool.rec false (hOK ws) (tagsOK ws)

lemma keepC_of_live {k : ℕ} {ws : List ℕ} (hl : live bopP uopP GoalE k ws.toFinset) : keepC ws = true := by
  have hc : ∀ e1 ∈ ws, ∀ e2 ∈ ws, dpt e1 = 0 ∨ dpt e2 = 0 ∨ dpt e1 = dpt e2 :=
    fun e1 h1 e2 h2 => compat_live k _ hl e1 (List.mem_toFinset.mpr h1) e2 (List.mem_toFinset.mpr h2)
  unfold keepC; rw [tagsOK_true ws hc]; exact hOK_of_live hl

def filtK (L : List (List ℕ)) : List (List ℕ) :=
  List.rec (motive := fun _ => List (List ℕ)) [] (fun c _ ih => Bool.rec ih (c :: ih) (keepC c)) L

lemma mem_filtK : ∀ (L : List (List ℕ)) (c : List ℕ), c ∈ L → keepC c = true → c ∈ filtK L := by
  intro L; induction L with
  | nil => intro c h _; exact absurd h (by simp)
  | cons x xs ih =>
    intro c h hk
    change c ∈ Bool.rec (motive := fun _ => List (List ℕ)) (filtK xs) (x :: filtK xs) (keepC x)
    rcases List.mem_cons.mp h with hcx | h'
    · rw [← hcx, hk]; exact List.mem_cons.mpr (Or.inl rfl)
    · cases hkx : keepC x
      · exact ih c h' hk
      · exact List.mem_cons.mpr (Or.inr (ih c h' hk))

def lexLt : List ℕ → List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool)
    (fun ys => List.rec (motive := fun _ => Bool) false (fun _ _ _ => true) ys)
    (fun x _ ih ys => List.rec (motive := fun _ => Bool) false
      (fun y ys' _ => Bool.rec (Bool.rec false (ih ys') (Nat.beq x y)) true (Nat.blt x y)) ys)

def eqL : List ℕ → List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool)
    (fun ys => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) ys)
    (fun x _ ih ys => List.rec (motive := fun _ => Bool) false
      (fun y ys' _ => Bool.rec false (ih ys') (Nat.beq x y)) ys)

theorem eqL_eq : ∀ (xs ys : List ℕ), eqL xs ys = true → xs = ys := by
  intro xs; induction xs with
  | nil =>
    intro ys h; cases ys with
    | nil => rfl
    | cons _ _ => change false = true at h; cases h
  | cons x xs ih =>
    intro ys h; cases ys with
    | nil => change false = true at h; cases h
    | cons y ys =>
      change Bool.rec (motive := fun _ => Bool) false (eqL xs ys) (Nat.beq x y) = true at h
      cases hb : Nat.beq x y
      · rw [hb] at h; cases h
      · rw [hb] at h; rw [Nat.beq_eq.mp hb, ih ys h]

def FUEL : ℕ := 1000000

def mergeF : ℕ → List (List ℕ) → List (List ℕ) → List (List ℕ) :=
  Nat.rec (motive := fun _ => List (List ℕ) → List (List ℕ) → List (List ℕ))
    (fun xs ys => xs ++ ys)
    (fun _ ih xs ys =>
      List.rec (motive := fun _ => List (List ℕ)) ys
        (fun x xs' _ => List.rec (motive := fun _ => List (List ℕ)) xs
          (fun y ys' _ => Bool.rec (x :: ih xs' ys) (y :: ih xs ys') (lexLt y x)) ys) xs)

theorem mem_mergeF : ∀ (n : ℕ) (xs ys : List (List ℕ)) (z : List ℕ),
    (z ∈ xs ∨ z ∈ ys) → z ∈ mergeF n xs ys := by
  intro n; induction n with
  | zero => intro xs ys z h; change z ∈ xs ++ ys; exact List.mem_append.mpr h
  | succ n ih =>
    intro xs ys z h
    cases xs with
    | nil =>
      change z ∈ ys
      rcases h with h | h
      · exact absurd h (by simp)
      · exact h
    | cons x xs' =>
      cases ys with
      | nil =>
        change z ∈ x :: xs'
        rcases h with h | h
        · exact h
        · exact absurd h (by simp)
      | cons y ys' =>
        change z ∈ Bool.rec (motive := fun _ => List (List ℕ)) (x :: mergeF n xs' (y :: ys'))
          (y :: mergeF n (x :: xs') ys') (lexLt y x)
        cases hb : lexLt y x
        · change z ∈ x :: mergeF n xs' (y :: ys')
          rcases h with h | h
          · rcases List.mem_cons.mp h with rfl | h'
            · exact List.mem_cons.mpr (Or.inl rfl)
            · exact List.mem_cons.mpr (Or.inr (ih _ _ _ (Or.inl h')))
          · exact List.mem_cons.mpr (Or.inr (ih _ _ _ (Or.inr h)))
        · change z ∈ y :: mergeF n (x :: xs') ys'
          rcases h with h | h
          · exact List.mem_cons.mpr (Or.inr (ih _ _ _ (Or.inl h)))
          · rcases List.mem_cons.mp h with rfl | h'
            · exact List.mem_cons.mpr (Or.inl rfl)
            · exact List.mem_cons.mpr (Or.inr (ih _ _ _ (Or.inr h')))

def flatL (R : List (List (List ℕ))) : List (List ℕ) :=
  List.rec (motive := fun _ => List (List ℕ)) [] (fun r _ ih => r ++ ih) R

def pairGo : List (List (List ℕ)) → List (List ℕ) → Bool → List (List (List ℕ)) :=
  List.rec (motive := fun _ => List (List ℕ) → Bool → List (List (List ℕ)))
    (fun pend has => Bool.rec [] [pend] has)
    (fun r _ ih pend has => Bool.rec (ih r true) (mergeF FUEL pend r :: ih [] false) has)

theorem mem_pairGo : ∀ (runs : List (List (List ℕ))) (pend : List (List ℕ)) (has : Bool) (z : List ℕ),
    (z ∈ flatL runs ∨ (has = true ∧ z ∈ pend)) → z ∈ flatL (pairGo runs pend has) := by
  intro runs; induction runs with
  | nil =>
    intro pend has z h
    rcases h with h | ⟨rfl, h⟩
    · change z ∈ ([] : List (List ℕ)) at h; exact absurd h (by simp)
    · change z ∈ pend ++ []; rw [List.append_nil]; exact h
  | cons r rs ih =>
    intro pend has z h
    cases has
    · change z ∈ flatL (pairGo rs r true)
      apply ih
      rcases h with h | ⟨h, _⟩
      · change z ∈ r ++ flatL rs at h
        rcases List.mem_append.mp h with h | h
        · exact Or.inr ⟨rfl, h⟩
        · exact Or.inl h
      · cases h
    · change z ∈ mergeF FUEL pend r ++ flatL (pairGo rs [] false)
      rcases h with h | ⟨_, h⟩
      · change z ∈ r ++ flatL rs at h
        rcases List.mem_append.mp h with h | h
        · exact List.mem_append.mpr (Or.inl (mem_mergeF _ _ _ _ (Or.inr h)))
        · exact List.mem_append.mpr (Or.inr (ih _ _ _ (Or.inl h)))
      · exact List.mem_append.mpr (Or.inl (mem_mergeF _ _ _ _ (Or.inl h)))

def sortRuns : ℕ → List (List (List ℕ)) → List (List (List ℕ)) :=
  Nat.rec (motive := fun _ => List (List (List ℕ)) → List (List (List ℕ)))
    (fun runs => runs) (fun _ ih runs => ih (pairGo runs [] false))

theorem mem_sortRuns : ∀ (n : ℕ) (runs : List (List (List ℕ))) (z : List ℕ),
    z ∈ flatL runs → z ∈ flatL (sortRuns n runs) := by
  intro n; induction n with
  | zero => intro runs z h; exact h
  | succ n ih => intro runs z h; exact ih _ _ (mem_pairGo _ _ _ _ (Or.inl h))

def singles (L : List (List ℕ)) : List (List (List ℕ)) :=
  List.rec (motive := fun _ => List (List (List ℕ))) [] (fun x _ ih => [x] :: ih) L

theorem mem_singles : ∀ (L : List (List ℕ)) (z : List ℕ), z ∈ L → z ∈ flatL (singles L) := by
  intro L; induction L with
  | nil => intro z h; exact absurd h (by simp)
  | cons x xs ih =>
    intro z h; change z ∈ [x] ++ flatL (singles xs)
    rcases List.mem_cons.mp h with rfl | h'
    · exact List.mem_append.mpr (Or.inl (List.mem_singleton.mpr rfl))
    · exact List.mem_append.mpr (Or.inr (ih z h'))

def dedGo : List (List ℕ) → List ℕ → List (List ℕ) :=
  List.rec (motive := fun _ => List ℕ → List (List ℕ)) (fun _ => [])
    (fun x _ ih prev => Bool.rec (x :: ih x) (ih prev) (eqL x prev))

def dedL (L : List (List ℕ)) : List (List ℕ) :=
  List.rec (motive := fun _ => List (List ℕ)) [] (fun x xs _ => x :: dedGo xs x) L

theorem mem_dedGo : ∀ (xs : List (List ℕ)) (prev z : List ℕ), z ∈ xs → z = prev ∨ z ∈ dedGo xs prev := by
  intro xs; induction xs with
  | nil => intro prev z h; exact absurd h (by simp)
  | cons x xs ih =>
    intro prev z h
    change z = prev ∨ z ∈ Bool.rec (motive := fun _ => List (List ℕ)) (x :: dedGo xs x) (dedGo xs prev) (eqL x prev)
    cases hb : eqL x prev
    · right; change z ∈ x :: dedGo xs x
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons.mpr (Or.inl rfl)
      · rcases ih x z h' with rfl | h''
        · exact List.mem_cons.mpr (Or.inl rfl)
        · exact List.mem_cons.mpr (Or.inr h'')
    · have hx : x = prev := eqL_eq x prev hb
      rcases List.mem_cons.mp h with rfl | h'
      · left; exact hx
      · rcases ih prev z h' with h1 | h1
        · left; exact h1
        · right; change z ∈ dedGo xs prev; exact h1

theorem mem_dedL (L : List (List ℕ)) (z : List ℕ) (h : z ∈ L) : z ∈ dedL L := by
  cases L with
  | nil => exact absurd h (by simp)
  | cons x xs =>
    change z ∈ x :: dedGo xs x
    rcases List.mem_cons.mp h with rfl | h'
    · exact List.mem_cons.mpr (Or.inl rfl)
    · rcases mem_dedGo xs x z h' with rfl | h''
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr h'')

def SORTP : ℕ := 40

def dedupS (L : List (List ℕ)) : List (List ℕ) := dedL (flatL (sortRuns SORTP (singles L)))

theorem mem_dedupS {L : List (List ℕ)} {z : List ℕ} (h : z ∈ L) : z ∈ dedupS L :=
  mem_dedL _ _ (mem_sortRuns _ _ _ (mem_singles _ _ h))

def rowPts : List ℕ := [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62]

def ET : List (List ℕ) := [[0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000, 0xa0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00, 0xaaaa0000aaaa0000, 0xaaaaaaaa00000000, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000, 0xeeeeeeeeeeeeeeee, 0xf000f000f000f000, 0xf0f00000f0f00000, 0xf0f0f0f000000000, 0xfafafafafafafafa, 0xfcfcfcfcfcfcfcfc, 0xff000000ff000000, 0xff00ff0000000000, 0xffaaffaaffaaffaa, 0xffccffccffccffcc, 0xfff0fff0fff0fff0, 0xffff000000000000, 0xffffaaaaffffaaaa, 0xffffccccffffcccc, 0xfffff0f0fffff0f0, 0xffffff00ffffff00, 0xffffffffcccccccc, 0xffffffffaaaaaaaa, 0xfffffffff0f0f0f0, 0xffffffffff00ff00, 0xffffffffffff0000, 0x8080808080808080, 0xa000a000a000a000, 0xa0a00000a0a00000, 0xa0a0a0a000000000, 0xecececececececec, 0xffa0ffa0ffa0ffa0, 0xffffa0a0ffffa0a0, 0xffffffffa0a0a0a0, 0xa8a8a8a8a8a8a8a8, 0xaaa0aaa0aaa0aaa0, 0xaaaaa0a0aaaaa0a0, 0xaaaaaa00aaaaaa00, 0xaaaaaaaa88888888, 0xaaaaaaaaa0a0a0a0, 0xaaaaaaaaaa00aa00, 0xaaaaaaaaaaaa0000, 0xcccccc00cccccc00, 0xe0e0e0e0e0e0e0e0, 0xee00ee00ee00ee00, 0xeeee0000eeee0000, 0xeeeeeeee00000000, 0xf0a0f0a0f0a0f0a0, 0xf0f0a0a0f0f0a0a0, 0xf0f0f000f0f0f000, 0xf0f0f0f0c0c0c0c0, 0xf0f0f0f0a0a0a0a0, 0xf0f0f0f0f000f000, 0xf0f0f0f0f0f00000],
  [0xfc00fc00fc00fc00, 0xfcfc0000fcfc0000, 0xfcfcfcfc00000000, 0xff00ff00cc00cc00, 0xffff0000cccc0000, 0xffffff0000000000, 0xffffffffffffff00, 0xffffaa00ffffaa00, 0xffffcc00ffffcc00, 0xffffccccffff0000, 0xfffff000fffff000, 0xffffff00ffff0000, 0xffaaff00ffaaff00, 0xffccff00ffccff00, 0xffccffccff00ff00, 0xfff0ff00fff0ff00, 0xffffff00ff00ff00, 0xffffffaaffffffaa, 0xffffffccffffffcc, 0xfffffff0fffffff0, 0xffffffffff000000ffffffffff, 0xa0a0a0a080808080, 0xa0a0a0a0a000a000, 0xa0a0a0a0a0a00000, 0xa0a0a000a0a0a000, 0xec00ec00ec00ec00, 0xecec0000ecec0000, 0xecececec00000000, 0xffffffffa000a000, 0xffffffffa0a00000, 0xffffa000ffffa000, 0xffa0ff00ffa0ff00, 0xffffffa0ffffffa0, 0xaaaaaa0000000000, 0xaaaaaaa0aaaaaaa0, 0xffffffaaffffff00, 0xaaaaaaaaaaaaaa00, 0xcccccc0000000000, 0xffffffffcccccc00, 0xcccccc88cccccc88, 0xccccccc0ccccccc0, 0xcccccccccccccc00, 0xeeeeee00eeeeee00, 0xf0f0f00000000000, 0xf0f0f0a0f0f0f0a0, 0xfffffff0ffffff00, 0xf0f0f0f0f0f0f000, 0xfcfcfc00fcfcfc00, 0xffeeff00ffeeff00, 0xfffcff00fffcff00, 0xffffee00ffffee00, 0xfffffc00fffffc00, 0xffffff00cccccc00, 0xffffff00ffccff00, 0xffffff00ffffcc00, 0xffffffaa00000000, 0xffffffcc00000000, 0xfffffff000000000, 0xffffffccffffff00, 0xffffffffff00000000ffffff00, 0x33ffffffff00000033ffffffff, 0xffffffffff000000ff00000000, 0xa0a0a00000000000, 0xffffffa0ffffff00],
  [0xa0a0a0a0a0a0a000, 0xcccccc80cccccc80, 0xececec00ececec00, 0xffecff00ffecff00, 0xffffec00ffffec00, 0xffffffa000000000, 0xffffff00a0a0a000, 0xffffffffa0a0a000, 0xcccccc88cccccc00, 0xaaaaaaaa88888800, 0xf0f0f0f0c0c0c000, 0xccccccc0cccccc00, 0xff5f5f5fff000000ff5f5f5fff, 0xcccccc80cccccc00, 0xa0a0a0a080808000, 0xffffffffff000000ffcccccc00, 0xffffffffff000000a0ffffff00]]

def subWF : ℕ → List (List ℕ) → List (List ℕ) → Bool :=
  Nat.rec (motive := fun _ => List (List ℕ) → List (List ℕ) → Bool)
    (fun xs _ => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) xs)
    (fun _ ih xs ys => List.rec (motive := fun _ => Bool) true
      (fun x xs' _ => List.rec (motive := fun _ => Bool) false
        (fun y ys' _ => Bool.rec (Bool.rec false (ih (x :: xs') ys') (lexLt y x)) (ih xs' ys') (eqL x y)) ys) xs)

theorem subWF_sound : ∀ (n : ℕ) (xs ys : List (List ℕ)), subWF n xs ys = true → ∀ x ∈ xs, x ∈ ys := by
  intro n; induction n with
  | zero =>
    intro xs ys h x hx
    cases xs with
    | nil => exact absurd hx (by simp)
    | cons _ _ => change false = true at h; cases h
  | succ n ih =>
    intro xs ys h x hx
    cases xs with
    | nil => exact absurd hx (by simp)
    | cons x0 xs' =>
      cases ys with
      | nil => change false = true at h; cases h
      | cons y ys' =>
        change Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false (subWF n (x0 :: xs') ys') (lexLt y x0))
          (subWF n xs' ys') (eqL x0 y) = true at h
        cases he : eqL x0 y
        · rw [he] at h
          cases hl : lexLt y x0
          · rw [hl] at h; cases h
          · rw [hl] at h
            exact List.mem_cons.mpr (Or.inr (ih _ _ h x hx))
        · rw [he] at h
          rcases List.mem_cons.mp hx with rfl | hx'
          · rw [eqL_eq _ _ he]; exact List.mem_cons.mpr (Or.inl rfl)
          · exact List.mem_cons.mpr (Or.inr (ih _ _ h x hx'))

def chkLev (k1 : ℕ) (L next : List (List ℕ)) : Bool :=
  L.all (fun ws => !isGoal ws) && subWF FUEL (dedupS (filtK (expand k1 L))) next

theorem lev_sound (j : ℕ) (L next : List (List ℕ)) (h : chkLev (j + 1) L next = true)
    (hn : ∀ ws ∈ next, ws.Nodup → ¬ live bopP uopP GoalE (j + 1) ws.toFinset) :
    ∀ ws ∈ L, ws.Nodup → ¬ live bopP uopP GoalE (j + 2) ws.toFinset := by
  intro ws hws hnd hl
  unfold chkLev at h
  rw [Bool.and_eq_true] at h
  have hng : ws ≠ [GoalE] := by
    intro he
    have h0 := List.all_eq_true.mp h.1 ws hws
    rw [isGoal_eq, he] at h0; simp at h0
  obtain ⟨c, hc, hcn, hcl⟩ := step_kidsL (k := j) hnd hl hng
  have hk : keepC c = true := keepC_of_live hcl
  have hm : c ∈ dedupS (filtK (expand (j + 1) L)) :=
    mem_dedupS (mem_filtK _ c (List.mem_flatMap.mpr ⟨ws, hws, hc⟩) hk)
  exact hn c (subWF_sound _ _ _ h.2 c hm) hcn hcl

theorem base_sound (L : List (List ℕ)) (h : L.all (fun ws => !nopt 1 ws) = true) :
    ∀ ws ∈ L, ws.Nodup → ¬ live bopP uopP GoalE 1 ws.toFinset := by
  intro ws hws hn hl
  have h1 := List.all_eq_true.mp h ws hws
  rw [nopt_complete 1 ws hn hl] at h1; simp at h1

theorem all_app {Q : List ℕ → Prop} {A B : List (List ℕ)} (ha : ∀ ws ∈ A, Q ws) (hb : ∀ ws ∈ B, Q ws) :
    ∀ ws ∈ A ++ B, Q ws := by
  intro ws h
  rcases List.mem_append.mp h with h | h
  · exact ha ws h
  · exact hb ws h

theorem all_nil {Q : List ℕ → Prop} : ∀ ws ∈ ([] : List (List ℕ)), Q ws := by
  intro ws h; exact absurd h (by simp)

def projGo : List ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun r _ ih t => Nat.lor (Bool.rec 0 r (Nat.testBit t 0)) (ih (Nat.shiftRight t 1)))

def RM : List ℕ := (List.range 64).map (fun p => enc (rowPts.map (fun m => Nat.beq m p)))

def M64 : ℕ := 18446744073709551615

def dec (c : ℕ) : ℕ := Nat.lor (projGo RM (Nat.land c M64)) (Nat.shiftLeft (projGo RM (Nat.shiftRight c 64)) SH)

def DE : List (List ℕ) := ET.map (fun g => g.map dec)

def el (i : ℕ) : ℕ := (DE.getD (i / 64) []).getD (i % 64) 0

def Q1_0 : List (List ℕ) := [[0,1,2,3,4,5,6], [7,1,2,3,4,5,6], [7,1,2,4,5,6], [7,2,3,4,5,6], [7,2,4,5,6], [8,1,2,3,4,5,6], [9,1,2,3,4,5,6], [10,1,2,3,4,5,6], [10,2,3,4,5,6], [1,11,2,3,4,5,6], [1,12,2,3,4,5,6], [1,13,2,3,4,5,6], [1,14,2,3,4,5,6], [1,2,15,3,4,5,6], [1,2,16,3,4,5,6], [1,2,17,3,4,5,6], [1,2,18,3,4,5,6], [1,2,18,4,5,6], [1,2,3,19,4,5,6], [1,2,3,20,4,5,6], [1,2,3,21,4,5,6], [1,2,3,22,4,5,6], [1,2,3,4,23,5,6], [1,2,3,4,24,5,6], [1,2,3,4,25,5,6], [1,2,3,4,26,5,6], [1,2,3,4,5,27,6], [1,2,3,4,5,28,6], [1,2,3,4,5,29,6], [1,2,3,4,5,30,6], [1,2,3,4,5,6,31], [1,2,3,4,5,6,32], [1,2,3,4,5,6,33], [1,2,3,4,5,6,34], [1,2,3,4,5,6,35], [1,2,3,4,30,6], [1,2,3,5,30,6], [1,2,3,30,6]]

def C1_0 : List (List ℕ) := Q1_0.map (fun s => s.map el)

def V1 : List (List ℕ) := C1_0

def Q2_0 : List (List ℕ) := [[36,7,2,4,5,6], [0,7,2,4,5,6], [0,1,2,3,30,6], [37,7,2,4,5,6], [38,7,2,4,5,6], [39,7,2,4,5,6], [39,10,2,4,5,6], [39,1,2,4,5,6], [39,2,18,4,5,6], [39,2,3,4,5,6], [39,2,4,5,6], [7,8,2,4,5,6], [7,9,2,4,5,6], [7,10,2,4,5,6], [7,1,2,3,30,6], [7,1,2,4,30,6], [7,1,2,5,30,6], [7,1,2,30,6], [7,11,2,4,5,6], [7,12,2,4,5,6], [7,13,2,4,5,6], [7,14,2,4,5,6], [7,2,40,4,5,6], [7,2,15,4,5,6], [7,2,16,4,5,6], [7,2,17,4,5,6], [7,2,18,4,5,6], [7,2,3,4,30,6], [7,2,3,5,30,6], [7,2,3,30,6], [7,2,19,4,5,6], [7,2,20,4,5,6], [7,2,21,4,5,6], [7,2,22,4,5,6], [7,2,4,41,5,6], [7,2,4,23,5,6], [7,2,4,24,5,6], [7,2,4,25,5,6], [7,2,4,26,5,6], [7,2,4,5,42,6], [7,2,4,5,27,6], [7,2,4,5,28,6], [7,2,4,5,29,6], [7,2,4,5,30,6], [7,2,4,5,6,31], [7,2,4,5,6,43], [7,2,4,5,6,32], [7,2,4,5,6,33], [7,2,4,5,6,34], [7,2,4,5,6,35], [7,2,4,30,6], [7,2,5,30,6], [7,2,30,6], [44,2,3,4,5,6], [8,1,2,3,30,6], [45,2,3,4,5,6], [9,1,2,3,30,6], [46,2,3,4,5,6], [47,1,2,3,30,6], [10,1,2,3,30,6], [10,14,2,3,4,5], [10,2,18,4,5,6], [10,2,3,4,5,30,6], [10,2,3,4,30,6], [10,2,3,5,30,6], [10,2,3,30,6], [48,2,3,4,5,6], [49,2,3,4,5,6], [50,2,3,4,5,6], [51,2,3,4,5,6], [1,11,2,3,30,6], [1,12,2,3,30,6], [1,13,2,3,30,6], [1,52,2,3,30,6], [1,52,3,4,5,6], [1,52,3,4,30,6], [1,52,3,5,30,6], [1,52,3,30,6], [1,14,2,18,4,5], [1,14,2,3,30,6], [1,2,53,4,5,6], [1,2,54,3,5,6], [1,2,55,3,4,6], [1,2,56,3,4,5], [1,2,15,3,30,6], [1,2,16,3,30,6], [1,2,57,4,5,6], [1,2,17,3,30,6], [1,2,58,4,5,6], [1,2,59,3,30,6], [1,2,18,3,30,6], [1,2,18,4,5,30,6], [1,2,18,4,30,6], [1,2,18,5,30,6], [1,2,18,30,6], [1,2,60,4,5,6], [1,2,61,4,5,6], [1,2,62,4,5,6], [1,2,63,4,5,6], [1,2,3,19,30,6]]

def C2_0 : List (List ℕ) := Q2_0.map (fun s => s.map el)

def Q2_1 : List (List ℕ) := [[1,2,3,64,5,6], [1,2,3,65,4,6], [1,2,3,66,4,5], [1,2,3,20,30,6], [1,2,3,21,30,6], [1,2,3,22,30,6], [1,2,3,67,5,6], [1,2,3,4,68,6], [1,2,3,4,5,69,6], [1,2,3,4,5,6,70], [1,2,3,4,71,6], [1,2,3,4,72,6], [1,2,3,4,73,6], [1,2,3,4,74,6], [1,2,3,4,69,30,6], [1,2,3,4,75,6], [1,2,3,4,30,6,35], [1,2,3,4,30,6,70], [1,2,3,76,5,6], [1,2,3,23,30,6], [1,2,3,77,5,6], [1,2,3,78,5,6], [1,2,3,24,30,6], [1,2,3,79,5,6], [1,2,3,25,30,6], [1,2,3,26,30,6], [1,2,3,5,69,30,6], [1,2,3,5,80,6], [1,2,3,5,30,6,34], [1,2,3,5,30,6,70], [1,2,3,27,30,6], [1,2,3,28,30,6], [1,2,3,29,30,6], [1,2,3,69,30,6], [1,2,3,30,81,6], [1,2,3,30,82,6], [1,2,3,30,83,6], [1,2,3,30,6,31], [1,2,3,30,6,32], [1,2,3,30,6,33], [1,2,3,30,6,34], [1,2,3,30,6,35], [1,2,3,30,6,70]]

def C2_1 : List (List ℕ) := Q2_1.map (fun s => s.map el)

def V2 : List (List ℕ) := C2_0 ++ (C2_1)

def Q3_0 : List (List ℕ) := [[36,7,2,30,6], [0,7,2,30,6], [37,7,2,30,6], [38,7,2,30,6], [39,7,2,30,6], [39,10,2,30,6], [39,1,2,30,6], [39,14,2,4,5], [39,2,18,30,6], [39,2,3,30,6], [39,2,4,5,30,6], [39,2,4,5,6], [39,2,4,30,6], [39,2,5,30,6], [39,2,30,6], [85,2,4,5,6], [86,2,4,5,6], [87,2,4,5,6], [88,7,2,30,6], [7,8,2,30,6], [7,9,2,30,6], [7,47,2,30,6], [7,10,2,30,6], [7,1,52,30,6], [7,1,2,69,30,6], [7,1,2,30,6,70], [7,11,2,30,6], [7,12,2,30,6], [7,13,2,30,6], [7,52,2,30,6], [7,52,3,30,6], [7,52,4,5,6], [7,52,4,30,6], [7,52,5,30,6], [7,52,30,6], [7,14,2,30,6], [7,2,89,5,6], [7,2,90,4,6], [7,2,91,4,5], [7,2,40,30,6], [7,2,54,5,6], [7,2,55,4,6], [7,2,56,4,5], [7,2,15,30,6], [7,2,16,30,6], [7,2,17,30,6], [7,2,59,30,6], [7,2,18,30,6], [7,2,3,69,30,6], [7,2,3,30,6,70], [7,2,19,30,6], [7,2,64,5,6], [7,2,65,4,6], [7,2,66,4,5], [7,2,20,30,6], [7,2,21,30,6], [7,2,22,30,6], [7,2,67,5,6], [7,2,4,68,6], [7,2,4,5,69,6], [7,2,4,5,6], [7,2,4,5,6,70], [7,2,4,5,92], [7,2,4,5,93], [7,2,4,94,6], [7,2,4,71,6], [7,2,4,72,6], [7,2,4,73,6], [7,2,4,74,6], [7,2,4,69,30,6], [7,2,4,75,6], [7,2,4,30,6,35], [7,2,4,30,6,70], [7,2,95,5,6], [7,2,41,30,6], [7,2,76,5,6], [7,2,23,30,6], [7,2,77,5,6], [7,2,78,5,6], [7,2,24,30,6], [7,2,79,5,6], [7,2,25,30,6], [7,2,26,30,6], [7,2,5,69,30,6], [7,2,5,80,6], [7,2,5,30,6,34], [7,2,5,30,6,70], [7,2,42,30,6], [7,2,27,30,6], [7,2,28,30,6], [7,2,29,30,6], [7,2,69,30,6], [7,2,30,96,6], [7,2,30,81,6], [7,2,30,82,6], [7,2,30,83,6], [7,2,30,6,31], [7,2,30,6,43], [7,2,30,6,32], [7,2,30,6,33]]

def C3_0 : List (List ℕ) := Q3_0.map (fun s => s.map el)

def Q3_1 : List (List ℕ) := [[7,2,30,6,34], [7,2,30,6,35], [7,2,30,6,70], [44,2,3,30,6], [45,2,3,30,6], [46,2,3,30,6], [97,10,2,3,30,6], [47,10,2,3,30,6], [47,1,52,3,6], [47,1,2,18,30,6], [47,1,2,3,6,70], [98,2,3,30,6], [10,1,52,3,30,6], [10,1,2,3,69,30], [10,52,2,3,30,6], [10,52,3,4,5,6], [10,52,3,4,30,6], [10,52,3,5,30,6], [10,52,3,30,6], [10,14,2,3,30], [10,2,59,3,30,6], [10,2,18,30,6], [10,2,3,4,5,69], [10,2,3,4,69,30], [10,2,3,5,69,30], [10,2,3,69,30], [10,2,3,69,30,6], [10,2,3,30,99,6], [10,2,3,30,82,6], [10,2,3,30,6,70], [48,2,3,30,6], [49,2,3,30,6], [50,2,3,30,6], [51,2,3,30,6], [100,2,3,30,6], [100,2,3,30,6,70], [1,101,52,3,30,6], [1,52,14,3,30,6], [1,52,2,18,30,6], [1,52,2,3,69,6], [1,52,59,3,6], [1,52,18,3,30,6], [1,52,18,4,5,6], [1,52,18,4,30,6], [1,52,18,5,30,6], [1,52,18,30,6], [1,52,3,4,69,6], [1,52,3,5,69,6], [1,52,3,69,30,6], [1,52,3,69,6], [1,52,3,30,6], [1,52,3,30,6,102], [1,52,3,30,6,34], [1,52,3,30,6,35], [1,52,3,30,6,70], [1,103,3,30,6], [1,104,3,30,6], [1,14,2,18,30], [1,14,2,3,30,70], [1,105,3,30,6], [1,105,3,30,6,70], [1,2,53,30,6], [1,2,106,3,6], [1,2,56,3,30], [1,2,57,30,6], [1,2,58,30,6], [1,2,107,18,30,6], [1,2,59,18,30,6], [1,2,59,3,6,70], [1,2,108,30,6], [1,2,18,3,69,30], [1,2,18,4,5,69], [1,2,18,4,69,30], [1,2,18,5,69,30], [1,2,18,69,30], [1,2,18,69,30,6], [1,2,18,30,82,6], [1,2,18,30,109,6], [1,2,18,30,6,70], [1,2,60,30,6], [1,2,61,30,6], [1,2,62,30,6], [1,2,63,30,6], [1,2,110,30,6], [1,2,110,30,6,70], [1,2,3,111,6], [1,2,3,66,30], [1,2,3,4,5,6,84], [1,2,3,4,30,6,84], [1,2,3,112,6], [1,2,3,113,6], [1,2,3,5,30,6,84], [1,2,3,114,6], [1,2,3,115,6], [1,2,3,69,30,6], [1,2,3,69,30,6,84], [1,2,3,116,6], [1,2,3,117,6], [1,2,3,118,6], [1,2,3,30,119]]

def C3_1 : List (List ℕ) := Q3_1.map (fun s => s.map el)

def Q3_2 : List (List ℕ) := [[1,2,3,30,99,6], [1,2,3,30,120,6], [1,2,3,30,121], [1,2,3,30,109,6], [1,2,3,30,6], [1,2,3,30,6,102], [1,2,3,30,6,70], [1,2,3,30,6,84], [1,2,3,122,6], [1,2,3,82,6,70]]

def C3_2 : List (List ℕ) := Q3_2.map (fun s => s.map el)

def V3 : List (List ℕ) := C3_0 ++ (C3_1 ++ (C3_2))

def Q4_0 : List (List ℕ) := [[126,39,2,30,6], [39,88,2,30,6], [39,7,52,30,6], [39,7,2,69,30], [39,97,2,30,6], [39,47,2,30,6], [39,10,52,30,6], [39,10,2,69,30], [39,1,52,30,6], [39,1,2,69,30], [39,52,2,30,6], [39,52,18,30,6], [39,52,3,30,6], [39,52,4,5,6], [39,52,4,30,6], [39,52,5,30,6], [39,52,30,6], [39,14,2,30], [39,2,107,30,6], [39,2,59,30,6], [39,2,18,69,30], [39,2,3,69,30], [39,2,4,5,69], [39,2,4,69,30], [39,2,5,69,30], [39,2,69,30], [39,2,69,30,6], [39,2,30,127,6], [39,2,30,99,6], [39,2,30,82,6], [39,2,30,109,6], [39,2,30,6], [39,2,30,6,70], [85,2,30,6], [86,2,30,6], [87,2,30,6], [88,7,52,6], [88,7,2,6,70], [128,2,30,6], [128,2,30,6,70], [7,47,52,6], [7,47,2,6,70], [7,10,52,30,6], [7,10,2,69,30], [7,1,52,69,6], [7,1,2,30,6,84], [7,101,52,30,6], [7,52,14,30,6], [7,52,2,69,6], [7,52,59,6], [7,52,18,30,6], [7,52,3,69,6], [7,52,4,69,6], [7,52,5,69,6], [7,52,69,30,6], [7,52,69,6], [7,52,30,6], [7,52,30,6,102], [7,52,30,6,43], [7,52,30,6,34], [7,52,30,6,35], [7,52,30,6,70], [7,129,30,6], [7,103,30,6], [7,104,30,6], [7,14,2,30,70], [7,105,30,6], [7,105,30,6,70], [7,2,130,6], [7,2,91,30], [7,2,106,6], [7,2,56,30], [7,2,59,6,70], [7,2,18,69,30], [7,2,3,30,6,84], [7,2,111,6], [7,2,66,30], [7,2,4,5,6,84], [7,2,4,30,6,84], [7,2,131,6], [7,2,112,6], [7,2,113,6], [7,2,5,30,6,84], [7,2,132,6], [7,2,114,6], [7,2,115,6], [7,2,69,30,6], [7,2,69,30,6,84], [7,2,116,6], [7,2,133,30], [7,2,134,30,6], [7,2,117,6], [7,2,118,6], [7,2,30,127,6], [7,2,30,119], [7,2,30,99,6], [7,2,30,120,6], [7,2,30,121], [7,2,30,109,6], [7,2,30,6]]

def C4_0 : List (List ℕ) := Q4_0.map (fun s => s.map el)

def Q4_1 : List (List ℕ) := [[7,2,30,6,102], [7,2,30,6,70], [7,2,30,6,84], [7,2,30,92], [7,2,30,93], [7,2,30,135], [7,2,30,43,70], [7,2,122,6], [7,2,82,6,70], [97,10,52,3,6], [47,10,52,3,6], [47,1,52,18,6], [10,1,52,3,69], [10,1,2,3,30,84], [10,101,52,3,30], [10,52,14,3,30], [10,52,2,3,69], [10,52,59,3,6], [10,52,18,30,6], [10,52,3,4,69], [10,52,3,5,69], [10,52,3,69], [10,52,3,69,30], [10,52,3,69,6], [10,52,3,30,6], [10,136,3,30,6], [10,105,3,30,6], [10,2,18,69,30], [10,2,3,4,5,84], [10,2,3,4,30,84], [10,2,3,5,30,84], [10,2,3,69,30], [10,2,3,69,30,84], [10,2,3,30,120], [10,2,3,30,6,84], [10,2,3,30,84], [137,52,3,30,6], [50,52,3,30,6], [51,52,3,30,6], [100,52,3,30,6], [100,105,3,30,6], [1,101,52,18,30], [1,52,14,18,30], [1,52,2,18,69], [1,52,2,3,6,84], [1,52,107,18,6], [1,52,59,18,6], [1,52,18,3,69], [1,52,18,4,69], [1,52,18,5,69], [1,52,18,69], [1,52,18,69,30], [1,52,18,69,6], [1,52,18,30,6], [1,52,138,30,6], [1,52,62,30,6], [1,52,63,30,6], [1,52,110,30,6], [1,52,3,4,6,84], [1,52,3,5,6,84], [1,52,3,69,6], [1,52,3,69,6,84], [1,52,3,69,102], [1,52,3,30,6,84], [1,52,3,6,84], [1,139,18,30,6], [1,105,18,30,6], [1,105,110,30,6], [1,2,18,3,30,84], [1,2,18,4,5,84], [1,2,18,4,30,84], [1,2,18,5,30,84], [1,2,18,69,30], [1,2,18,69,30,84], [1,2,18,30,120], [1,2,18,30,6,84], [1,2,18,30,84], [1,2,3,30,6,124], [1,2,3,30,6,84], [1,2,3,30,125,84], [1,2,3,6,123,84]]

def C4_1 : List (List ℕ) := Q4_1.map (fun s => s.map el)

def V4 : List (List ℕ) := C4_0 ++ (C4_1)

def Q5_0 : List (List ℕ) := [[126,39,52,6], [39,88,52,6], [39,7,52,69], [39,7,2,30,84], [39,97,52,6], [39,47,52,6], [39,10,52,69], [39,10,2,30,84], [39,1,52,69], [39,1,2,30,84], [39,101,52,30], [39,52,14,30], [39,52,2,69], [39,52,107,6], [39,52,59,6], [39,52,18,69], [39,52,3,69], [39,52,4,69], [39,52,5,69], [39,52,69], [39,52,69,30], [39,52,69,6], [39,52,30,6], [39,141,30,6], [39,136,30,6], [39,139,30,6], [39,105,30,6], [39,2,18,30,84], [39,2,3,30,84], [39,2,4,5,84], [39,2,4,30,84], [39,2,5,30,84], [39,2,69,30], [39,2,69,30,84], [39,2,69,127], [39,2,30,120], [39,2,30,6,84], [39,2,30,84], [142,52,30,6], [86,52,30,6], [87,52,30,6], [128,52,30,6], [128,105,30,6], [7,10,52,69], [7,10,2,30,84], [7,1,52,6,84], [7,52,2,6,84], [7,52,18,69], [7,52,3,6,84], [7,52,4,6,84], [7,52,5,6,84], [7,52,69,6], [7,52,69,6,84], [7,52,69,102], [7,52,134,6], [7,52,30,6,84], [7,52,6,84], [7,2,18,30,84], [7,2,30,6,124], [7,2,30,6,140], [7,2,30,6,84], [7,2,30,125,84], [7,2,6,123,84], [10,1,52,3,84], [10,52,2,3,84], [10,52,18,69], [10,52,3,4,84], [10,52,3,5,84], [10,52,3,69], [10,52,3,69,84], [10,52,3,30,84], [10,52,3,6,84], [10,52,3,84], [10,2,18,30,84], [10,2,3,30,124], [10,2,3,30,84], [10,2,3,123,84], [137,52,3,69], [1,52,2,18,84], [1,52,18,3,84], [1,52,18,4,84], [1,52,18,5,84], [1,52,18,69], [1,52,18,69,84], [1,52,18,30,84], [1,52,18,6,84], [1,52,18,84], [1,52,138,69], [1,52,3,6,84], [1,52,3,102,84], [1,52,3,125,84], [1,2,18,30,124], [1,2,18,30,84], [1,2,18,123,84]]

def C5_0 : List (List ℕ) := Q5_0.map (fun s => s.map el)

def V5 : List (List ℕ) := C5_0

def Q6_0 : List (List ℕ) := [[39,7,52,84], [39,10,52,84], [39,1,52,84], [39,52,2,84], [39,52,18,84], [39,52,3,84], [39,52,4,84], [39,52,5,84], [39,52,69], [39,52,69,84], [39,52,30,84], [39,52,6,84], [39,52,84], [39,141,69], [39,2,30,124], [39,2,30,84], [39,2,127,84], [39,2,123,84], [142,52,69], [7,10,52,84], [7,52,18,84], [7,52,6,140], [7,52,6,84], [7,52,102,84], [7,52,125,84], [10,52,18,84], [10,52,3,84], [137,52,3,84], [1,52,18,84], [1,52,138,84], [1,52,3,143]]

def C6_0 : List (List ℕ) := Q6_0.map (fun s => s.map el)

def V6 : List (List ℕ) := C6_0

def Q7_0 : List (List ℕ) := [[39,52,84], [39,141,84], [39,2,144], [142,52,84], [7,52,143]]

def C7_0 : List (List ℕ) := Q7_0.map (fun s => s.map el)

def V7 : List (List ℕ) := C7_0

def V8 : List (List ℕ) := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lv0 : chkLev 8 ROOTS V1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lv1_0 : chkLev 7 C1_0 V2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lv2_0 : chkLev 6 C2_0 V3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lv2_1 : chkLev 6 C2_1 V3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lv3_0 : chkLev 5 C3_0 V4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lv3_1 : chkLev 5 C3_1 V4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lv3_2 : chkLev 5 C3_2 V4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lv4_0 : chkLev 4 C4_0 V5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lv4_1 : chkLev 4 C4_1 V5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lv5_0 : chkLev 3 C5_0 V6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lv6_0 : chkLev 2 C6_0 V7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lv7_0 : chkLev 1 C7_0 V8 = true := by decide +kernel

theorem ok8 : ∀ ws ∈ V8, ws.Nodup → ¬ live bopP uopP GoalE 1 ws.toFinset := by
  unfold V8; exact all_nil

theorem ok7 : ∀ ws ∈ V7, ws.Nodup → ¬ live bopP uopP GoalE 2 ws.toFinset := by
  unfold V7; exact lev_sound 0 _ _ lv7_0 ok8

theorem ok6 : ∀ ws ∈ V6, ws.Nodup → ¬ live bopP uopP GoalE 3 ws.toFinset := by
  unfold V6; exact lev_sound 1 _ _ lv6_0 ok7

theorem ok5 : ∀ ws ∈ V5, ws.Nodup → ¬ live bopP uopP GoalE 4 ws.toFinset := by
  unfold V5; exact lev_sound 2 _ _ lv5_0 ok6

theorem ok4 : ∀ ws ∈ V4, ws.Nodup → ¬ live bopP uopP GoalE 5 ws.toFinset := by
  unfold V4; exact all_app (lev_sound 3 _ _ lv4_0 ok5) (lev_sound 3 _ _ lv4_1 ok5)

theorem ok3 : ∀ ws ∈ V3, ws.Nodup → ¬ live bopP uopP GoalE 6 ws.toFinset := by
  unfold V3; exact all_app (lev_sound 4 _ _ lv3_0 ok4) (all_app (lev_sound 4 _ _ lv3_1 ok4) (lev_sound 4 _ _ lv3_2 ok4))

theorem ok2 : ∀ ws ∈ V2, ws.Nodup → ¬ live bopP uopP GoalE 7 ws.toFinset := by
  unfold V2; exact all_app (lev_sound 5 _ _ lv2_0 ok3) (lev_sound 5 _ _ lv2_1 ok3)

theorem ok1 : ∀ ws ∈ V1, ws.Nodup → ¬ live bopP uopP GoalE 8 ws.toFinset := by
  unfold V1; exact lev_sound 6 _ _ lv1_0 ok2

lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP GoalE 9 l.toFinset :=
  lev_sound 7 ROOTS V1 lv0 ok1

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
    hnoG (Nat.pos_of_ne_zero hDM0) hn (fun _ => rfl) hinv C.output hfin) hs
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
