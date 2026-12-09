import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135866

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

def P : ℕ := 1024
def M60 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137215
def P60 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216
def M2 : ℕ := 32317006071311007300714876688669951960444102669715484032130345427524655138867890893197201411522913463688717960921898019494119559150490921095088152386448283120630877367300996091750197750389652106796057638384067568276792218642619756161838094338476170470581645852036305042887575891541065808607552399123930385521914333389668342420684974786564569494856176035326322058077805659331026192708460314150258592864177116725943603718461857357598351152301645904403697613233287231227125684710820209725157101726931323469678542580656697935045997268352998638215525166389437335543602135433229604645318478604952148193555853611059596230655
def NGOAL : ℕ := 32317006071311007300714876688669951960444102669715484032130345427524655138867890893197201411522913463688717960921898019494119559150490921095088152386448283120630877367300996091750197750389652106796057638384067568276792218642619756161838094338476170470581645852036305042887575891541065808607552399123930385521734564076182110829912044267485667021494378337432091400804375578173293516902959351017550115541769580704823489838590463999939561383487229281910850182593813106849357791285954724448854882125685229350225459628571692166207846586010535756741612055848610098380251624748643306405371232666472431888720497281435372093440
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

def SH : ℕ := 2048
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
def GoalE : ℕ := 1044388881413152506691752710716624382579964249047383780384233483283953907971557456848826811934997558340890106714439262837987573438185793607263236087851365277945956976543709998340361590134383718314428070011855946226376318839397712745672334684344586617496807908705803704071284048740118609114467977783598029006686938976881787785946905630190260940599579453432823469303026696443059025015972399867714215541693835559885291486318237914434496734087811872639496475100189041349008417061675093668333850551032972088269550769983616369411933015213796825837188091833656751221318492846368125550225998300412344784862595674492194617023774188907174299818431120503398938670142390167527982718281038672250482020056617189028439217958762461661095296946237237440488670954249120630699182954444685807463642006912490558758032756573144864958427211423010838419416209904320775931621040854102139836942364029067786745528754801263275255572023493503792206541186608292364548337070059857513980096451729471929820968498991620512626175684871665466700899751913889669473505580634528969165611246184734617289835523114291099712670959665716486202168055992022699849061704344894410165172769801517115550146259690357618579628292964866762488296515410505366963658355084211058967782096895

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
def rows2P : List (Fin 6 → Bool) := [pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 24, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 52, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 15, pt 26, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 47, pt 50, pt 51, pt 58]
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

def f (x : Fin 6 → Bool) : Bool := (18154925720466309120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def INP2P : List ℕ := [0x5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaa5aaa6aaaffffffff00000000ffffffff00000000ffffffffffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffffffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000000000000, 0xf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccf30cccccffffffffffffffff0000000000000000ffffffff0000000000000000ffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffff, 0x1c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f01c3070f0ffffffffffffffffffffffffffffffff000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffff, 0x9fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff009fc0ff00ffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffff, 0xe0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000e0008000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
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

def ELEM : List ℕ := [11445483034976554634643343309351738312687954906823689771102479715287136100816492911474186424105919050540488726350915998787022554816416948466783347983551297272408650728656267766704240062705927608506276947590068330859549298837458826363970138845411057808314083778655924801718935538030445811381826723977085198633194779670118673547369663524702251927219288866178872356204445265265057227266725236441636235882311801026367389659785083628755109509791092338653337610109731753376036077785150020602855872049557282438234755341479625232939469353386346046581169657608731464241146733257731544793837910693332633057457235620052108050432, 30682220023124797719413180013963279342305241134333689432616370363273825601424484131490469340767331381200726458700774763107415256474189686304031260441344517260536042308080795336083835021665328492515431596361444994181946604058399460425301018568023761184411776112617151291864938150353295620655368699016061791928335123745865965044991635050110209480481374418368757391517996768126432527929307301133782609029182900155721516025148392842502867765343138055895942286595300408257675840057165956107250498181206053248866154446678302157252540031044588091976403851642421716443187400928021488018191730626243207879822860011075306258431, 3558559767203470547205625185899808861126971847115589950137818488508293621294818355205670120576452894649469160953067484536761377080673036835494768035873052463454782049190316963923070489274664611121410131937794554896381342328478066588525047273653447232892208792209438270644840404656464067327175706335180775357215938956615806848865212115177542253251927709650402758828059149509334033391518759980499788972387449568767574495506674742152501550424657583864363075936296110608401728379851752754163978531821338143844901660323215566411637709513999774251871711784835299268897373031701573218980297757287481050159086303389409083391, 20167060415158481146306014783301004651835316449360114197916376984973623174652683194042572542312911212632810195581412727250107045174184087391337481697219309969919723439925421160475933017237119503325808870105687655077914166182735677479251168347618549077389904545370043935348023664437782633426653495062299944233323845361872426073474437022559157557586436409707917713142361526689216490823153496764039391777052227290272326447918818725660245970254633024120665248369861620849722137218994549827452385280160198078633775057950933529758072760330990646368837921764814849243594822103679857409050238476326423800977881822997090664447, 28277626878170416288420517186679945270452759782781719199782534273060235183030894078666021858371289368307486593433206047784798093047376344615164886719662358345383496771281208317337020576196068785592110435263148726881926872024665132003743318897042602859404181254115350963118430268888198744823852075109964729696178396204243950287391636007394470886937583455774101897059306054746469694052252546867423726845277892339773726392835266193710126292655441871589175957786716056556775826095032930349238296338457356943812842487258525021619294434356576995023061100731700353376542602492621021363596187780205353249066768823603769114624, 32316512960456508147453349385365121560029673505996215291052295923497502161845157660200677353335759292556934560431168784130592175847026458411091401113848279332188918918220823044523566226246795557791574734716850819454473882554323944334074207708109530615683335254269363676864674514061298027570754749667911282871724032726469291775845725018582094165393101827194466280556698431725579295634793485345903533125166454511000825997634865117123505804461746500566446734337661940295066578214653585230485005623986981466771055060274114546102155697334562495795137289671068664801146411594136594421433952708117012026593018877712992829440, 15935866478678494692948299597427779461677590506849318406155812491935149731778345924421728366190053837387889386368604953506989539316505082735908511037297485053419548904339685953588989275285468030493127088695789343826789734644517032297363850715543687039333626939069589759544746459864177626599752472398767551256254167430404471182447260748233156327401200516600707601299498150522175584554912334131511657493640495485511471818411849748851888314894972695085731562751276471975480923727111681265052299762444221670704459559480282196112127099989045336248990743044167156829573495593525452280536161600378809328028304012752894327479910212428599258374182944144978813147087209289220716337973005069913376850862239119600256439485730410325715322667491391675531595472968078681123989992706024106086523388470146785297740107961601827856829002082351243277460745293895371081198071592872122222914507227059517735215551451591120690008582700893503902738616692939611479271186349051241415184282290928375808861103692032723298649732162432202631228598733489598586187722442154990429222754544481762867850584770117835434484184026648155489068585596049684388041570201610393351074046046077328766209960860858276226709890786215858513077525649767831560334803191309854048255, 130540641909051837720267343417880166366377315211893139146660656852470714250932102138981902875652590022634294787022680960422577276372901165270565109989437485536705675344524325147293769555064720414676092478194000812682723961211952220193603927877648496003189627579536014561468195848314780640664660434000352906158004186760500771320393708026524424717033043431793156956856747905062321219690220782527752132322239992462681955232975518858147041348906804229357729425330339331138611887660690766334037665533397852067907050719575464076494744707704886664189210406739775561418882078785114953978558346575592177170219338259919462131952903591104650134989204290798800585005925149272496623444103702082675001625138325372928858894667627287445935450679446685187497917495584444669461246766830466284308978277024068196511416188025114303896429753415101990995805397160619548635953878256216965104345991342047509300223731342925528040954312773625386271258711350774943637678954001302352127104630295526261187735806037456704540609440808703292259686055266931333259675357747279477751067875227062046497960164104652917180681392056425141825340879599258395078120437593836089430357370784953442617689434155155342069033209035203247270954600840899059995432594630946698578362367, 392649867535979988036369912077661165536176784709110703457802900607332524480356214177328491948453859184991538461009716716288845769596903563430555299846443207773478162245822647901211213937691186002849434235312243853579404096178083046270010152856190155660930540191394143461290469791868544775526504863748910736974845717061903194912790108267851727935146020002861605138735367809436769574508770043073360230981126985139850331164155747637787779048580585830649886670662815071796460173523812118002371515476094389823011982855533543668899629736868919411380256940084067329444561327693929077571203452627558348527080313585906079053330221003264472797512363676316230419933272818581524758400056374740337602838251558112260135463853512147242492069206634954544650858798500134439328752095714835192493294122360588654865712118495170750468734090373355998335929272285181069918382878899136315967154044568327706045167039931925253475879125965299920219691478207244628413752127863564413009372150675262943781385060103972637159577215523936698758122857035372609757747451474804830041721574814268675912539419505652264550306866418507757302256041907963667612245898103798238561807674983513851562081367524586373394525411376686784608971136296323847500366928177945078352838656, 929386883811314864257808318150221279844018226645162708253848669491555396871666722560060343197047222788957262010090130711765102734363504791145336494031407743012047698550691917897079400447635728616231647762815451043418583541081137745835540746931972572060156176782539042708686829261551597646278649395468258029752723401088096913846996440727196836126409094611038009329442607979049317102699610236723791815777327921973418460871408316670989253785577535262102478075342052920770695998602394283261889707838745188499305828710590507625918880231563433154913500498356755189734979358773024251282854195066515086622510826359676876638734369234435212438702191581337708799235577325106321220156070036674397572461867131184218284154358895754655025109004647305401013916781544388342555322440802281922606501622168743781958122986781661465895574021056531462310278289770332689644800281358823155018412533432768658132188354568974854428489563142175603846968607738956555576886296403897270178344149893458626434756979079575534527277179459511284827174442851722070248208746871852495461992644799511172373113104712805831216272426040267920427725723043256681988094656378256301859884830784238246099367306079767799188960258004615098089852376068257467055740552528814702170472448, 52831390644528263973498032895022016343466395552885027855337866404245490713540650690732476068187665200384930281090066036280362346672081987119062754976231832049507750995121231993639371552276884436030878779121919141064961453844282549213153967581117131926228845231322600876161319657142415186416128955959978559380633937671411514763684611101073887686688201580554169823967158656521980706213746675705259994416259300947459764204556361779527627908596689706256991868910215966786225112515530767842553845320660418702211001935256486450430614387091015617912641212732666385310814270407632793695719107708771283767373469816841867876310425672800333477562935970088801864927961796441943887100579706381199563572908547857037443650896752788249067495510772357278794806480300417882823675954628133416002753810947058519772875135755995703349453772080409225890731273219146380227626539715768009499455035154455164421783380576631258931406675712731519319262453510631151215246325123670391878989493464316305261550497042513350287724998372745703992208472477113266443815328544578131635374596456448271366235967362639133557478602871098818146290672551529432819570214314409017543811291404608568794722661145768894012528790045722323540556108735133536346859568637625033627271168, 674505136682728056437234625236071960456432620882273631646516984295191610414631387762595382372005550351989865352768981976225444131259032181621997118136077311643607999172048729753599426290344385570780730348718205936953160606496606210709045174525857903694366088737883563680131872551217220219703953720983590941571509193648988873551887262710307592940436421029950023013585052135221803114996547951946767363041830023032692250934426649157580386633888930675009711263151671524280231358187978376916222866587016632849234114531910736841618429411886946155965841219878205903493771870418025697591751254875372593244763601956277894534628471272245515630106449361224354259576578381554798017114474966074391968880102862525003513018314998333985470273589479422317082867249041787063242536257475915412269518947402176694208964265023064495311832789001923521759683055643898118849611987754800748587112761064586591067966926071432687013436053093534476387915826901555903647312564637425009000688714906668269679211562051099124546201431362504441354264561510148191767490272097662786349412476398188065468799589054126562965421586356114686801805950891703594604651181776015511518774151260994709009531678075059832558355987900767858949637794245844701604946785552655771093696511, 32316759519645952387234744466996199343821235493281681043820214228952018813269296251469924325773032015218814143360599097465330335549291256049440459566591957124813716270161909645752257181966840165982295659220816004857841964296008191865502712127181081005021976311225602857178070902819320926006915356631744867302050358691704761243002092400854921686501608970737071760343249765122623377778837349636147015196241473652821913055787896043130673460798327314863220012733204016629778644165602957522901155182425071920233363665124199239118858635156704693624466027159779012520890125304875847577833990390896776136950775852358556450816, 28277380318980972048639122105048867486661197795496253447014615967605718531606755487396774885934016645645607010503775734450059933345111546976815828266918680552758699419340121716108329620476024177401389510759183541478558790282980884472314814477971052470065540197159111782805033880130175846387691468146131145265852070239008480820235268625121643365829076312231496417272754721349425611908208682577180244774202873197952639334682235267702958636318861057292402679391173980222063760144083558056822146780019266490350533882408440328602591496534434797193732363242990005656798888781881768207196150097425589138709011848958205493248, 32317004152591729093892847399552034332426925902541479095394633172645172053354183759994880306238138544734897792048393236477140853378882109956239916000173574934683632392790956507908848989595321925671526576502093962250246232899085531213091931355478634906943909234924371418895268882290171770549043458853673501854014760235336828604946300662953742742601455902220750634818968666227503053031130871236622970063636219207597522871299106415028410119819778591548299749891280907190066341611389978110679875665074910183594722864983588185375248638092039580526075446121821350027757839948309505117473353879885243968799497110983054196735, 20166569223023260199866516769114091879438064052814850393574039735825953283143657094248369589410531960454846963964188274903558367642328435846188966810894014367425009965355287697090650253888593135445857028320444512282141815837974090600233444700249444786129330564715036193317429296208908890448364785876537725251033117853004889244373861378187508980378082334681633358880091292187292733426816110873319954838582462593675629574254577427755341654896600933138812232816242653954722373822258156947257515239072269361810107253241459890484979819573513561637899765314062164016983393749506946713010837304558191858771403589727029297152, 32285937694721754881437067114036233574690115504572794246636926685376073973912721260069761779141775489338070342940173756300132730893517607524258550954470173063959166048214044753093788568869701293640690089002480601425867933446870342253100374552463285850275136058438234699407323898779286567592806981410641863632897688615667675743244010496577475082929555815852460181713500658199948702881603970665944229108183807338140553544017209738125285421410595742824465198948446931305432114854410680036070702232493788863746960990606781225706860820630203987861505405064140966082848035176575135185664782487060958278096895784281576570879, 16158749598607142553289464855944716347597960727569039151061984572657784383770856012638832621542425091602226446074445018734772407328042824482243817462411495251344054162992584724719165024563486995277229216366355780533973104760530467229894112692197866086518949741047160199059130034546694810657698588761622810296604552950448700617622062533376153361594464049629559428488166923235737481993802072965518889514146312291905499296736875181245086841499479152885376007208130746101065848459616800140619979386123766158699656554602677325670506374057363653530393617432374236537289389419725743586981643769470818771947754862319283208192, 32316730505600710169565156471550354741334044849270061294593130092421482429971826817634041259192278730960262883845954221726232729842139978592974579152963428634568317753649311075978763763837674760428602425429089632942699528895741637346423478941147758913307810054034951664572832362931291864228050753956801559759223872091303517033243945653233949307308664526599489767848836253721896998971847812871523636690807352747949412088495473946857369063739188654587086047843884857857618538316963847305551415203921818425383479728982617302406851020339513235329490539238838940582341310324842896594373517069757920015860740473977338593279, 3558342222059268525093818099714575679822600503841743946596984319584313353168149197772306214719933456246140837538282046941120823085559516653611589996757903161075383213761828932467872951683785408484382441225555741408155695987060373576175776040615218935267733992443850282936682555786470230669879702046290498469716099591781581591466991480525687111336365010245379271535921327513016330054464432454879685406746551331818988404646065912418638291147215429843723762430073193045849768277541490679097568951886501185232476991614712810106942386509049034717518462217065023487702474300995271046040733395646573060891364707125063319552, 31836186645373886835626142372579754131579731629897309149920352761568528804325712433871691978947742262956955754386273532321559470128049381450659654755535410808838278820471525281260091065470733396713520567200943281778308214353143198592268366170696050092296390046324789233763270673544662812151027781445145505053214565847373525545483917603493110666828241762061409663860287462882980900230356311186977080165595045338650735748238199158887606863743181590175966454932404213321457458038384319161197429002185981950730349647255213046385679022725273577695520655059562949383883724332371078421007836541604115617890422877062059524095, 179769313486231590772930519078902473361269403363094992027077741372822827213414995660946435652070296569890565140103741776975020979336917865277572578790607953843720096436500363942204845868092713136927394500326527541645253121145303191579412157456972703261556251191951516161568648995888718681335432249931118673920, 20190731903198566477623029009642512016312021833163889933505439960258499909500535845963054701264998394247433845158256720812715040847236482921174845053576809295732970378749772133810357717697242060105164504257614730061528588201867416918736922444838008160852609888097883950368012993914704683823727236785859940055615442169730684394122104895913730644948741138603287465130194938079359176126813294753344807205495042650748944108375567670616581004959483816131663685500948252757961815506351054851904339115016603246319963656678145398211054318241999355574193417301943082858027491749973047386877538621244828986396840559371536564223, 3534888279163385215888610959558301496650266463311814214548755513223416886446965703285187961624365713034845511376223490974153381407620641305657404679515553137641535110365965990588645788814542054342054497785867479912766920309346327149039293176433988149429503449481598255624851075179542016930101964611620779534924342148757548528217544241822969165889622980755033006840225738119191348087858961991194373543944634208290956835049925797196166515719806791853364638805209478700162050092495247729712024696964932976158713061596003697958656151602991065046516216247707065654464703385408383241152997612369075864740127567014963183615, 32316907449140107470062571228008985880361216836971630283914735526719224543463344246597896599885482629462361280823752172421414082489798028558288802131928282362942485677484961482304871445561080796995161057650624218512328551424960593796285317012402842499601983732482916769682995616045112252400192869232726564991876273257028532291717124832968074428963561193699950902573584213809936813293726948389387580916374984282955048174296458909503382082733666023636247437454162175722275449400106304014188957851904790055048407494274807196646911065381710603231821920188944134132712312083348977431364280159118388828961713996140141084671, 30681825534441198396803958171319415021973697803358274439753930760052103219806297545093250094217608044295299738308191374816593349831418116156833859423264514229782475548816656898302529802351043253311845273427671595124091935187762810963089909263730449300493127634403598199046617048369481395825930579451246509808182883215306724529120235235724229216910915051863272769501110986042075010270373838090298561237974370383767293848486799050122991487071218532826141583478800172830466968871713237323546545953288244660588802012677609506707784662997439984539719221124546247111621500438809105008261403175241831077454164892648158003200, 30682220023124797719413180013963279342305241134333689432616370363273825601424484131490469340767331381200726458700774763107415256474189686304031260441344517260536042308080795336083835021665328492515431596361444994181946604058399460425301018568023761184411776112617151291864938150353295620655368699016061791928335123745865965045001380364121609479561199506225619917738243791407672198282906704075101449688998074009147852619701419481981820571202867236029411675010284970347853714024538181807694214462797162305254686607091649313600915233218733432447509827867864422600559537690310615482662295589568837436293389115467971428351, 28277626878170416288420517186679945270452759782781719199782534273060235183030894078666021858371289368307486593433206047784798093047376344615164886719662358345383496771281208317337020576196068785592110435263148726881926872024665132003743318897042602859404181254115350963118430268888198744823852075109964729696178396204243950287381890693383070887857758367917239370839059031465230023698653143926104886185462718486347389798282239554231173486795712691455706569371731494466597952127660704648794580056866247887424310326845177865270919232182431654551955124506257647219170465730331893899125622816879723692596239719211103944704, 32291856650243839201648172504476434488101344613163176262455535820188060076503013157093546001864140768386236468345305102747431528365159799755714542929338206635712098474408154849655450514786236035117617126603223935927938683842119662966381410996578523645312710719077521926122682836372551360507468700758853396895049170304784154007587766970013996991337503367359448835197802254211825186080520267962695935580630270104683898131488350523986754088449298015172781547948858228002460369017249848328323227998843943334955942719861443643681105529002876377023341281970395749397377907068308023208591975768185000989069632698977471168511, 18557423788039439664071022292787849506039212970530627368077211528059388699574154168439495881216101825447300185936882387610090773283213973939654199209225620594743667273598061646904317524116211960723623339863908713331922086399015474938170775919063786616488969938909673301090278978418526893574553493319508339266609798802954237110878305102655370046730307460717226269462556040603823832671940529935126065225604857341309944341578861044176359647148473064843825987016303801104937608258910657606379655462522307992543986784767792043329507262372702361321900491436840816289404315963393322218649993334384630691731109135094925754367, 32220842186123583207697129825451912394671228461751849055688346894333429871959455201332099525007879223542365519614773122059607541346002613166202452860265708658272357657935101929652176413405868364779550224147442710977095417784724444647924148704920146394924594690894001881062714847941785209316247475588173409428174379881209379045644763349950277729250589180673216576078578883832855954779589169747460638307070708640337224583587944041124898330973086737078208154550091968269951104891556261101463037156121387351933121319387422278151879018387274987368850983919287801826861830065710678926764726780849104088499019798284739805183, 2019937604204685058921675374411175808760984519697430327065841957448689350759847285364039936335905052307830100039069125584569092208860109973323575616951861065718466699336010370354729097534124738857291504151796838101232528602153082365901917136757062022379390213932587681447063707067974478666296929763069157857376682821272392848212083815337474004482712947345943574267477033802910606541236891366821759694499641084151865937067123543530470984794708902682097207981504550596126463545461447759951439556906004040777934787614095445512298722171312878859424579507969213885222943894012382310407301602681584841482926516179975536639, 32316718421431452129737003380086136268410178621499661575387036440121679154148243853230403239241892378647183702626939784372241351531537034714581372735876442961504492541637061775393641764482010953032536208243012725967668732409012361786869213252151515324279555124302538330723243904668798432377206212490007225756687736852650924138827041172767330624480897727511067392344160916764021852611882772403685165248969386416718800949109677814436485541520055695976227347736974440588923221400372348803258986163048603260038943269209161270948111740715335996024392514878704699429418093569664899873483760883633415035880241578332957704192, 11445277574001610652359689314630723604307449791320243486767739198662959108513406718444460538199785964450239584155144998545373379131906372163293376361523133643093077105240029035834164524470712213265315474063906424346354448982770408911175133301369073099717863908622750147860366147422945406575375261154989255748231075543937041184388347370517015468131492965862271244416982780226614670289635949383854603758508869120649414708310270931442129772732783143243556996710419253082179434599431257030081891510495660644966867132544578508093513310005572546351914432401095429612875051282203239341788102517816230048170012919432143175680, 31643858393438121766309825608874864301237515319463622271737980854745737417674028279455415457924632234377801888211614693871803524050904279660000855198379746888432519094411727022296023604480275200555133236922021760176173659352700848518480653605890502819128110690725815255464498984024308600094909808188155315396144177725054748269100454950221025519364902999740713054845572076230721681516177124329222593285242148386972219249488280740875950336715028093878154642644709111887696648157427432163920359192088840636236578366206966084024885405866833507456991658644088267025775119573235950479440831764701782596131229695881603186688, 8079251519708849156754034887156819281903199370141786699147033133601633866173358710684792824552576184470173431572507352700017123812889013421947379504833908729359628405525749061745237034421721193543254145931195297565302511509423109849232804136563157848590154342045460509372866822894335956110768990898894612933228998149307875565660844581875697294791969322212261198418179243780805239802800658979837369442347544979168896803132069081589285465731506116364358925251738698045115255722755518788173809195925798745811019462531184170533878381876089534147239099696343550591914216177116615677993266708836203710392774747774273978368, 28267024185926831915911922720213636190907840596263694087392355946674311150796154993478991788452912713336748705808402922079448721158388643193837928823371958737060492724842471114658776172672141238972641382291274263877166201155991729934309119008190296672851065416480884673707725149173304750213919431103386905092384170713736370304948128865229432182432929493453520609765990948450425181418167449121518279883917208843495634685988617300446178582911202904689992030884193703744427326690813886997646628896211405295564521995481444785195908029064574064597134195896769083940080631016427688450459108465020081565275637802469634867199, 3345519264208203865037435372439106773615430759920109881626500753586448124673021112037767177965917549836550216123925803957680878832212392664282900857398648505267881443739217812521396907270905872859444435404481722060297263864202773908912188184839310212852922907545084063359234053294923694594560787935998237774134454318254729315895971682031977302372795782433269459580815843503848536671711284084157347775446819473144081421715285053969176897134522458084010827595399670481330888313330683432661628433506075221304008403949113977501634084652762628352873383476777229544660924344983713752429040704638975293159479640579563847680, 11958357570870400014018816283783426695606418577136159904091513399414011710496296038774135900179143212940817396882657828685151893575189743353727812627982209400676142819269046565995045313642331611386355658657739376794006523364218881484137670188736685333672533671395909319433910706215068687742294442353265308602731679487342517878845632553237393155499825123787841665933487735696179299384914253196543749107973308656864730879733685087530663607632447919138445145955774205879033274334637021277508124458615416226321566601010851289102901893116716900566280147932671437506513678630540425006113356563091615714005142930983212810239, 3045685231309625167830152211468120478208508176803119817148784804381418011615015227905720644503228732249140490421325654638632038321900241948550303391442140335187289958577538164632265238338260608241331420870123508961924117801718011468357515930327819707533758899469453752929865236471841190966707987959000665387679039139391962517389243086642401024971391452041433449099016679078211961273329743225592275746725941938270233275558073283376947452583302003379255540090253658105404531830364752079511726122763204355758090400791989510248205169783628920266761221460895326003530427658892693006704851887528498393611178992458304323584, 31772077388582270773614311130434394421064482157921552498959020406107711959720088639294957387937719436192720793514856934031884791591723842831402521738080361167265932347560929173194743507481544235369182291043193376911843680447879657582992402414992034041858355938896587125880029977811809079290157832421307520990721263508400883295457109979081313815357828817518269927208312624655673554553414227936028073435436108816017772125802281732054130818986224843671621465460377101516733366323794815002540754479806974211682222737179080507174066125262465682179916212837502376633659737684329315245297846185584209172901072365926930710527, 10355625669519081580442212192880623233928713883235826704759829672453249742520888403669698376935530995548494391536833827862553019698882791939412086686815453365678760689176133929593331576889711865652526252908319948129652222447978629206278754998442784950867503952376488967703843710571932352747037590571839469570808639907583755296904188595731147592342834467029359820514129408735816200642618309639390771476058592366071133559131194739203846456148005550877658431244655060116978551518521161707565615750956361475418687050978846883017943259168468456377657296413650804050674396501423717566731795133991631764379023265200483598336, 709726063779080232419566647166086638018743551250863650216742228564688604223658488223083699750797327152246485540162359333745685695707086839701372288120231866343279833168796217749359007325195641861467982868132818697663134909059461243517814486246602658311851985558765297597572752322645497010648039691623576647825265152096596550061115316568307939193959670968441094698603453499561936333754586147121539750495244340310204456388412398259345034522447453405420126982343328437543965181113877806119241229352794078457526486515474612865089066998168947304627856916908518437468984611830660608169187312598501430635562772673607578369148107424515997917228250348805993338004383946961268434535276714787607194596386049931721728366764126941483012400341436224817023771135292748614488265824910732024830654000272369304567176392770577908664403045690783318345408352943671764247346038094226579027062681613646665360349994920619045821691155310269063807599745331400922865618179355476134961447397624722808940738662952940438968511307176146438809717112775692749149129856108318009518874209881944696013973541342425443155172120917340601426719881411138064141334637260772662234802299102149535813772703144869460179385736348900562954138818731855236289429208215170025556803583, 31771617151784738230570218980683219380677681605116901673952840869015702514498870955164868266963042209803056286390176314359259233841823677659672220550320357631386771128419434329116554084948211456298331580953791078011013233432136899877079441559983170177286599380980775184258655358830692483655813359595689691850543649556081769360273810195631003507858959556595204534855279212223923117284658521051963351012359490748737846253030422307610941827668985400090187311824460162419624338264532825502578465072566174481245814813958283808835384208879228490779243671527553194908889152339156517964694936471218957856617973297884797337600, 19630514872785467318894350619796619603236615289750285254636655166002211682959840185508213655280641416904306859033235947370101621210527382907443054201221413511527704717816301322618727852863483655791747026691761341162583472921495609965557704204766961590422926343216587057262108769098030720142620161148036075911085829842233029752612308153926092712594313414555489989899536293720264188210754092612329637618231347532327598734049355769440050205124693676851742493237715325578397821415203189444793718609108475797241482692701696600862760870836849815997305650084390562073351621245460985959375215229179822503359006639737723158527, 3045685712870542051110975248736931177004976071309536742447159644821758864449827998591793392496270280535589473981734698219363948790068727881437703896232655330876010265905548099400290025361151320366703922675795315964665071086369738514317337228021318829387935932783821407578914838793634204440216114144476902857269520244834668848650751119899050495622109443393344787573095966834429555015117812893480965376918580232702959995069139767171528869125956018639738312025993166557531019696493279007297406806882004099091571215026070736549811712889021871840589105408101748661809391509398821455845027962160679193367794608590865563647, 936271715040048048461481233287846070813883810688347433951718918033413293401535530547481043670974789808650890993442126453751341310990301223909033984700372783492593440669263828354406902248805176239347019838926368506006096670615328241555718609763318007468319782198812992654325519079129583403388290296816198099554739671690257670160414001555542078230533767698524426439408630674846387994756648130483657473810008984385456836657635311805440751549429264732681490425883350832655911863105899798910913359184281779601427235662200360645810139724456378806081150920466776290627854801128105891335705966299437864618356447033089715731112717044441927463588063331309604661556228856927358769547034646252417853114494440570887894965431441837010078908454994089606682407777804907885115741300744677008454141114796457529575178575787416050349973537780594219597365953633151939142862033902142628422363392499168569748717073488044401370951529995581837113273075153819746036342053194626018714952819847411348744231679003874378696767485786067502536909571250241869013315173422717671554748798478726729139761799887382954217051393749769034776527578410732384918254279314818425126000469521133316602239032309950962138201388083880303111683278970436407607519747591633607459864575, 32316717142285266658522317187340857849732060776716991617563228270202023763805772431095522502385375766011303590044603262360922214350464493955349215145026637504206329225297035386166075923952457498949515500321696988616638075246656211821038437930153158281854397379561249248061705898501535740338200252309835969978088021416429914928334591757026779456311084305440686443504936254695006426160329810461261416715275454737821413717667843852723191519865477487405962105508970224564216992667418861060274168788477661069316396792093754771167612653708922212210622576525522875132612396827512188482233294783949931422926812539630829699072, 3874174792128772798624251164431800066185031352768430505008243087903241557584726007284704760007199833313294653040230296230882214706353451237785607739401226850744204826901563927368485291847391580259093569240104151317164103070383988655403555592977910460519843028770295257754202107797494604553077667461218344958532418674050745861137052626136833922228201859305818603968413921528401288330482906931934558668851925940068284607831748982193517826281699543586423945332220881015313192746697039418138160666661058334310793585233236415823398097743209817007383039144929458753174241522968312641088226677038153083501772060453473615871, 31755311107870825374236508340972049439502643453553347319175814001216648584810170148559187114831870972657733131797128322867426104401503095271820115433340310177320079752299035011798245350412600187583555283189297622012607990580879595452687946853726936158345732516924065048036767941032799447223435366844589528572811154785144757686725638101380932146345380372207021111954977021242872883468120863810986181421809390346739170417618887567766558323319358667903858792816711932731136053213458487945664561327792221053563650354612206714785793639508735546651809010289971462227134706210089151758916952521038399691450757515718103662591, 2272428179462176210214107045430336676418028440700451995067057115643625141287335094969049403901377958379543543027572244197670030904898983696494045865402855588483843999520978136806986578523634177791320748576629094229635877341722638881525259899136135238918966503238170307187404262615419868026494120107470501129658423278975936674161968630761254636508789828595005739143835590387408181132897721406953775382820329282126427029244790328705486339158301846076094321373988146007870675157038151594247565286919907416606512496015209419968380476188615173677468224829227483760713619062916050011703818809843783481531582135936766443520, 979110545594400289174041760874947883461398363636113322705931367283786446954999099680749732437694437095201902274645486981205443766525464308433866145773743584940996170075511900949916456026249266908966592496106669058538547262346344850977332716420082813873077442882607372945073953644744458998199711942254120203287437695367072457154012247608917744890190778813828115954842063152788865778560787918997263328490020501350063110262944920621334501816161340191948078037911922740319708178818619829880574033859364011591406134043388853588391468803545460112677663471768566881592519012241057922662811015660674953347281306103192986823403365288370769511055728676004084477889708376721430999976237912327487827593459972199137415605690298699356513005877675868390608765489313408586582385517502485504404857178674521576638576770234875126398645645260246832628138217505601992777245966633137500092984524071244222974302303590963391166275070884381128167490227520290377882883351601052653893356148857689047872040891741503860141615941779773436160000607007673683773419690054581576037024668052090330478657859889001229061581436424674429873226201574972229740815493061187824350188127256999357042862631878155807788753222960721961235098768397276786348398710490305247955648512, 32220354876573254632709267549244785881320498464664571711564156796236008106431107065194358102799397454423897217953346583582709891963755379454958604543813940208517951661197048565334093495429398363410414178170428512140922003297467407076957484270204878773613323041336083354640082898432367637468118033772813355044456906284636199584862445932179360933075315845578206160645955270669826080024436068340803873388518995392629067777123622297596815869578362620344924933053238739426412600472490454547033848087260553755184947536743412243349292879776615731733770240877021198479404208533072579261904383940426714108852139986963786629120, 20072375907680890470880426989741407290317898597664262031455249605155138793765710898418862150483687131033662547955263883741870793886479963070650229786160857653732896606612047071442308576465301412584503838914994776151679337960163900859187615851821210109101614274401786839215215153495473472258882906724488673352928901446641944369792884869271370056893712653170510656018429069139234547401808237431098042855814062261690678443933542429218015710570965389868923203497012662969233934315216310280129710561865230919536722986547781195534241592412624412929196157431709451532400565156293690985761287703187674517314084734275847979007, 11381373778184938572631512067206378602172705434847933120141147359826319256210869116897451833095896223776253765479499400497347876280091409847526214966096247630836304255745671658638892504716738447161938671432318425993084764932195285354694175089707041757876049671227722693835694842297592078520956774953247214570701477331146031297342855900292724083482230963076761033819748341767335149116499231166049977158477531514622227617133210962844904340479252666835299535289143676078383107669552992954911583000932361533732323478390822174055456249886177449358821822313783338827260844116810156712169521493470726116263891357611373625344, 444668504187190623599991094614148843838724920146005549382880663133536027716876197586466550264162927063710406402244187995496844245889074427119841217400222615482171938940131654215208280750563880774822392337382135020927341177384702005797816000060385430297278601057965146124166743496684019410102580918709980324365844534600329170510806200981643937515819519265706467122962164434604064038477399761858782178279386162092289799118075911809740730525060992372957762575601714299769916982481628787510922024584977248456194419979843691297100878473650216411342243676254960595148320954072280989719324121748880631012951233630424135891824072687013793251668472874291084502764187551076226193254244563515764797744828221943416823545149644843426065703352794691497446852869635798474841330257655936940670900683746671839366899219574722515787234935871659333444318153044305673330657547946918403212417052548634372305668333885335834840357500998422005681386164158964002488226899033041026567635833460756609574950538550624801743788728855123497394625324971778301695145129460501638281793165347566617424689629703688033648662046875189859672682053163891798340787104522520233118213537794158755390970466746600659914400589036246728978797242400237965230433451770255857697161216, 32316905914164684904604947796714651777947475423232426334526165722815638075052378540036039715657662694299305145724948346007831117872510979647210213022908515814184689697876929815231792436925616652095536208145045333691091762830133213837288386626004814048691794438793369870489150008644397021953385717016521058057556614733563321239126185534079413027159785087215493763966514619327118301551863394058479082675942266268278183496566258155447429256748172173351929146780557116492627974920562118722607177002419659426181351721736319396910312161073478709798304815570734842757823347468527181099307364646484757822863283192610018033663, 32291363923133195689751051058995187613290350802878708508724628767136803716583021350737486164733941581045217101629276823987299886216017099299487438933993144484459589020229989719197088742802245522338040435312401908310929544902530696128366756962811390903141947444732967284898242860742962387082372839356885670978438784272451406125896252026753687012325373185848707342328462425227082916942319327741068000401727787393410336580093908472025896947105772073906610241721634201877813131140969270156546577108270883989265219142613482204671413683937167398858886020901433772795877514099313316180495659083783138040764723662177286750208, 3534889723846135865731080071364733593039670146831064990443880034544439444951404015343406205603490357894192462057450621716349112812126099104319606193887098124707696032349995794892720149883214190718172003202882900920989780163301508286918757069514485514992034549424701219571999882144921057350626343168049491943695785464960100107126663581953474014646118139799227960823350062338321321271104598862793737324708846004532600039421804928572127048217201227707194424462213412460422789601767100433701494656248926967770670989394084597717033052211234930466720245502837849128219193086912751077518595971484628667065902115360897761279, 11428716754265109235265540519889393331126116202455484591319273310396072725906574420738416151000070587005501064633187387622563867626196200907200941678811246282462798133394373605307741905636983560720649939736172575960313608970458764233665683284145959924801460356683402723875673501251436179315104258400367206215284670946862547938638191647001870258206840420867623540951109661852256556181431872316594343868685082557088787951601689464467537014124226162885574937466066584590438764674813693545979678897542529280116182958912751440551196867632615911053062455061200549834621701783491381307457017028786823576006920769843281002496, 30681825534441198396803958171319415021973697803358274439753930760052103219806297545093250094217608044295299738308191374816593349831418116156833859423264514229782475548816656898302529802351043253311845273427671595124091935187762810963089909263730449300493127634403598199046617048369481395825930579451246509808182883215306724529129980549735629215990740139720135295721358009323314680623973241031617401897789544237193630443039825689601944292930947712959610971893784734920644842839085462297151537939272463207055532472306907057733553232051178503801804166118309852625909420612664570006344504121324166113409132042060887490560, 18557423788039439664071022292787849506039212970530627368077211528059388699574154168439495881216101825447300185936882387610090773283213973939654199209225620594743667273598061646904317524116211960723623339863908713331922086399015474938170775919063786616488969938909673301090278978418526893574553493319508339266609798802954237110888050416666770045810132548574088795682803063885063503025539932876444544411633316542896671450200085491288804541983470876588333279160551043322083908004530385508782381192777542929268460298104617742683580489076889281656652631535731127038591330683522458368110297665352819216391464407001913622527, 2019937604204685058921675374411175808760984519697430327065841957448689350759847285364039936335905052307830100039069125584569092208860109973323575616951861065718466699336010370354729097534124738857291504151796838101232528602153082365901917136757062022379390213932587681447063707067974478666296929763069157857376682821272392848221829129348874003562538035202683097332000920875589097461585950497998948336924821129430396990790968506278119827037571778335623369373470453310263403028056902949493025812636245283210684273438463922698619323505279580587857275529237263557798457508954289301186243154573776808029707954597291622399, 10355625669519081580442212192880623233928713883235826704759829672453249742520888403669698376935530995548494391536833827862553019698882791939412086686815453365678760689176133929593331576889711865652526252908319948129652222447978629206278754998442784950867503952376488967703843710571932352747037590571839469570808639907583755296913933909740278583689304513445070929311404019982821230983022829724864807098859105881836888927278125045010755789058573226403813651294396912789854763994295335324547280540134508328618851359102926151976081329963502576069159431927682855612451668095785552018733788683077092552615592622991024848896, 52844139337711206769252391534699958567035737625290507310062791054239038833326073367472013450880617243454840592599160920243167938303535191185251481785061670037550486634244703742402242743697112810455273280792875772540022885631998162838991858661689566875860312132873856547968955454310306528517408757937897573421638941005355838340630568909672474211750122540967450390048198255042398446681390605572565203742254213343848173382011091259326709419248605684413060454160417074623847552239868293945459020261500970513136115353699051622944723543635245975910137540431117955024773462619485046972368614744120618647133286540863633682932766892390621962234460174753866506406889920105310229900670830790975954751647082425542216596776399503246548329686485506076561987086591388662953788587884168613247599345289152389068660662073590252370601227873587305587579256028717702021808074189546598521300116956715330564946837032200730831501462032823579659202416876163389027709791494297242632607056771770548574089442172278865667368226863712914140193608325185376202479927562864315730718403891801197380312733094720026043348990241576849080713321111134338907719938421545853800866066373086454187303222844037422466361655646927747295194132978493172650778963885235515410087935, 32291855115268416636190549073182100385687603199423972313066966016284473608092047450531689117636320833223180333246501276333848563747872750844635953820318440086954302494800123182582371506150771890217992277097645051106701895247292283007384480610180495194402521425387975026928837228971836130060661548542647889960729511781318942954996827671125335589533727260874991696590732659729006674338656713631787437340197552090007033453758149769930801262463804164888463257275253168772812894537705663036741447149358812706088886947322955843944506624694644483589824177352186458022488942453486226876535060255551369982971201895447348117503, 20166962176731436957018115180463622097355865970051061437047909535144089196350877974083731951732435362197217549257967836780797309667812957082307778719954250849420780745011394467798876464567414229749818501748639026518759696113783360103447623618144728219137789749239042386941904790792007884830995753225147500436865699860098918707654321893684827842144765594702660842289907479788831739343886019585895504389358274350952987073185970466079265107183026605924294645259137830152283770528166690439379686617504947321220403914703664741293136283312429775641067291213728341973660329623897533390884249242925937655041667904624054501375, 3558466946336741294826984752336546668107785181003727598876067993632594237384656805465147944917694462436427579684224334350685634341197373271448320737501287044453942811716402037386292790612479848955860408894553755118062596711857678479769492143231491495499585620865072837040529557130860720308484384084636003093650705890601867903954294511792605720647113741060876965412321318430661676295299121617327071845044266093013639865703946791004295367301852990200880557555943117192072095146238664983438741690878313135374080311679898182153806938950488626053475599260444165253005651988275856564050282367866467872880901610495604162559, 11445417286862621414208473002244427592632697684994453938958739781416849037213461813741316549680965161056250939618818767405218903709288353442250447813871296767283056268778911360407355859486880068639012560434439431016573520692352718120268287294695505827660975698953665952915882021033143440576920370716282651613169406248358800128057763555637921883290878971761291585868297634917664307656902992601055561250443712731041685963674817996691796796745772418141704159590315049706135920911340749886597534870234291296075699852259521185145542805050256962617181746816657751847942048401771130523165328429968758543542831670437122932736, 32316728699747271857262070081792314620847290244870997824724224440770204231841278927561268454218372924886079195494420308298488065586508156344646827259998997400735616601169273820598670812501834589958455543657820356682420954078297660924074149074797137206354646179106072959638896354224568063702395280761265669248259567946050327559607546478070818246363045577794246075369930848447992867510831866599866579937357096260094277173518767177379777503756254713076123352933761258763915627164558923433102261263351076509069296467172631655657911133005826873009432764742530821970557218099293942746829730985518402231561658728114049515519, 3361300256234927419248778190000111683266567682455960372019209403776365947904922879984755283933975670912965982508488466332752875947580656350841143094970314722476712736288785128077680040910987577379014858172433105382706878543623933535236024249652282935161393136030310740039226939612871728192609949085038234988995518856826901529661083597601692693947665601696849294239371451097279216212293890177027045443190418309570943387883147523417963728440343963101316409486178428512315996197210038743485908257602924546223982325702010359659965558012838963022272548820989485487807296150159432428812780807279170426953864749522368856064, 32316512960456508147453349385365121560029673505996215291052295923497502161845157660200677353335759292556934560431168784130592175847026458411091401113848279332188918918220823044523566226246795557791574734716850819454473882554323944334074207708109530615683335254269363676864674514061298027570754749667911282871724032726469291775845725018582094165393101827194466280556698431725579295634793485345903533125166454511000825997634865117123505804461746500566446734337661953702874508157250684804510003829833108906734869456273013057384559319452302000672161463235302411903101537479267658570291009569993861148690538497611451596800, 20167060415158481146306014783301004651835316449360114197916376984973623174652683194042572542312911212632810195581412727250107045174184087391337481697219309969919723439925421160475933017237119503325808870105687655077914166182735677479251168347618549077389904545370043935348023664437782633426653495062299944233323845361872426073474437022559157557586436409707917713142361526689223158837586376618313471628842948548069451610707892004450894436664791454800064791514252565586748757847535014456580552319623629233052658894192561875451503095189841129060123670180320004790814305117660222080669796092885905592313190697180707422207, 30682220023124797719413180013963279342305241134333689432616370363273825601424484131490469340767331381200726458700774763107415256474189686304031260441344517260536042308080795336083835021665328492515431596361444994181946604058399460425301018568023761184411776112617151291864938150353295620655368699016061791928335123745865965045001380364121609479561199506225496914582520655199111018849656360264959797671608080201000047078872237805250516607586000931549468447987266310971812779539761411296792084436936294491298903932502670634438860632378554793704836547663689766115762914542963395008970672178135399846369641449492622344191, 11445483034976554634643343309351738312687954906823689771102479715287136100816492911474186424105919050540488726350915998787022554816416948466783347983551297272408650728656267766704240062705927608506276947590068330859549298837458826363970138845411057808314083778655924801718935538030445811381826723977085198633194779670160529352328131777917668789351196845957203460773760218078556552351999064363268253761899030780324302400834661203711844221565318213355479228134157092508160313338722873904257939498688047232529000031028281067635229445839793456647748143963947164375259466470832946248339257077290594308468995927137732001792, 31835722541040240573732940204763443166483798299337997393611600287190031884774904685169081100653950101891747848042057781391180756430671063630427418263676583713834082633101950648576202572159809585885771951984739282886714486270041258048490590518586271405333274189602962065741716435916646077057571170192421643735388400517303830820929329586568428003804171919113780696781598307489619114749258119371113494528879127959881062599224559403146575948129158621858553863030639232832001361927721784367739868069659181978619430769695524108346684384015920145208862841567316072984900237776056587240525291359060292640362463926050608906240, 19693637877770527769178075815503017844248227190880853365610740085881201270217821715924020583166790804637071957450668509708925788735663465787901222141927048388985589273358550715307810813378029049619283714152223260446740025069876794378933405868631854235948453190528758454683981109726236827587800553373243589831349125785720017555066676256120220054122817627021497443301314919982112670882678919150040907257811371188103016154472132480256880844292526510140567610367123215694534422744152148557255325254459417152349858952113781827677339739373902009688783424638613754477417324627162975338185550002510657746687759053586744475647, 30297564482375101347342192561091121079213744302479149526848376230508924533790741364030061794707194420615316693472275173369367185256236454588488462336614219411101963470617218687691749673730193524449401939414945564983159400626818214369645236033799664881783571468047938644565493975956173223490149004873033887553375309712030111544830789303653042418059026999756827476143982210967996293946824098763157398870317243045887221648969466283534272334496366604513757359954593993933141258719217243656082760001409780033707600099957114246324285434542408043560400242578522207515412672047334667038743216975564781819290515423877276893183, 11124936751018474324584187098624939760111707546944906516295817937983051877788373938590513469055804916719313921993833007338649162134789255370497682896276049064546918364103287226377502272759981801784585566801318806527226629311141121317590320066890977556123913241514914262302732059366177147077476978857895278320728267975255462297235625402654612708533999350668930760059433134299693698947989234466115227416590420101505477679635978162947946650752116129168183504575809741438923926670192760226882756899727054758935960052545301973832590522967862672901166650055481873468001125857159193977630815984433944673680281797387083579392, 32316759519645952387234744466996199343821235493281681043820214228952018813269296251469924325773032015218814143360599097465330335549291256049440459566591957124813716270161909645752257181966840165982295659220816004857841964296008191865502712127181081005021976311225602857178070902819320926006915356631744867302050358691704761243002092400854921686501608970737071760343249765122623377778837349636147015196241473652821913055787896043130673460798327314863220012733204016629778644165602957522901155182425071920233363665124199239118858634659381457214679385004396764374069285204419696780486272950432799243791278839829475885056, 11424770783917053021791470259595926055518630130061896580773533887188081990846379822722560002518493734306723647696433156657698002645101406086230280362232557234627509849264966874266633941692627066402698581335677019625599775373625883758144992321402468061443077249590544572732100876189259650705329778834892850707183683154118229095742353998044188985934875386529631105294908597844338900715487674118759993378316261434498689543488651882439732355863725481823715567137756761141775104678308487764233033377544650624884026610447056198571058396639515900019624212721497953606235198344502582312103731923800950494042975651607387045888, 62007262562951341217697663803220931757500352166728865393602383237101749929098622274014507261439898199952876989761108768509686923410525613758398875631507723943266727254240023165715911576986256927988821356792954645240426983052595456409976072823127186923477147622838870659707184668732208663812266429567188915393985087277838409270222804467833293102728406679380185219064195138218582041069697798177088161453854068037009617970474123536388670485972656401111795964011062925156443567890313017673374199351429454266117533047484244473031750768617685018500119696108303502932474686849641787531145016216703403683459545232293329954173486445844481927769056726776618886216836290933111062552138572920472312650526712486476233515498307234733316658536111712227579870110530962997685918016265515288041682702546256007565481009285645157843047659477257759237525114099712298480711478912071695683406428260118778294738703129753868502791722157574424383765339968752023307445454827879859277177906777712204700126753160672418407578334839146393325226443975185209153253188798761887282933336242584975353820433911117012654148553300394886302175271393205058747195900471402995732109107965155118568518106405520773887657712989042531843396671847964113199322328452237885440, 3558557961350032234902538796141768740640217242716526480268912836857015423164270465132897315602547088575285472601533571109016712825041214587167016142908621229622080896710279708542977537938824440651263250166525278636102767511034090166175717407302825525939044917280559565710904395949740266801520233139644884846251634811362617375228812940014411192306308760845159066349153744235429901930502813708842732218937193080912439580529967972674909990441723642353400381026172511514698817227446828881714824591250596227530718398513229919662697822180313411931813937288527180657113280806152619371436511673047963265860004557526120005631, 30682218488149375153955556582668945239891499720594485483227800559370239133013518424928612456539511446037670323601970936693832291856902637392952671332324750711778246328472763669010756013029864347615806746855866109360709815463572080466304088181625732733501586818927604392671092542952580390208561546799856284994015465222400753992400695751221548078677598311884300252910927173643614016187443746802874110788750182141044651347418192088446914939357644205611623995921695349028028365577621770815668717331720922619999098674139814357515941126736356198542886747024212425068298436313199691686134815113609576873724429207545183207423, 11445481755830369163428657116606459894009837062041019813278671545367480710474021489339305687249402437904608613768579476775703417635344407707551190392701491815110487412316241377476674222176374154423256239668752593508518641675102676398139363523412700765888926033914635719057397531863183119342820763796913942854595064233897664336877214108961700759049475444108491407365220603196041800815172274499212487348617869347470002428343249667041815488136514130083072367881727537351329849052196532859871054674986340247512208864364218733158970266379932262767399719255549639944341036515578833402587444593649149444503806581349980045312, 674505136682728056437234625236071960456432620882273631646516984295191610414631387762595382372005550351989865352768981976225444131259032181621997118136077311643607999172048729753599426290344385570780730348718205936953160606496606210709045174525857903694366088737883563680131872551217220219703953720983590941571509193648988873551887262710307592940436421029950023013585052135221803114996547951946767363041830023032692250934426649157580386633888930675009711263151671524280231358187978376916222866587016632849234114531910736841618429411886946155965841219878205903493771870418025697591751254875372593244763601956277894534624421290360131454721646407255897943807042119481346227169736976593541624892031126625285303395244997583633501018475984324902412029256939509161992312694399591028699134304943651717117542687305553627488416532909130217360057038157270092622083012424514874789382180629031170698787075329064925955042420125513932907486296738879971675196827791503673863376291660126396877763250236388243945190141069639412613951581250240309319521239624422729197239907007745065755094006705033035482723228336108364074295478060983676430537161190840258368924062021706284435913287104567164306752466396351057033442934875704769538318505336847181132333055, 674505136682728056437234625236071960456432620882273631646516984295191610414631387762595382372005550351989865352768981976225444131259032181621997118136077311643607999172048729753599426290344385570780730348718205936953160606496606210709045174525857903694366088737883563680131872551217220219703953720983590941571509193648988873551887262710307592940436421029950023013585052135221803114996547951946767363041830023032692250934426649157580386633888930675009711263151671524280231358187978376916222866587016632849234114531910736841618429411886946155965841219878205903493771870418025697591751254875372593244763601956277894534627926343562786893579348795666118702037198761043004085581303641052975025700955060271101268994729804306489473106182438336854848099690274708799556905609107993458904573927662109775653510022114956623884957441661049330394734517449158020270766295831316612158389471151446873150959380157703430284118658526831853523384633831674636188187336772617525745009216559450461627080692558064449193563276316418227123745132769140281841658679438087160805192143082767004736723441281216433255029267969089292079189603644579245346654861932537894090902220117904176053496069121507897599446045503018958660237773613425333665926130771410638428176383, 52831390644528263973498032895022016343466395552885027855337866404245490713540650690732476068187665200384930281090066036280362346672081987119062754976231832049507750995121231993639371552276884436030878779121919141064961453844282549213153967581117131926228845231322600876161319657142415186416128955959978559380633937671411514763684611101073887686688201580554169823967158656521980706213746675705259994416259300947459764204556361779527627908596689706256991868910215966786225112515530767842553845320660418702211001935256486450430614387091015617912641212732666385310814270407632793695719107708771283767373469816841867876341107498334774675959739928260121279949935494245302161540333637141251666792714845402130693745114360832544367233818963732095388156311718534039657535377892647645785229359763715418075404938107038956661299045508080821014823208406909191190716448979498458799948162788858762620829997625000740327232606292182765829070636393846457939775445358906116108206404379368168534319998153499392362735268746583794290769710451483650211109177031377181758366083527666804192377550841439306387945571742812055469837218504817677480159016327086627050519076067606008779262380366893440259640411546161132645564370138308778177937022802517681785274368, 52831390644528263973498032895022016343466395552885027855337866404245490713540650690732476068187665200384930281090066036280362346672081987119062754976231832049507750995121231993639371552276884436030878779121919141064961453844282549213153967581117131926228845231322600876161319657142415186416128955959978559380633937671411514763684611101073887686688201580554169823967158656521980706213746675705259994416259300947459764204556361779527627908596689706256991868910215966786225112515530767842553845320660418702211001935256486450430614387091015617912641212732666385310814270407632793695719107708771283767373469816841867876328983096588372917227006992381589714434001009412474514468656917909258952272482702025476939532112854613696367681447654744888885579763514391822477875163853754010746421084545120166677192659872207664073077111944317939222653359618161855165797315634831796115944005093364837722873659555049785824981229206051027658529063309434105452357203428773047249036223771777022487819959598553954111557670313275639118273698081970607753759670123439175811734243604921336210061954378942934662416211130009475752670328014051740812114201099176809587140798666981271156044561637205734828818194361685716862774758728467920977551299746760128553025535, 52831390644528263973498032895022016343466395552885027855337866404245490713540650690732476068187665200384930281090066036280362346672081987119062754976231832049507750995121231993639371552276884436030878779121919141064961453844282549213153967581117131926228845231322600876161319657142415186416128955959978559380633937671411514763684611101073887686688201580554169823967158656521980706213746675705259994416259300947459764204556361779527627908596689706256991868910215966786225112515530767842553845320660418702211001935256486450430614387091015617912641212732666385310814270407632793695719107708771283767373469816841867876312445610404538162621857645463213040736722780961641317427645548338648252923668395142401483587232657840556897595549841482863363898689160527856147251571579994481721220510283068890127604233290120442206745276232206063991963801821299462593528456852525071521834425368387752103230444283699233410072972642494588477119830193452423608094537207485729352993976177263651205124764519547153198331539609637070813968166976754350595681265611701675165845581251157174048333175344143684153605066416560265906242112108435436860348149102023112989323590126779881673582085725276863226414012989616335922866516036736217931701051564141213602807807, 52831390644528263973498032895022016343466395552885027855337866404245490713540650690732476068187665200384930281090066036280362346672081987119062754976231832049507750995121231993639371552276884436030878779121919141064961453844282549213153967581117131926228845231322600876161319657142415186416128955959978559380633937671411514763684611101073887686688201580554169823967158656521980706213746675705259994416259300947459764204556361779527627908596689706256991868910215966786225112515530767842553845320660418702211001935256486450430614387091015617912641212732666385310814270407632793695719107708771283767373469816841867876320781298469852559143378182281682488161890510325179713805339536053652813315429436260707142027832283783797561887047606185141347826179183209822235762641443586781681514500123192449366206712645707569001980024988729174020383495667125009433905294714210794450322539106831653389487224287203191284153713303303358788833262150538734970543229312266123026581836298783334621371011171922086103925640991055343382979948535705632514948887675772870839221052604453822243894398607294193674457154389619979853856288302485794294988901365387864426829234663777037251100318442182544816579464442223747258122840530267527978623947660890234110869504, 929386883811314864257808318150221279844018226645162708253848669491555396871666722560060343197047222788957262010090130711765102734363504791145336494031407743012047698550691917897079400447635728616231647762815451043418583541081137745835540746931972572060156176782539042708686829261551597646278649395468258029752723401088096913846996440727196836126409094611038009329442607979049317102699610236723791815777327921973418460871408316670989253785577535262102478075342052920770695998602394283261889707838745188499305828710590507625918880231563433154913500498356755189734979358773024251282854195066515086622510826359676876638734273070550025014609173834474490759669804450898357585179628038141206347194958695492353182267843861514508672667697522407966501898977056080413669622914619707460247981912802849619860101649797877723879066606819906605010581488912437378130886335725267130942755482271626354970363493525375573829198258218639846870874867785448096613511256192460655886578544306603973329274979852800036357039250588366882029219885745313984641829611997939178988539823470952005047623646029610568259097846221003971804031658472446745870349235116987026202990712534272522448520631897297649655243517699247579164133822316433364011635495695001927314046976, 392649867535979988036369912077661165536176784709110703457802900607332524480356214177328491948453859184991538461009716716288845769596903563430555299846443207773478162245822647901211213937691186002849434235312243853579404096178083046270010152856190155660930540191394143461290469791868544775526504863748910736974845717061903194912790108267851727935146020002861605138735367809436769574508770043073360230981126985139850331164155747637787779048580585830649886670662815071796460173523812118002371515476094389823011982855533543668899629736868919411380256940084067329444561327693929077571203452627558348527080313585906079053330221001345753519305541647027112502305255641814350753463320662485458119752737850979057814358568737228288671900333130171527672153026891323300480515709440127006546049147850549071024363357700840569344203028491382392309383286541646844969636715916138780403516307951215772421174732922674359437820617025029663336023578634090296899936389189440802182619895955129838209961801266979533636437538194493785122500056494475091411666604312053887471780542332401363057141556163645940513247523319077525687778815846107254326162078388125128812136926353252892504391917804318757409009567081201864509443291171598780596142171821445001810804736, 392649867535979988036369912077661165536176784709110703457802900607332524480356214177328491948453859184991538461009716716288845769596903563430555299846443207773478162245822647901211213937691186002849434235312243853579404096178083046270010152856190155660930540191394143461290469791868544775526504863748910736974845717061903194912790108267851727935146020002861605138735367809436769574508770043073360230981126985139850331164155747637787779048580585830649886670662815071796460173523812118002371515476094389823011982855533543668899629736868919411380256940084067329444561327693929077571203452627558348527080313585906079053330195853843405629413296972132036902460930060524972450630381565133001007775886680376156480054194739451940010576630042037797962828013169013099955142638604758707574515229467747412770964882891754678790293578592512365987075737484680976722926195557238669141885109435368922928402146876756739027779042266934843231064613044159744225339030655747862436868632002594976908162180100567517958570587583890511195465573488525988498041864501297996430124510961920786681623354221223261325641550724937395905422168179876287477523298243002984270442783244163729300889183640167331808379187148321863027534409793487080353162441957032996227776512, 392649867535979988036369912077661165536176784709110703457802900607332524480356214177328491948453859184991538461009716716288845769596903563430555299846443207773478162245822647901211213937691186002849434235312243853579404096178083046270010152856190155660930540191394143461290469791868544775526504863748910736974845717061903194912790108267851727935146020002861605138735367809436769574508770043073360230981126985139850331164155747637787779048580585830649886670662815071796460173523812118002371515476094389823011982855533543668899629736868919411380256940084067329444561327693929077571203452627558348527080313585906079053333566522528681001377401111688669526706888249341444868281682875493924050962924579224297902641819429697079042285330560758502331737630712527103611652953113483697761175566099806467387109025766076623328178525777837720396226536149383843827295067083975626180006967475872790108526273985220177170473686753235918457465612661562883143068023835246444986674523471045377050844640919816141008113887235220782915470632482192082901828873190089884010898471948791133996550247101051935031637754731838440734917670341469742833549906507747352539309309068166614190434240908063150624070072301031768322723565337028486475660087657585657916686336, 15935866478678494692948299597427779461677590506849318406155812491935149731778345924421728366190053837387889386368604953506989539316505082735908511037297485053419548904339685953588989275285468030493127088695789343826789734644517032297363850715543687039333626939069589759544746459864177626599752472398767551256254167430404471182447260748233156327401200516600707601299498150522175584554912334131511657493640495485511471818411849748851888314894972695085731562751276471975480923727111681265052299762444221670704459559480282196112127099989045336248990743044167156829573495593525452280536161600378809328028304012752894347646479435451859458240699713259070692585151262104071109912012740895866659994519333367969845850017690865172679286855766295233899237801403924870090800886720391531096488743757843875947993996554737273713857322526863525419276583267985971314642771842316908352245071942095711052644847660500011138373368577431229153771734545944500723645047727238750395562364625610009167741194984220016032076548273305522586067181196083274215761977019582745770877651145414901680083401012771790156858006284805102746583824668319046198148823443070283836053865619590890404109726174920440243693284535722805226088362954326023419106206781036883345407, 15935866478678494692948299597427779461677590506849318406155812491935149731778345924421728366190053837387889386368604953506989539316505082735908511037297485053419548904339685953588989275285468030493127088695789343826789734644517032297363850715543687039333626939069589759544746459864177626599752472398767551256254167430404471182447260748233156327401200516600707601299498150522175584554912334131511657493640495485511471818411849748851888314894972695085731562751276471975480923727111681265052299762444221670704459559480282196112127099989045336248990743044167156829573495593525452280536161600378809328028304012752894327479811590257699427721877483484012733064201376545366968122363104264482781446315592520295444802054896183969035224521644318970054934780075541881773735472705266417694833572435537339971435279390292026960248268639001478813793527634733005528420745519544151243252387673671244530635275955637564482649052809689683372700556560299801350303336395454746349291667449302004653356882246511633919234998796671331619280796601046610030643557043706895460153186564600995417674805645062330584248873312742444520924710569516269757906483819719654951987843074789293782506714660365074815820067436335231299123327203934072195740663576390398902271, 52831390644528263973498032895022016343466395552885027855337866404245490713540650690732476068187665200384930281090066036280362346672081987119062754976231832049507750995121231993639371552276884436030878779121919141064961453844282549213153967581117131926228845231322600876161319657142415186416128955959978559380633937671411514763684611101073887686688201580554169823967158656521980706213746675705259994416259300947459764204556361779527627908596689706256991868910215966786225112515530767842553845320660418702211001935256486450430614387091015617912641212732666385310814270407632793695719107708771283767373469816841867876312698100979795653773150077134232201604379824882644339095646763496843188714195882952006493054798130746628611038538344601476464837385199401579317721820030989004486597810468036656579861714279629881140774520657038320120367150560869019109151799614904144738374001657693334728970784839246678799433169832838989820392111933910127151920487092301153133626002254144900267289640878103737695906131270467110945983855297442548570242357789368460340860935614750117442330288736627279565349278028136969740538237838449340236176726810424226963779671880797183968400129370598121496289503664785239590567812553943380130341100219760970393714688, 52831440250338314334571007053153058920211801553166761238430181286152080394940593969630295279793474352303490243391657845167377154421620715539553761695332337255686905608503035385657904125006146025036421170179004575428677646185868991289519095561975390427978384013040699147257847422890150172183060005773122213131766252859481337034412027279317461953322683763279513328115333907878091281079379531463498536086788464030714193812250738158826457019533078484382112758346987175636565237670385080092967984020019899845774414829282924437826192815706030122152478875094915884685588666693989508584336545311988137470297495017199949931905893130272778674726031926298213939972958847182021904313029549923718010904014081989876903299641558230734581199213059213190265090338435286799947390094029303437115332539643394838502486924927881543562140587037099190132746110745280916419856469123809379414436541639147184474002374297791850420586873499115039339085679451349297168607355277117761032716305834608893984053053773875597773185205654078950519791287613420312372164899400170121299736453946016181620108022823418163602380178794646298529368753963800992792463172374780938513602454194660823834382617983840512251846718504879257418590353106601169876393637690708498971623424, 2019936159521934409079206262604743712371580836178179551170717436127666792255408973305821692356780407448483149357841994842373360804354652174661374102580316078652305777351980566050654736465452602481173998734781417093009668748197901228022453243676564656816859113989484717499914900102595438245772551206640445448605239505069841269302964475206969155726217788301748620284352709583787301372424134349496114291739435893867758005085758127948397736808361749473327052053405671321164134623537508661992116404449410507726588178166106928113146812204899141721421031506806216033582141886979802850057637586271371791779307782361533382655, 10355624646202133203470463238684400498986219607409690738500783136517525430246911265961793787450317705439790301470964610253497709954024759332026360614135608999840230036104112818211278904466069102386109686571267358248827696718093709233614134740844099316927377756583457701574613305638122199115832822427702464947928867558606947928510229063138706657806983729373055061442749679080603859481375940085451772649103447022953223773977727569833211238824342984021446237462251687297213568532158371513177761851299607722840649869286521683193543989463872782067842435169060091397278698536479866996064824589430577964572543454997427257344, 936271715040048048461481233287846070813883810688347433951718918033413293401535530547481043670974789808650890993442126453751341310990301223909033984700372783492593440669263828354406902248805176239347019838926368506006096670615328241555718609763318007468319782198812992654325519079129583403388290296816198099554739671690257670160414001555542078230533767698524426439408630674846387994756648130483657473810008984385456836657635311805440751549429264732681490425883350832655911863105899798910913359184281779601427235662200360645810139724456378806081150920466776290627854801128105891335705966299437864618356447033089715731112155349478487281661584962961906759035287397711196632834080114826109846560436719826249880668740399345979094079330224392979988953028817082061847704347636704065143343499794496449623226175810364131137471182585824273333181725571411778433711886417393394110127479164056329753866265537536135009567412963302496256323971975215222451608093857940835077604309051748229443285556175236290543458245446617163264498128882515489808881872579747881722955969496439492639922979470807655721061762252407312997035038011593282502139387088773933905740265892289053510675316153851496264884920654657162658796877444352493859017642495538265967296511, 936271715040048048461481233287846070813883810688347433951718918033413293401535530547481043670974789808650890993442126453751341310990301223909033984700372783492593440669263828354406902248805176239347019838926368506006096670615328241555718609763318007468319782198812992654325519079129583403388290296816198099554739671690257670160414001555542078230533767698524426439408630674846387994756648130483657473810008984385456836657635311805440751549429264732681490425883350832655911863105899798910913359184281779601427235662200360645810139724456378806081150920466776290627854801128105891335705966299437864618356447033089715731112717042523208185381241302020486743928211680160184764610298933997538370028980733437685573860146666918056258739581489306589703702006196096746267504914469968822506896140286417945733829814993085869225442475898620613570819967889617714194115870919145092858725655882056636124724766478793507332893021055311580229605175580665414522526314520502407888200565127278243172808420166881275173627808456624588901286770709344350667234326259966728984807765996859416284363936545376630179992050650338803162050352348875971632170459599145315376329720890872357544549582589683346152685543788395383012155433845711340703294991235133530917830655, 62007262562951341217697663803220931757500352166728865393602383237101749929098622274014507261439898199952876989761108768509686923410525613758398875631507723943266727254240023165715911576986256927988821356792954645240426983052595456409976072823127186923477147622838870659707184668732208663812266429567188915393985087277838409270222804467833293102728406679380185219064195138218582041069697798177088161453854068037009617970474123536388670485972656401111795964011062925156443567890313017673374199351429454266117533047484244473031750768617685018500119696108303502932474686849641787531145016216703403683459545232293333299692750654048346965204429165883392501647596211042992689052892159368596985671638750253654199433048143784949440584340069393106412082503195245898543316664770783169485421920358777404472751915158504602278452141199318056501389316873621210668896318222284548606313973344182137528791998053448463063579658155812198518219658223481339203417136859857161649973689210981664280942596664520955079289618923303741100673263448329290574968473852731064180067858700668986181415833581598343542461883983827547930608777468426362755599849585380497366193760727783471441901583182750318548582057972756284272437376486939406358801969031801733120, 31755309572895402808778884909677715337088902039814143369787244197313062116399204441997330230604051037494676996698324496453843139784216046360741526324320543628562283772691003344725166341777136042683930433683718737191371201986052215493691016467328907707435543223234518148842922333632084216776628214628384021638491496261679546634134698802492270744541604265722563973347907426760054371726257309480077683181376672332062305739888686813710605497333864817619540502143106873501488578733914302654082780478307090424696594582073718915049194735200503653218291905671762170852245741595267355426860037008404768685352326712187980611583, 52831440250338314334571007053153058920211801553166761238430181286152080394940593969630295279793474352303490243391657845167377154421620715539553761695332337255686905608503035385657904125006146025036421170179004575428677646185868991289519095561975390427978384013040699147257847422890150172183060005773122213131766252859481337034412027279317461953322683763279513328115333907878091281079379531463498536086788464030714193812250738158826457019533078484382112758346987175636565237670385080092967984020019899845774414829282924437826192815706030122152478875094915884685588666693989508584336545311988137470297495017199949931908165558452240850936246033343644276649376875622722356308096607039361636045301417084845952703542936189114124742240631457387935121243334270496441435959432159025599176539164372975309473503451515721353461335613728284362381988087003555301381729022945514653355508142385354781189778560407270288613367619222509840215337874628273105281517245748522287352814624437488989792197609465985181366338551800357473566670433749594498591928644960450005222793104318027696202344197406309610250853951684450123616319250720900209069684870796147933570834670849439008060086208669739735607432123942173468602056925411013659875169272844435738066944, 3345519264208203865037435372439106773615430759920109881626500753586448124673021112037767177965917549836550216123925803957680878832212392664282900857398648505267881443739217812521396907270905872859444435404481722060297263864202773908912188184839310212852922907545084063359234053294923694594560787935998237774134454318296585120854439935245125156771348720770449146727187023187031696704993095415785934747574961649124121086332955421379680125549019321471763210859045431505951262093029317511218454589604901313924844007623891340010547588729167215332687237040277230187907466784395231108693417859313666479764370809551864201215, 2272428179462176210214107045430336676418028440700451995067057115643625141287335094969049403901377958379543543027572244197670030904898983696494045865402855588483843999520978136806986578523634177791320748576629094229635877341722638881525259899136135238918966503238170307187404262615419868026494120107470501129658423279017792479120436883974402490907342766932185426290206770070591341166179532738582362354948471458106466693862460696115989567572798709463846704637633907032491048936736785672804391443018733509227348099689986782477293980265019760657282078392727484403960161502327567367968195964518474668136473304909066797055, 936271715040048048461481233287846070813883810688347433951718918033413293401535530547481043670974789808650890993442126453751341310990301223909033984700372783492593440669263828354406902248805176239347019838926368506006096670615328241555718609763318007468319782198812992654325519079129583403388290296816198099554739671690257670160414001555542078230533767698524426439408630674846387994756648130483657473810008984385456836657635311805440751549429264732681490425883350832655911863105899798910913359184281779601427235662200360645810139724456378806081150920466776290627854801128105891335705966299437864618356447033089715731112155347943511859096127339530612424932873656297457428884691545022206260092025754119688023784512579410816037944231420566566405988411530033150769115238616937516385547520186464782550147167174899986237846333080245388511944936976584398474714956030995365659217289870366782854672419930135419779120605811086290749389652316691757240555502918641946416202505275641744986146949105641807724946503583062832355999888449797475132017194849547127667003143510945642355604688797202596491414287772863127705453257162108151873272331316235446106003666987980821617241799049233286973510031690042340862464820528839860228011544064734735844245503, 936271715040048048461481233287846070813883810688347433951718918033413293401535530547481043670974789808650890993442126453751341310990301223909033984700372783492593440669263828354406902248805176239347019838926368506006096670615328241555718609763318007468319782198812992654325519079129583403388290296816198099554739671690257670160414001555542078230533767698524426439408630674846387994756648130483657473810008984385456836657635311805440751549429264732681490425883350832655911863105899798910913359184281779601427235662200360645810139724456378806081150920466776290627854801128105891335705966299437864618356447033089715731112155347943511859096127339530612424932873656297457428884691545022206260092025754119688023784512579410816037944231420566566405988411530033150769115238616937516385547520186464782550147167174899986237846333080245388511944936976584398474714956030995365659217289870366782854672419930135419779120605811086290749389832086005201616341317380907812170821468520401302037117076164543282274462275802214633435890238729191320272091410103270117915289683910865401460699736173030959844561807418029978903198650607255419900104578664645674512332904166246879911735898306210614210030135658287515643348503397623665253129774529895387768029183, 936271715040048048461481233287846070813883810688347433951718918033413293401535530547481043670974789808650890993442126453751341310990301223909033984700372783492593440669263828354406902248805176239347019838926368506006096670615328241555718609763318007468319782198812992654325519079129583403388290296816198099554739671690257670160414001555542078230533767698524426439408630674846387994756648130483657473810008984385456836657635311805440751549429264732681490425883350832655911863105899798910913359184281779601427235662200360645810139724456378806081150920466776290627854801128105891335705966299437864618356447033089715731083745557634824660152385889993373816369400185017563395396530801578479646100299570789728460731874445923157911163657021874070243727459526379454310489771695042393091145191234679250346377732668669816413360334801008373380870998854734956889936127748505768164634669554677348769188731649798259256938538384393904965525295274748374279042222659774699270614735020096792871320328385238234702271482318848768064251454648086792193832541293815735336077771726100146207827397513141154495876971131978142562588931273405962762500580741785618530965019841509485179356194380601802032845693415231468738146653909690769125805956108832099727835135, 52831440250338314334571007053153058920211801553166761238430181286152080394940593969630295279793474352303490243391657845167377154421620715539553761695332337255686905608503035385657904125006146025036421170179004575428677646185868991289519095561975390427978384013040699147257847422890150172183060005773122213131766252859481337034412027279317461953322683763279513328115333907878091281079379531463498536086788464030714193812250738158826457019533078484382112758346987175636565237670385080092967984020019899845774414829282924437826192815706030122152478875094915884685588666693989508584336545311988137470297495017199949931904258342689617042579272606192212933252406244232900905764127005055563594898159709521608314344658156213083533561893132130389977823044847003097811909039905771028262701500815162415763045187568093784381889695508897731216663707566233240724322462966958941677356482606038483823785890949203365002187882646790965238557960352495473955964885460348283765919090501645009013218013954291384910524456856663404215199562465879572613286743610227842396586781401934241933129452887654644756430379306614710817625763013737859969615975816674283342401635231310239689204078821452614577891518774004402286514852311893632330192036731465636482383872, 52831440250338314334571007053153058920211801553166761238430181286152080394940593969630295279793474352303490243391657845167377154421620715539553761695332337255686905608503035385657904125006146025036421170179004575428677646185868991289519095561975390427978384013040699147257847422890150172183060005773122213131766252859481337034412027279317461953322683763279513328115333907878091281079379531463498536086788464030714193812250738158826457019533078484382112758346987175636565237670385080092967984020019899845774414829282924437826192815706030122152478875094915884685588666693989508584336545311988137470297495017199949931908165558452240850936246033343644276649376875622722356308096607039361636045301417084845952703542936189114124742240631457387935121243334270496441435959432159025599176539164372975309473503451515721353461335613728284362381988087003555301381729022945514653355508142385354781189778560407270288613367619222509840215337874628314961086475714001735435207213177375826169479343980645668364526371833611689102153642561891770478631593262630817415726021518814891083954727461052070634871227731383084202173145406819726301690520474470925296079748174925843595039900062233239736250678666381584985958321302565688351061774164013408038420479]
def dec (l : List (List ℕ)) : List (List ℕ) := l.map (fun s => s.map (fun i => ELEM.getD i 0))
def F8 : List (List ℕ) := dec [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 6], [0, 4, 1, 2, 3, 5, 7], [0, 1, 2, 3, 5, 7], [0, 3, 1, 2, 4, 5, 8], [0, 1, 2, 4, 5, 8], [2, 0, 1, 3, 4, 5, 9], [0, 1, 3, 4, 5, 9], [0, 2, 3, 4, 1, 5, 10], [0, 2, 3, 4, 5, 10], [0, 1, 2, 3, 4, 5, 11], [1, 2, 3, 4, 5, 11], [0, 4, 1, 2, 3, 5, 12], [0, 13, 4, 1, 2, 3, 5], [0, 3, 1, 2, 4, 5, 14], [0, 3, 1, 2, 4, 14], [0, 15, 3, 1, 2, 4, 5], [0, 3, 4, 1, 2, 16, 5], [0, 17, 3, 4, 1, 2, 5], [2, 0, 1, 3, 4, 5, 18], [19, 2, 0, 1, 3, 4, 5], [2, 0, 4, 1, 3, 20, 5], [21, 2, 0, 4, 1, 3, 5], [2, 0, 3, 22, 1, 4, 5], [23, 2, 0, 3, 1, 4, 5], [0, 2, 3, 4, 1, 5, 24], [0, 2, 3, 4, 25, 1, 5], [0, 2, 3, 4, 25, 1], [0, 2, 3, 4, 1, 26, 5], [0, 2, 3, 27, 4, 1, 5], [0, 2, 3, 4, 1, 28, 5], [0, 2, 29, 3, 4, 1, 5], [0, 2, 29, 4, 1, 5], [2, 0, 3, 4, 1, 30, 5], [31, 2, 0, 3, 4, 1, 5], [31, 0, 3, 4, 1, 5], [0, 1, 2, 3, 4, 5, 32], [33, 0, 1, 2, 3, 4, 5], [0, 4, 1, 2, 3, 34, 5], [35, 0, 4, 1, 2, 3, 5], [0, 3, 36, 1, 2, 4, 5], [37, 0, 3, 1, 2, 4, 5], [37, 3, 1, 2, 4, 5], [2, 0, 38, 1, 3, 4, 5], [39, 2, 0, 1, 3, 4, 5], [2, 0, 3, 4, 1, 40, 5], [2, 41, 0, 3, 4, 1, 5], [2, 41, 3, 4, 1, 5]]
def F7 : List (List ℕ) := dec [[2, 3, 4, 1, 5, 42], [2, 41, 3, 4, 1, 14], [2, 0, 3, 4, 1, 43], [2, 0, 44, 4, 1, 5], [45, 0, 3, 4, 1, 5], [37, 3, 2, 4, 5, 10], [3, 1, 2, 4, 5, 46], [37, 3, 2, 4, 25, 1], [37, 3, 1, 2, 4, 47], [37, 48, 3, 1, 4, 5], [37, 3, 2, 4, 49, 5], [50, 3, 2, 4, 1, 5], [0, 3, 1, 2, 4, 47], [48, 0, 3, 1, 4, 5], [0, 3, 2, 4, 49, 5], [0, 3, 4, 1, 5, 51], [31, 41, 3, 4, 1, 5], [31, 37, 3, 4, 1, 5], [2, 0, 3, 4, 1, 52], [2, 0, 53, 4, 1, 5], [2, 54, 3, 4, 1, 5], [0, 2, 4, 1, 5, 55], [0, 2, 29, 4, 1, 56], [31, 0, 29, 4, 1, 5], [2, 41, 29, 4, 1, 5], [50, 2, 29, 4, 1, 5], [0, 2, 3, 4, 1, 56], [37, 2, 29, 4, 1, 5], [50, 2, 3, 4, 1, 5], [0, 2, 3, 4, 1, 57], [58, 0, 3, 4, 1, 5], [2, 59, 3, 4, 1, 5], [31, 0, 3, 27, 4, 5], [0, 2, 3, 4, 60, 1], [0, 2, 61, 4, 1, 5], [62, 0, 3, 4, 1, 5], [2, 63, 3, 4, 1, 5], [0, 2, 3, 4, 1, 64], [0, 2, 29, 4, 25, 1], [0, 2, 29, 3, 4, 25], [0, 2, 29, 4, 25], [0, 2, 3, 4, 1, 65], [31, 0, 3, 4, 25, 1], [2, 0, 3, 4, 25, 40], [2, 41, 3, 4, 25, 1], [37, 2, 3, 4, 25, 1], [0, 2, 29, 4, 25, 5], [0, 2, 66, 4, 1, 5], [67, 0, 3, 4, 1, 5], [2, 68, 3, 4, 1, 5], [2, 0, 3, 1, 4, 69], [70, 2, 3, 1, 4, 5], [2, 0, 4, 1, 3, 71], [2, 0, 72, 4, 1, 5], [2, 0, 4, 3, 73, 5], [2, 74, 4, 1, 3, 5], [2, 0, 4, 1, 3, 75], [2, 0, 76, 4, 1, 5], [2, 0, 4, 3, 77, 5], [2, 78, 4, 1, 3, 5], [0, 3, 4, 1, 2, 79], [80, 3, 4, 1, 2, 5], [0, 3, 1, 2, 4, 81], [0, 3, 2, 4, 14, 10], [82, 0, 3, 1, 4, 14], [0, 3, 2, 4, 83, 14], [0, 3, 2, 4, 83, 1], [0, 3, 2, 4, 83], [31, 0, 3, 4, 1, 14], [0, 2, 29, 4, 1, 14], [84, 3, 1, 2, 4, 14], [41, 3, 2, 4, 1, 14], [37, 3, 1, 2, 4, 14], [37, 0, 1, 2, 4, 14], [37, 1, 2, 4, 14], [82, 0, 3, 1, 4, 5], [0, 3, 2, 4, 83, 5], [84, 3, 1, 2, 4, 5], [37, 1, 2, 4, 5, 14], [3, 1, 2, 4, 5, 85], [3, 1, 2, 4, 14, 11], [2, 3, 4, 1, 5, 86], [2, 3, 4, 25, 1, 11], [2, 29, 4, 1, 5, 11], [31, 3, 4, 1, 5, 11], [2, 3, 4, 5, 10, 11], [0, 2, 3, 4, 10, 87], [0, 2, 4, 5, 10, 88], [0, 2, 3, 4, 14, 10], [0, 3, 4, 5, 10, 89], [2, 3, 4, 5, 10, 90], [37, 2, 3, 4, 5, 10], [0, 2, 3, 4, 1, 87], [0, 2, 3, 4, 25, 10], [0, 2, 4, 1, 5, 88], [0, 2, 29, 4, 5, 10], [0, 3, 4, 1, 5, 89], [31, 0, 3, 4, 5, 10], [2, 3, 4, 1, 5, 90], [2, 41, 3, 4, 5, 10], [0, 3, 4, 5, 10, 9], [1, 3, 4, 5, 11, 9], [0, 3, 1, 4, 14, 9], [0, 3, 4, 1, 5, 91], [0, 3, 4, 25, 1, 9], [0, 29, 4, 1, 5, 9], [37, 3, 1, 4, 5, 9], [41, 3, 4, 1, 5, 9], [0, 1, 4, 5, 8, 9], [0, 2, 4, 5, 10, 8], [1, 2, 4, 5, 8, 11], [0, 1, 2, 4, 92, 8], [0, 2, 4, 1, 5, 93], [0, 2, 4, 25, 1, 8], [31, 0, 4, 1, 5, 8], [1, 2, 4, 5, 8, 94], [2, 41, 4, 1, 5, 8], [0, 3, 1, 2, 4, 92], [0, 1, 2, 4, 14, 8], [3, 1, 2, 4, 5, 94], [37, 1, 2, 4, 5, 8], [0, 1, 2, 5, 7, 8], [0, 1, 3, 5, 7, 9], [0, 2, 3, 5, 10, 7], [1, 2, 3, 5, 7, 11], [0, 3, 1, 2, 14, 7], [0, 2, 3, 25, 1, 7], [0, 2, 29, 1, 5, 7], [31, 0, 3, 1, 5, 7], [37, 3, 1, 2, 5, 7], [2, 41, 3, 1, 5, 7], [0, 1, 2, 3, 6, 7], [0, 1, 2, 4, 6, 8], [0, 1, 3, 4, 6, 9], [0, 2, 3, 4, 6, 10], [1, 2, 3, 4, 6, 11], [0, 3, 1, 2, 4, 95], [0, 2, 3, 4, 1, 96], [0, 2, 29, 4, 1, 6], [31, 0, 3, 4, 1, 6], [37, 3, 1, 2, 4, 6], [2, 41, 3, 4, 1, 6]]
def F6 : List (List ℕ) := dec [[1, 2, 4, 92, 94], [2, 3, 4, 25, 90], [2, 3, 4, 5, 97], [2, 4, 5, 90, 88], [2, 3, 4, 25, 86], [37, 2, 4, 83, 5], [37, 1, 2, 14, 7], [37, 1, 4, 14, 9], [37, 0, 2, 4, 83], [37, 3, 2, 4, 83], [0, 3, 2, 4, 98], [0, 3, 2, 83, 7], [0, 3, 4, 83, 9], [0, 2, 4, 83, 8], [3, 2, 4, 83, 11], [99, 0, 3, 4, 83], [100, 3, 2, 4, 83], [37, 2, 3, 4, 83], [37, 2, 0, 4, 83], [37, 2, 4, 83], [31, 0, 3, 4, 83], [41, 3, 2, 4, 83], [37, 2, 4, 83, 1], [84, 3, 2, 4, 83], [37, 2, 4, 83, 14], [82, 0, 3, 4, 83], [37, 82, 1, 4, 14], [37, 1, 2, 4, 81], [0, 2, 29, 25, 7], [0, 29, 4, 25, 9], [2, 29, 4, 25, 11], [0, 2, 29, 4, 64], [0, 2, 3, 4, 83], [37, 2, 4, 1, 56], [50, 2, 29, 4, 25], [2, 41, 29, 4, 25], [31, 0, 29, 4, 25], [0, 2, 29, 4, 83], [50, 2, 4, 1, 56], [0, 2, 4, 25, 55], [31, 37, 4, 1, 14], [37, 2, 4, 49, 14], [37, 48, 1, 4, 14], [37, 1, 2, 4, 14], [37, 2, 29, 4, 25], [37, 2, 4, 1, 65], [3, 2, 4, 5, 101], [1, 2, 4, 14, 46], [37, 2, 4, 14, 10], [3, 2, 4, 5, 97], [2, 0, 44, 4, 25], [2, 41, 3, 4, 83], [50, 2, 4, 1, 14]]
def F5 : List (List ℕ) := dec [[1, 2, 4, 102], [2, 4, 14, 101], [1, 2, 4, 103], [37, 82, 4, 83], [37, 2, 4, 83], [31, 37, 4, 83], [2, 4, 83, 46], [37, 2, 4, 104], [37, 48, 4, 83], [50, 2, 4, 83], [99, 37, 4, 83], [37, 2, 4, 98], [37, 4, 83, 9], [37, 2, 83, 7], [2, 4, 14, 97]]
def F4 : List (List ℕ) := dec [[2, 4, 105], [37, 106, 4, 83], [107, 37, 4, 83], [2, 4, 108]]
def F3 : List (List ℕ) := dec [[2, 108, 109], [4, 110, 108], [2, 111, 105], [4, 105, 112]]
def F2 : List (List ℕ) := dec []
def F1 : List (List ℕ) := dec []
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
theorem lvl6 : lv 6 F7 F6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5 : lv 5 F6 F5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl4 : lv 4 F5 F4 = true := by decide +kernel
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
end PEqualNP.Outside.L_meta_135866

theorem PEqualNP.Outside.L_meta_135866 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 9 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (18154925720466309120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, hfan, _, hsz, hnc, hev⟩
  exact PEqualNP.Outside.L_meta_135866.refute_core C
    (fun g hg => ⟨(hfan g hg).1, (hfan g hg).2, by simp [PEqualNP.Outside.L_meta_135866.NT]⟩)
    (le_of_eq hsz) hnc hev
