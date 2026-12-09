import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135899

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

def P : ℕ := 1023
def M60 : ℕ := 89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068607
def P60 : ℕ := 89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608
def M2 : ℕ := 8079251517827751825178719172167487990111025667428871008032586356881163784716972723299300352880728365922179490230474504873529889787622730273772038096612070780157719341825249022937549437597413026699014409596016892069198054660654939040459523584619042617645411463009076260721893972885266452151888099780982596380478583347417085605171243696641142373714044008831580514519451414832756548177115078537564648216044279181485900929615464339399587788075411476100924403308321807806781421177705052431289275431732830867419635645164174483761499317088249659553881291597359333885900533858307401161329619651238037048388963402764899057663
def NGOAL : ℕ := 8079251517827751825178719172167487990111025667428871008032586356881163784716972723299300352880728365922179490230474504873529889787622730273772038096612070780157719341825249022937549437597413026699014409596016892069198054660654939040459523584619042617645411463009076260721893972885266452151888099780982596380388698690673969809784778437101691137033145159884465185882736374253890210274364596971210409554840511170925843989679767660570192903668203164854500687988584745617897474465272309793138165631109783807693094169121671599342423975917018218816924736326945715304225278516014252041355996681998178895971285237952786989056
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

def SH : ℕ := 2046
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
def GoalE : ℕ := 65274305088322031668234544419789023911247765565461486274014592705247119248222341053051675745937347396305631669652453927374223339886612100453952255490710329871622311033981874896272599383398982394651754375740996639148519927462357046604520917771536663593550494294112731504455253046257413069654248611474876812917933686055111736621681601886891308787473715839551466831439168527691189063498274991732138471355864722492830717894889869652156045880488242039968529693761815084313026066354693354270865659439560755516846923123976023088245813450862301614824255739603546951332405802898007846889124893775771549053912229655762163563979827368060022924783060992083308050891316116219927266636540477247994253415000844771802975857762107579376821441466971461375394517299852991713369906080333809881359335925661723155173885207623494289877439906741164732161614578024557291445970410692919457845663693219479864400005754599290753634137552269151275961538882729836871683183963465424239919080043345481818851057854513381421076614836549454136192707161138191965219722914890196912276732569345662245879647643066722305602122366597380248120418764003164283593052518613564694484343679030528362150120656664514753642612850752203431473141192861945091576744266509033322410147839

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
def rows2P : List (Fin 6 → Bool) := [pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54, pt 0, pt 2, pt 4, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 20, pt 22, pt 24, pt 25, pt 32, pt 34, pt 36, pt 38, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 50, pt 52, pt 54]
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

def f (x : Fin 6 → Bool) : Bool := (18422537960096137386 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def INP2P : List ℕ := [0x2a82154015410aa00aa08550055042a802a82154015410aa00aa08550055042a802a82154015410aa00aa08550055042a802a82154015410aa00aa08550055042a802a82154015410aa00aa08550055042a802a82154015410aa00aa08550055042a802a82154015410aa00aa08550055042a802a82154015410aa00aa085507fffffffc00000001ffffffff000000007fffffffc00000001ffffffff000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000001ffffffff000000007fffffffc00000001ffffffffffffffffffffffffc00000001fffffffffffffffffffffffffffffffffffffffff, 0x2b328999559944ccaacca266556651332ab328999559944ccaacca266556651332ab328999559944ccaacca266556651332ab328999559944ccaacca266556651332ab328999559944ccaacca266556651332ab328999559944ccaacca266556651332ab328999559944ccaacca266556651332ab328999559944ccaacca26657fffffffffffffffe00000000000000007fffffffffffffffe00000000000000007fffffffc00000001ffffffff000000007fffffffc00000001ffffffff000000007fffffffffffffffe00000000000000007ffffffffffffffffffffffff000000007fffffffffffffffe00000000ffffffff800000003fffffffe00000000, 0x33c30de199e186f0ccf0c378667861bc333c30de199e186f0ccf0c378667861bc333c30de199e186f0ccf0c378667861bc333c30de199e186f0ccf0c378667861bc333c30de199e186f0ccf0c378667861bc333c30de199e186f0ccf0c378667861bc333c30de199e186f0ccf0c378667861bc333c30de199e186f0ccf0c37867ffffffffffffffffffffffffffffffff8000000000000000000000000000000007fffffffffffffffe00000000000000007fffffffffffffffe00000000000000007ffffffffffffffffffffffffffffffff80000000000000001ffffffffffffffff8000000000000000000000000ffffffffffffffffc0000000000000000, 0x3fc31fe01fe18ff00ff0c7f807f863fc03fc31fe01fe18ff00ff0c7f807f863fc03fc31fe01fe18ff00ff0c7f807f863fc03fc31fe01fe18ff00ff0c7f807f863fc03fc31fe01fe18ff00ff0c7f807f863fc03fc31fe01fe18ff00ff0c7f807f863fc03fc31fe01fe18ff00ff0c7f807f863fc03fc31fe01fe18ff00ff0c7f87fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000, 0x3c003e001e001f000f000f80078007c003c003e001e001f000f000f80078007c003c003e001e001f000f000f80078007c003c003e001e001f000f000f80078007c003c003e001e001f000f000f80078007c003c003e001e001f000f000f80078007c003c003e001e001f000f000f80078007c003c003e001e001f000f000f8007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000, 0x3fffc0001fffe0000ffff00007fff80003fffc0001fffe0000ffff00007fff80003fffc0001fffe0000ffff00007fff80003fffc0001fffe0000ffff00007fff80003fffc0001fffe0000ffff00007fff80003fffc0001fffe0000ffff00007fff80003fffc0001fffe0000ffff00007fff80003fffc0001fffe0000ffff00007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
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

def ELEM : List ℕ := [335384695694854187777796504346538401428975098380108330291697857307980422036398755902277528036703943300598943975541452754628460718496649523989935899007589535419613195623513847641016260988777293480568240724659716871553598278863568148173034981613174988633456835956148073796732926686046898393630419292858556892683780340708572022995033470189916315378310376784131642787861360307369101130897928510088334923519888472811336407664864152259989255232334918015392404785795201323663019759398315359619417946121505459294619727373372156883326758755470832699355007973186566526011930081034795268942589449473614756139107040659368837119, 5453168081609090981548483588742678087304897156729328455476538928912434029545738261180996335574813291362044655584444427406599064492272451139172233050057033240453866583762703020704137526251586951163326477126237125896071201156475858646807678231340693920109496505789758365044703827724754727609690878410478770019632333613907141159318065392446050073235166869527383475540289398296771221787385140256041610865725196672225028671881426779430771375532036902829372004840682730318110082155156687470631367171463878012575638434103337529662214983606324691467782542739405367107287258122759642754973045159572720239522928325865999695872, 6534338375808016592947131870153005682508934146151562773454531321513832072858778676592472737292270812438081611576735486342884434753137463129550152914309063814621711698817852546889771466534285914473455791796328703170342344712446730615690150651118795633178585769170386880516066756566068991503027181170661016717203939478250719846946494234725353524317817588074310669523645151294870297719149342619341941722654251644309620526267916000557200253807739086273095026969060554682324598898424939958496818266412133576744128598675879267868010837653935912532983731606238712269973177032314227038948682071849373569570830993419512315904, 503077043542281281666694756519807602143462647570162495437546785961970633054598133853416292055055914950898415963312179131942691077744974285984903848511384303129419793435270771461524391483165940220852361086989575307330397418295352222259552472419762482950185253934222110695099390029070347590445628939287835338980728182706996063660570416847429519429066550718066592929898675139729511845736014554930603883806542780686920854851248941818074993582612694414905874106321106535268676665149934410664356105624489323359567441480398615242534940328567397338157398261205863565361364397280927825811925568935699129414271047655825080320, 7574417725952654860677297882272927955634340208856003330481859008226349076921431047003975852876966843823391424690174403808069389078587128894000363998081618647749814467691744198566948413029835802667659843624064211460516146694668539871408927853833258522432421664429409924250373882394367716616744181901513234895124452673017204792647477707299732766227802958065168224705403589787488316923287608804854019134907578094899688168985979135348136424080872798395466985573899009748443303313383773273931576071033573280076781634843180266890736252136731698232466251862835128490570754174015917250268188468834738119654530036368930766848, 8079128239173592722599881153644022476004603778116343230072013311217749748713817010989195340743907494296563431335391819543239663083359301558348457105248342590305985224885935022843938544636151905202912150565709433057481302711964527096958966599968568973248957012553311659587858506588324070142177404403566957899758262117775945334479636715498469624372846834240748846481622133981215098803609497295579424638502981637903745797312481787290997628991850103374166623476040503792824980384095514421951734332713309666939974927983119295086216544034903124273278204793696772299066370179704159111197732503599747374218874603624474869760, 995999253730692000421446511995468016838029015025663129338881677227132819151841486258941897884325119488115954219961159738575572511280619903686525763840114163519293313503071157963995010562413725072030655906393521744318909146443185117322060550860495141792431471335711109260582083520315060388875086808518816897923839185902150073669087966265852239091331207016430432661952972915216850190051944499331616038897903139720542450905052378173584250001506159068875341160167811635868985602398802155888709944600802656513264066515348487901461111226593921405668041757064453307901371064458842637662849051309326554652057654197955000453070546691220952860421303416021642897254147149324058299964843927475906314885294112490332181982476582516656024791128972028452960543374367968562621251167750528219399892081345819619080438667645957020887803143631717748260608940807593403718303094581061864847553531173308859298088659219019793428782130969541606448692211736741015083752944467545646246002761476933528744517999649794808509032590634869853459883323445195662578442594341066768327466366679027087306021578076666585731852779926776280488728744335177818945172191510515774459331251486970768276492547476727543217888773118449160118561009982311585720049341377592426495, 4078679179257616517606708266820823870454104654492973686214077102748061418004003645588062219764866671143094528952261052599328791911121390821341310014895923484039787149780096649225238765933246148218674555712771326376954438359129070761685494444820973353785754447151309494912984320705515010588821663961295643607938710889123578484193194244910626965068107639693742170890045574287690744324175283205078594522260252797815373007250437743145096232667490482300292394887672362663794537308192302582287026974069626655776727797687598105788756050749116816687831294319437856587376422294504948170226976182578147998784698879914087562785841004237378998109152292254148825916581927187822408978394558094782516528315574535179708905922920431844908296945826710206916619457708956039407710603167909557662501411827629414615311252377208390135078672202148599070032836676480048330863255254185880090292620539636739066242645968291909118304810237044940676524891230090783128989299764434811521239696743130944569427970224253595985881752753291064926660962705739587379942911199759978713790760763972405681997142416884359015329488870204249440419492929175363758824486627148124039547211118281983904687889993203882897909442523409284795220136333924168492593537575529614174846975, 61209819120698757628690559211479133254110397023853924298720635225808483589046884051354795216602791484211097291963618464527847327821195841510223281992991880357214203389029857797681785686357965506101244503374091741366543349649294949186851018605597763887492945379613782937500985236987383351669884053870175459194388976944333355710796891039633512570641034580894352102307367686196639256281797454197701738467513562614823752390414457699369444292465831543650142474412426383808955412845190130557194114314652336706985185507526847646484769411803665793715690071060490996507373475302360208694284491972763256632910979197091946999890471417267869091192580945265527178944559324095595043901717535788874702376402519383969691421738248697434039718922839886096641854068839264234032669956000484016253428145060099403449441069741192277168505918800589718272964201351183063374265908643846274358338530134095908265496819113584653658182838552950657742689589619896792213911901733387823000580197323844953778089473822978475264361596959946859211453073753112626459237611270567170967500173187791816427847031037554389292435164375908511792073196652098265631863648226913551350969600002078505706660786120204613975318417054622064809491115173070103404167214434446434260484095, 12481741847574986991994824627427378436969824464153142232055590891013671924616133765197636205358371712098608650615089873518994716723131728625258630185106396388987351136985461252057226106614623695820963236304820998834896470471522712880965950099771507087849595014092207558726404872373518073741181857385200905859443023977467577115743222648499210853077943492316980995579832875526953649992026292007632110609857980700136673915316825666396683023429967384964807146278029721073753919087630594703637886736153958674039392278353972542936982599580923033251896791051252448822223829978746328738965263124721178184022738377659788097273594383232983556944407988844047370866464876020550962148499210079314923930178770973745560577475778034522288863148251655904292569998118980600595793327090030703048601360234541076964082114900929271700584357089126628383937466081742440218202980953792798078180851106937359857305260220132802766771802558402355435471641711320221681530258155987386809994951891889164069787042389532207613189171090128314218848588049236801661990000334825493741263093022122434414444130540789819074085577858048082407423157794674900519422751327937730492782660447663364466960614813926899380088240991796320233659162721492879075335758462404443804532735, 21216788588011933722009679694586993905561399023348106634521392158681681359511155003734218785904862726976493636918222823774455890120087674291476771535689363166772194434560906334769153817783016545607965886756836757644637721853589123279007900351561479325383432987600628625975946384604865239275727887407316362377543755234516120047712603826920748504448514791012121429322877642108764597220567335622529180352124147783306763163614729913649761353403008223018351341369597190215491356370385197647340338459680773181467177252848072181436082513711614236544986346211968876587536933145815486501178797454760274208375732888190956625737093136433854163866710434494476434999338248587906315806482661663603381989245076507156513562267632189243325574103620744243511431873710910438798205549950514272675879974032261459154726307123886816404036054988121041891964147161567936092513214788700888154558611525160893565878112512861760954620463296674555042126046604492990460311992343211708490423225528017834276980983316635275390572402275938094275464216574822509077392304708759693275317922986275389558366230802482758365334669665714729893547237347041426241828643423784234774298908748648602738271980854501953673888643555052925272474633142898056286330660105291605806678015, 62564647776573182308538554280915763473156186537723111623818621052288028808772036385253755393047643454909275417859896952143305998509667927824799606492231363528683572604013863497212056918704971135618081127496393373960535542253648981659407651660910730456178795017780099126485741173410726590998005573071742577101995146398203608655750975649139529101218693985215214840301287003505163603895987313824421124253806712407915720955823535676189312888603418661931828182220411600150976244062636768509610627823573984871780284125011815018614646992330632794998164288365547284336170168847561312326412944593033841309617067776313268161730288629397247273109059894858219408172973176658246245569875058076438712449931566024172903077076551379296193470040097308705197314467001240617126981645064454581365654101210501235844715528844686039368179583639913145752270380737377192447125772855834702677128261201366460629644804369532724011439427763257626857042547294774078941011474121462966896805419476209897345131776456797162894725802540151799678266267500132796570543293203674858579145929689033245334778354830203712164854477315175747414522047860519090997659159123151672013688301103615987854313622718640936434695901664678517131064929584598027995814729611667285223669760, 8079247666280965873098851454015848105771501305543062543530533678393995147280522840091650453019582258321666045142122668110038816412475224413668280864580313435379371338003911802420552263495770677952712491164562878254906715621280193773324651791070937471779403871897263914423751170629344249266964926099767704912659235700451849439974654591592891846072138458176214677067880045841240024802878936635954608691282649122655427939657497179990682105647969983922516722674061048829305604762590520240771853725699695906314936762688059648669479777957607473714028014033933559152582291435090383311847584900089978126653050706812205006848, 7574298298845281710178327581901102325867442681429284017023338641050103678354725217901520740601292079798288810883443555241270235749471206038680540238749647802676428354573767418990334694170217029917859503025210766263090733785352873195043242662730890023901974805085457669414481218353347537491956660205312487882223479090341300687152459831205310544528511334129702394119145677927463390924018169464478835082127910610148006026640963742648451947424752917847116886375878464711962678934888767455111456678047187040701819800138239913307473018214027348791716442622598341637054832918629693049618336072344507367220353933181200629760, 8079224536308179515700046344178210001820931560122842333754104015547486934377671673341338771118408857073356730950975325084941752568365953568327231328530258094038923447900291551638136022834576870780781654029931105917653331089826290083610178739316358290549401752087327596923402503211117432821047786376095760840226171638383696137284906295781761937459259019417543938457613109030647999694401475916932852404850901526377285871514315645391461460408497169355629865004283128249553400298488792370392260418064322288857853754665442792849468654878598189125813799015520028800394646528585643250945604725034986415962905758699146444800, 502980746407694488566529565985620076327134865563663391755456081632233447390743471501272861680554552174105116347728673590240601592738322276006129625229468799396481570420914242667326913284740974642982857622767902447158369040433589235608340333071973165649740514400206173359555393406276984911575246966759032398512818662099245260855300836564137206342654365541271500953907700090296610954944035933577176117458622892213380780649415083717611162165965628433442632578078482078540256750756656462223830020273476701441688614798075117479282829484872332485621804039382607064033088048399443686064053347500460087670239892581153505280, 8077402309798905316151241438504870554087301544869996034854744864761549078827611764778072058008919715658081365448275603404425638869274614517802178484529541651467580496132452301969158957653942047856408715215167248550484934118654988860353111146044735716197744833710249644104782177682003086820257535979226298353059703747877159301828665799244287393466841660660274974996323034521235419124903256304111495728567587968714522860895209814287724280764123969519786643644395404162547017963659098151895512948904862182367922291874462920470803182614376708079033355476708684169622203346825166539683639219924881431541025473546617356288, 92459696030826192751200287865003690501311556169791064660929426770631148417416079320086923103043116208475205210979535586441287057488662183089362063461299411653764994562668059313846859059695032103489495886538217361609994308903233315369180208285289184862084653382390840691094741434977386932274861574771881045477107847041554479382324902874892190027848122959842638979230405982409644120367055673127290146532906872086162942018262878487136899361523290586216035824712121164962014874609532700419227753200421068426784449115961662468009850922387491590294647332307886309915224471678536396474817845555817527775610478138490880, 8079154977091060621434186279801487343404847626636431881809340183997537300616966529872485048497915198049285340241781566921145458909658030884607214270620454384532817227970910481905524787703670510858558289068609238848122129625601952848878413571149407333854296157883373046782877696461671172367475568361949603723242612522642302771404822326807789770845152327288548608892677293368475593671200472137818790599412290383308553162031673584037364110077883495229544778560476366115682465305519233717912055365222679020613851925444793118895392803861615639132388885791815274541777971110866527419693082760533002978130520592076320538624, 6534311637890548694112826743995540815108690297631474121717204448734044520955629157709183029538263108685359702670345738964978638926838733803291395748936952020394879695732877087828185223466767308817809653293428897379701517798809304863770703679937957272573246623840325493321047566692721889277729017212278370893719589073384362410021308623416033377845512095026510907112589991907609802851558367777102575761744942898904813161548724203810833772721705694417716871884624692359467113977001220662536497233902764223070251601214205444058834577827223397673873050608120210027261576101151858730453331814916117965659185004967666647040, 8049294347760438378933579886833085526526694881975096442551554184543405549309325195255401975957428231643789868758852301074041024910383255027060312380875098895377470041601942143249623662513183169448802160626252667066045501880255746122735642079715270814193212068368085071524682890592399933779472966192530568336292733834870279491021481758812091693709365968456430774244771653786114257531283558355623577918921881534589576216347341041609803511317070781342589792941244748670384134232025047527661669516640831306905182525362114657957388717162611239014465766212816128613966784717527360491905513435419162512315463070314703880192, 6059461754000233074690849865592848111616579473032469661384836145196775600470884528341046614211809424617683167508057589076912798921341336996490204531515583566994056124907654602207096217050938547692313474794140247564812989526859524364363436425236783341417795365231711733241757748368036774340298396879643683276035658316397645148572490183212994596836254577683048119984277087296244357111153393068572382938639948204619732478906554094295533166571541103325972219601714815760383767979783665704766724820804875549915727708156944876801358372628056371750984217256257712146577146488802783797311357105264949176909897959473739202560, 6564018163965591563579526809042749662579021418649732135364656124854437998236971429011445542164312259779860083297128889384138890733764803887250996069692991173075586994897162750443332992488881270987250391385809537687113883378754836730708118848515991345526113922604995137230546574559717814196048476860336557036861605521993466459520657658438456863782200667195141805434911936724603075439862097822849898948790574717120782408253207629343667331233631654328631964768128454263018612614444236335468702910232878908845363871655235473137915269822058555002424880564997110073021642637378247393478748516232984585492709397456784195584, 473397255384706311034299817630063622073375375071993133527421982621364707676405381434443487183014467609119944242918776090688235097117633528284060693127456944675544497355960567907962865528570583707057761497508740790558858751987246107241584275022566770602657100499613853980619572035421524897424333249612295019323062138964249451086406993134326179964683471597235457018631889709996734125023259351422646657670219707875758972865957313031607916156720126359368936307253206954574662949130638033692471461803743991258332168501042409972630508160444754868716249302447465762312898792216907471281859124552088113492392643618553200640, 8079146728479262623939573364492602902462813767359621079933149221767386152798244801977225067598708515837685117183211210775646871974360442021820901468442551597302997449335226129296473452692338789611899479631771216588943852855072889114379555053587287155772516774720834761792715944133359153002206646949433218333065401566870600410287829298413856406395943126007093567512877316309721036896584851996885934278982621124225952888055758568648816409250371435057472651780875180222529129539816071981442344644072665350940337364798264003855903869300772458547927465495539948704897202860655467401155195249523283891589230091718132498432, 5453149592303421080208791377894097660846687167486050605615403018362797625461310470192966608720012269820922969736625036174191855601271310675699788686862824233456854359313411914251602618195400066754339148060175342364608651013367496629387089777721975737585936743622235262839846390179719644749661635864612509586325194164812486083509872809530663291212070577761038754509034215968265283694409785554735101225245557185902821581138149998072952595273515571146065976535848053888405932999436129911140756860104522328575275997288192820892527658340455357193133282037562190701456425441808334465015582413649183722152572837772342067200, 7978038198382219564408104549700226991745858692706447476098728688200918882372616260237405013563734908133875460484787964464557222856702527897021721995294976469850786520906175161934310502024768118047062737150846403478299923661857665849301882779985311545076457952719966111211975048759984923000641907698187884346418573265931785935554146779119946454850502152255457317953558065782166751386054674959895435401486713469132474634993533362093361898222107351351308176102908857900014548619101963052547301779698860264417302862535998487997635809749388336238724217727149861003805045605709849681120128028298890897222011677066867507200, 5049547609179526277817676921315379051193378672878884309859669248937864224094553047947567174888045227051560619789830866750111230714157052136150875052843675418352894530548272057336775437256654635783923583599454933878287424189286732668914723305188640897465460217499202178083102661359137521225793152613804120568338213020992560016411396320625836384612467675337094382292134922302092787324618074101000194599146061297992242205873872552685545901390802349873530814311672882166538836849438497692015641462798591028235117206410519308555315425993668053461524576875090634594052966691065710324121105600108567461955446685168062955520, 5553857458074371898836023500276931610685990735488296787415777029646244661075391820815135663524306908845191118941275646861456755737467436926115685309410079140609073554445407309443893482035467895233179740940344271531426568635582051677911884069991274648047423224299308699856276581523716779037325824087596154592174976279983057820248438240449809654077131272816635748600648718550994311851617339095174466436854976797538425740272834391138168079830818965063367143593807515526899763853127261097052349725881743991009686078556008234578275886538996153127063292731771736682033072788681195830185890533167180051974425863049755754496, 402387667077000364379154844985554078762369068811194163498308685228160001524944574219276964105562297467751952606480959677084999832549988499041451589158338402974212822752566482721768435699284996150999097272882429671975029939189159191155346633769181755012258535424671775883526636230108296162810683262170450766438085516631079402730197568843669938587102147428814319869539354885506421781503815715797748312676762655373523786459841330110678289283830632180910735353196321326478994967179360784243373551206623344925519797027727910326474037395895935678876648268839493990615549731359374750599080195341239316962773510472069021696, 7568161239493802337726287569776338165198091822103583628824393105067529426141810435853894783047834966493522533544300419375468778063702587711917742595743060252704364550387859127279666299692539511493537372858678861514110801560359802704405517211710616895088670815446605478019310136975388188124376694367417469589439261556780191355745967650613459176561332798318305245626044575180531618588910573015608473713033467059095782795571857142840227812212784266034491155447069754752825497623886672854530534838132530594864881146974734432181864761464450774926307513153597485691542524871189246131603460058431831156021069627170364588032, 4419345217923305236769327889119345604615739480777307600106677145358736676262706501919574289819249137306603733616879494374014721181707326556804643368623036802371213732192696440314242693093333354143244896063886967552302744308562786558092311670748872658199411459513539767541460447315435530988341365213722317147397011535377669650518591976557944420991651659283388899437889974411109900917623909859775078875345981257438866402577485637147743817126991723067975876362673530247609183429694954574597650599743480994454885885804482365348361059795809829074458761192046593685717910283884623662318267172990262653072689692115147423744, 8079192437263317251333324614000147493215488966120675965860073780770907872489720119223957627660241736147758964412447489904374389406697069565000973254102952926127944040228839375373403530101768548921491819541857214964262654963872369088059774692867095184782586838909322284478221171003519645261424325718586159860070201798181112536349816435687331166430454957691945574465616117347503699397470816376481709816068261563552772513447037692691306849936281480695142117828202253430678024812511376006400582893841411134931474664439311542083901338092936606018268307211129487904939904029468179681677008265743598151359075324115382435839, 335320497605129659044353043990413384218089910375775594503637387754822298260495647667515241120369701449403410898485782393493734395158881517337419750152979199597654380280609495111551275523160649761988571748511934964772246026955726157072226888714648777099827009600137448906370262270851323274383497977839354932371840660303404821124853750001054773320702253332934914803867376941080500537036609429186049745954608547162309691530308246859680034287903540694416910433633451685809975330982453775170569384993403991303119990917179909885641964697437350954364905555753850920138396231270774698463313687329763978998906320168461271040, 7909740781850155164326593586427556354602981099531998466730449579249815744858884858853373322964935425046518051862241870205640222272378785976534906989046900650228325153318882934168422109445906632793492424684799569520495338310659505864038383381974243318275970443949969737486646079252791296752419751286655277200414620056257174465434936435262769184387162093128572724899349886276653051724364707137692336864014251344109577963592132921864800213825541289753880400894857949395165585970810794659916625135881599926083773291385249569871158133410121745696275956433370084116612361649333695824823187106446628456760548886559183601663, 61639797353884128500800191910002460334207704113194043107286284513754098944944052880057948735362077472316803473986357057627524704992441455392908042307532941102509996375112039542564572706463354735659663924358811574406662872602155543579453472190192789908056435588260560460729827623318257954849907716514587393612957468602350207574742226879897218951241720727142593915063818204366329820830177250017194413215223601446613058710365743325465487666426656978989464836261676940737101971293973634368881273478813287628070831302853902904877482080785235545303402651610899970322605717016694387590811861724419033088190469116002304, 503077043542281281666694756519807602143462647570162495437546785961970633054598133853416292055055914950898415963312179131942691077744974285984903848511384303129419793435270771461524391483165940220852361086989575307330397418295352222259552472419762482950185253934222110695099390029070347590445628939287835338980728182706996063660570416847429519429066550718066592929898675139729511845736017587192502908628681743537484258176552177923577174630681325375917643737088072115022498205545423427378690973947644683980153181408826502318040629328644322818184610677939764673184257763771409913667922506476393403866160202710725427199, 335384695694854187777796504346538401428975098380108330291697857307980422036398755902277528036703943300598943975541452754628460718496649523989935899007589535419613195623513847641016260988777293480568240724659716871553598278863568148173034981613174988633456835956148073796732926686046898393630419292858556892683780340708572022995033470189916315378310376784131642787861360307369101130897925477826435898697749509960773004339560916154487074184266287054380635155028235743909198219002826342905083077798350098674033987444944269807821069755393907219327795556452665418189036714544313181086592511932920481687217885604468490240, 6554124901246399906702061829412835002555658994483675681394614523740902689777573844871787940540298443999267259390331088370387405406889023634684048351231682053590961896204059349258812483837349485482652191522649259514856703823318801359035462782716926108076937871460125718325719968561834873298374711630444710263642383507412550921995936517200755750627411810556228834719831228192296327669942066817896950055614095218999899911406600966997517081239277216284522443076407887696111749840774013807691367795022263124040318746150761839377223214988333106351118697959832220428666945028834723350911196135296671377521792976128873332735, 315598170256470874022866545086709081382250250047995422351614655080909805117603587622962324788676311739413296161945850727125490064745089018856040462084971296450362998237307045271975243685713722471371840998339160527039239167991497404827722850015044513735104733666409235987079714690281016598282888833074863346245336311546740947945591187714514089068716154302213477591675283409943071180105204311533326590560044898121057022526179185819672427800796788003964988678447868309875868817049241510424868417511375911998429579898489585374114381421073638881220041619593058367318162084514298956980075386026316948188145057950007820288, 5520294332585944926406843529765513769558959542568640676769364329401641117232173967603755887541142369684142297822331907043170858655735774997134534556292397173890671230884505879863974830107507580543228653002308556319641446142546654000877148790441081072068114318129458588252418996924062761894780842195223693067994095391291085599938720012532222980774801160290843840785950195854115303533516451375702975607047674688560544140492800280285140189222611795875375600374818157066071007007482032523130432918101803098936158797644818013689265286557496563725731755860772077708641531728797568518797411529312528515581761050007849402367, 268258444718000242919436563323702719174912712540796108998872456818773334349963049479517976070374864978501301737653973118056666555033325666027634392772225601982808548501710988481178957132856664100666064848588286447983353292792772794103564422512787836674839023616447850589017757486738864108540455508113633844322018563324627582374378850103743407838676086020671277542200562750025019384766617390426970182197410456475820939053490651405620441541760024969388809251659774575702094907072970307120352199483580372934099363831891672856276455804298960441405794851819855924657656474996869505118223079733806480080274316517519130624, 8079130285807489238283835281775394487805044562356518863467975857832665244455383542334701123917986598115542004354257166746501342122265522010506155697898184832610670269163158415235876481350480049493987358015488171533646859183192718965404749511509637788243934428489649551051780054258381875631211061529409107798164831221511318691126224723455732908414064533441255821400943086099784074349967945348791499365213923520202917769509926607528794641192610222294854074772780775230042628301945249718391571080442727446617600161656274617798100915672159686104720838573362241015906325149088433967739585823677627844165592179544648843264, 6550118284320840136648275197407341136578046658653962544572112054267877563114658855973620853531704628025052276384832778879240709256374717580492954937413312379444229848729717899153370228718571600597024383846245661196694306670846305485931536793619547858865341005853707342315420742300583042332941325612314759884511712060991424302136492292511849355760627468340214007735647666568203700825607222620657642602899233466971885789287552653860860708522647248459244454953705981843495139441864844385641731003791258122693694884164217135030044358491660419983297336356674489189636554598072127507618532636205669329643195030079467945984, 8079130646978176858698650716151518960475710583104785151714322189588238567233307047866260968007529969377714693710527522135312226658543090325592808390718745228311497041682668425657983176064773251427706512271331478323558427972232988118659887672369826402654812796007826826016001503847215606011628765728087134250824814004523443401122681430742308782068397068594286464033764430591296246505207671475828924316986442675902771646956534516982523525698626713869093036766323176071886514383362583139921331025818740950625156051153391415053341309844538668479953846249235359548701405974034249552595114646495042823839902931684127932416, 5516287715660385156353056897760019903581347206738927539946861859928615990569258978705588800532548553709927314816833597552024162505221468942943441142474027499743939183410164429758532574988729695657600845325904958001479048990074158127773222801343702822856517452523040212242119770662810930929347456177093742688863423944869958980079275787843316585908016818074829013801766634230022676689181607178463668154332812936532530018373751967148483816505981828050097612252116251213454396608572863101080796126870798097589534935658273309342086430060823877357910394257614346469611141298034972675504748030221526467703163103958444015616, 61209819120698757628690559211479133254110397023853924298720635225808483589046884051354795216602791484211097291963618464527847327821195841510223281992991880357214203389029857797681785686357965506101244503374091741366543349649294949186851018605597763887492945379613782937500985236987383351669884053870175459194388976944333355710796891039633512570641034580894352102307367686196639256281797429699295188319958154406342949154159386544579413029890608520040817355496002200317931094967229091424605210952944810138296004023152063792693539685919712745234811548221302796649117789669092187980314967971612513879803030861153605372916297736898057595135087908441980094480675241909447923625573247589565950598528919378246401428815699246457467832547812542375597469051446494669864366822592098778159813039784628346014086663316182241765584760113034489520520970246525055623654481577379397538934245451929710883051757352610281195490407182950706476516097150269474896062067818279622928928393057178220613446193184854057121329322751197783970698463501748333832646612678280753754616635063955156567542398054844876873131865715271121123863768863255017983664789330693418701135300341571836885992637856761470289909109683409223076124866093140679796201652165420205536706560, 7909618796450411369222680625891515710085532591805059611526976028804925976615220865569035981721661781247692221781929337634763970144630087556017959988902627002274082734854376914101885969693377679679848074773722701227862979812308599352115469551445538801001801814685595118320851480624198860766340158183151842814505435093912053664131683549221767857636348345192473175663940784268416906292147207730802059402845906506483930856000311503867869471918471260554670987575912065062290768515609677105270526001647319402409719647074684710439227464460470694061533249763946946280281881324069501280320502818531888189475109316585072885760, 335415515593531129842046904442493402659142202232164927313251500450237299085871227928717557011071624339335102377278445933157274480849145744717632353028743301890164450621701403660787543275130525157936070556621896277340801610299869225944824708349270085028410864173942204076963291599858557522607844246716814186335644491087011227266841052865911310349386983186364342832925526895147144445197465388511445019253206156081975957548172048838212374688195637373465988082822308397234105115058159451343043813000726355929187222469971064049179296836019060722635030389914678339010881339677844729340108651905651358785439235263262883840, 6375059924256703948713716410679557192998829723080465083736450800277685405588488115964008939000485736357096463670003439804038288986086426015346244993600554863444419123144961647479071460736652270163685315792479408091852228694851021769191159275251827855152900098898120969228837463058317790938581285712718546622191109971211734252372451338942911225692121998919193531931520660462517048688637720911243740801328581850934922873829992952226330765858042882083727135246736696451191755925837753747141571588419558757685267390615973094234322976336014992748237482128512086304940218127591298097300456000670828187473440771646578229248, 5317806053897526520737113484639081770368291385419680418858541705756637558444516097427085150958420092030061921527484839868167897269190377802178509445615901020335703079049983045817954394389511299884589648448043220326270777482079505463018287727701428734140299241115650028672120418845876385334333608121917754412570346927584535754641363302996265519139954983387817982447291959493424575165479752767270848782431399897360154041558795582010264643512867837659150685095240318291961582477214945628473425335213222322694346169049330580242873442021899637347309336913907042564248412242430094784439181207441108142353474406743181099008, 6554063110961259514067387931564206469815880611467784867248862932558233384521160773514091280887586677229222988688411120601325242658735044395275883487847474355774514897657888399543392129800354187988866884252123522874152476831679420389635575762219657325949163828558630259863500301405530834048579151639945684654396995713754881786768801512255733366265353921458569724287979541436088874777678921917244164556532276331349899044916097791288733757001622449458473362014528810337320239411625220941212115926999592939734000132864841712346663186739935168812804236997938092072428446973400793221829302516048116050002620583697618829312, 5520232181130116913357354197540760764148515138804483574377266406463398489197837390714499383798887231651925337764141583885297811371304227442639717000087629080373397459818824919726447781356219081115724191475939512889025650361867003878222123609083623675529461907709785854825977880178924992264567578006046641006088724814621291754715128300300624722758410736040154087721277164606395678486013580348012765156193336645210689396555689195122627980478940537475087557319396678865435610496915906235121421104703119410622284294861781089403464864136719643812184287223004830819607952848417822804859989087246558208388277905437115809792, 8079146546012821482375838483583831684498987704794090715558693002078372547019814697620134938032637125147941623081345458313591373015928545529303165472590497647391642256968598676114471632966888578218301781908767045971123945706443169802578782128569379366200354266130922284336833232622333778799599785974059423718961139431703016572425036066086784220226827209809989544932754032894738324922323115359788901881472546342440089210387420197726880462390561020043404009523720946463889249592433356659107697559586602302721927469448965359464109874851955604697162393779228415771939626244515066342631182071195995006238162103017620373504, 4129226906976569539823456768100697385239814647234434573487831719164795364223139599245897389965744271953948576561093574792397104000513423877401057783669178458599215377488209108895976217135195398839695182775044125184785378421937162032934748284110661187863672000961667765286219941344720432438155377667579062351515948216740050097220815796386956594545509482876732859007689032094813205893700234297510490912330365972888753334576820143617235777388933194260454120281424015193683510686417950579004930330944037408667332529929633191574182333430048919133145692850684989287106330196415963577953647944422874310078663142322229954367504063878131137612181888852403365151176140996739432233675188247790452601845335679064941071215879482817821889789214434714508257472814711449730788951615622848182603011124032926433177850545224063174207572331433979734150788230537090747421444933227901311415180281516648394190738202725543819178177309181171401126986433105124275888999452455147006071567812592743349707258460556903474342634407689148667138001323533779253840997317903868752889874908609561221876257683069503414448574079382764252195940015011694326403253842418370214067694873029946400798944586987911276771117694096846681443066547432255953655017835607112460271615, 7069368193846270636047960209846328421732238497223040863654614630670122757584847890727916046291981701924121675625850063109082163687937497801647609896682203274017579905517490258072474176273634151681361408530835016399891754031573240790369202113600902011271392005909772755830355244148483112672559284907018681660320137574210736467474622792768442504549286084911491051587549459152899075572308389245511476090987290600896071726095203385668197969046059144060673851254078181021913932292141099752051712441760960300524841805361143814892317800007721892796405054073117617121718619361852802487753802171641335383502496848252164374528, 8079131309124437496125812345841080493705264954476606680165957131140122992326166808007454015505026150025031290863689840348132181641718632236585004994223105953763012791301770111431845449707644121639524961740377540771729637418806814899627640967280172195741423136457818496783740828093410778375727890092330182747368115773379005369449518727434364550434673383041509308860603562159068562123147169375397536728569394461352503755608649017647693147292990281755197800421150910948600305532639602938379435865389584874175884744697305125590074963997832712641588743663195488596421060057225994623391479108408024249446422780616193867776, 6558008238577251908498846861034508863612602914905162430130902420644900308242598945664194911651421535818537608788881425147418846507993344805964355948965436661855488923685650575285169609810714443658808679871204140209870287650046092921052229864869923971708718624195367573215097735167840067747898397833141631468165598352361776529731491321405097271482024153871119564958636706159182527645779971664731440525246689176353060782119185305393015916416486608942791406570825856546196805195565405440479942825326025868757233569162326886657236216341489012805461982750980448922211336573165416936154143652822749625208400424892641574912, 469513918053854309237514786008389761016431454650506384791134085717367089211380280642036516071891375789849594844368439313656793996013312357003753095393702336411017469874369341881605739555205625530901273148953860095545274925259954545224817192869568906970876347764371999091241805429416330447900647046915373814799847294015023843350852188929842846126736438192274685115200152442850503527635129867721011725819634837127227265820515084305427403413353413253292601503630517035788248271676650851391811176674270885586572462039448275069151115764419891241785661686538270066646734667187305745477416823239385422556430489330869338111, 5553745741584959977922097291091221676112114140598783283966494234689244314939459164493221181056123180255743993006170770892239975919818975130901014611908717993336150673397594762785068000852348261682935719584728922854040324821454214476508757844336370370715884846502276497511757468860975041731976685257964316066009780965883711976604858089187025485029449344674256397972383989350908936187387677852332641120093830246191436533623890982036580986456790745779629050705840621796242519931557514105548914861847650892327354631772725858549194870392361342368188976677604020072228653636370238912674302170616681368087587396873145548800, 5049640068875557104010428121603244054883879984435054100924330178364634855242970464026887261811148270167769094995041846285697672001214540798333964414907136717764548295542834725396089284115714330816027073095341472095649034183595635902230092485396926186650322302152584568923793756100572498612725427475378892449293805472096485775505531550240685040006624338107325305294310353609566456948527143440281554851543839448542672335883434028605025034352934177882662021450698388492507775617354006342843836641642199226210936719456933482755362942830810513151491906144682293032988491522425413541450860823484998612029645134916281696256, 4514024669000246498976187852645358329030414555791706226812161541883009617797987578206462987255852030828427722465463249592152368201130853262461455507248528191306322631663888553895835266199047470884656448363388715710414516058960235779540628525753386012319942879613462538337584361722519835967826231863644776151243647031821896381659798487528344409533439549248618932021974064099912443187773982540789476022931875841984541844834870924904489106608628739916130456918495717739577057708786697306029873069254493932800803227764244483783742909247911748536776613370396302109653418885593346280206507683174487505239878256734760861696, 24477739902514848613009524106203935871829222866769351042009765402734710195297506147972391119851181037433756515499346800870964428512520258796744524646499925678798143916460793130755339829911331048481699829468341842518422540214465454823271223626859126885894925065738207938880735314028517533455899347189802793921473264257957047021399665599286412163455348591343577318820804189170522716125903080973793482785794493976236563218739988320182424346334584854801771645085352581435860575121437025278324988491907830523931539896004219000426992657553530188842442627812344132630358213096292996296809559937549893197806815782749024102157076944902539735885968718394816714900536913637770514581894842416874486440654397411408425832573314452643308351948222401716554279793476908921288761876981147782328602194446989616223879083243963871810865324214189207012194272810540809708829993656435818360329188129038983218449892925236729315770023245761193748163274663309542426016906390813678186852153460807389422607832441090579029478411285013241782555199542793063072097194320433921223570924512913488449615000714626986288299809111248626165954707397073058246657924115175000848787314242290028597250113630284072340925219114111000380049533156861559034051804628400632387076095, 8079143649122931193632006353691999976619687330042371528582790132788878187238553247002415355231091334815931510536260316132504069964535549668712305332258919473541260852385028800853824185779328521041596065481690522760374904377682677635844861463336616521446434026662208724727973689045229899706666116880496086546584194192959932960995122893059040233624368334103389598815332832285734444093837812049176222580797132281097511235034419257316763367915220410541695668533849606378266413314398494840598867558467663186677386414559729212624824022874954994215893367634085495352788796097868528098670669988342165952113497496333391495168, 7544244815654054154304242214406485992624593170342133975724309806987179229972742038979342169372443089744520119694527960375053799519733623934707558279475683521645235479427688202755149425756981518462503725533023472005421109217160447041695916339482914303032182409848447903104664252346515329835288069198036015101488418736063811165848626844280801432030849095302753601126917523151525016180304338796281034875001594040585959773456565291929865056282257127007796658621423919943854763210782374005781805887368218327353242695880078205958970265033601433578404568423098617245114649905364245729391127138225759776163429882197937487872, 7977915691918514983601567238527798436135834727962478611289849232046165518246218876160140188920442963087019240031106221254615267517761712688593302099779373501015663810838001053915047516252139076726958982401912264452305562275151787694401503998632272412219928345317387819311340129630835490580313855933050005547036392309345214380766422497670708060379635736416287518669755669898155232584038195671810539650521557141252350839627178658061624380230836446287181093657862739019271208015189380092883705301107471860779390077592523343183292729400866522465940310625458620798180717587536686177985750370627542205312102978494396366848, 6439165802590049594999611177650294975154599305121464153901622527090995209753001344699923161223185612179164789452898690732985654155487772222301378212461564658035899107161914641049941432110312870040682720995267050073907074150849294679546790479161133772005343247924110345288713030104781122435107497506936878239378936088595846101581818448700550540928470068857785568733304511261916189165314225004286360367187210560342695922798816470130395884782248517255118913305078829102984278872397556634633721578705850266744610484755106871685363433809863668409339238390073576213383562954671715825950963744523030574619739855199248842752, 7568161057027361196162552688867566947234265759538053264449936885378515820363380331496804653481763575803779039442434666913413279105270691219400006599891006302793009358021231674097664479967089300099939675135674690896290894411730083392604744286692709105516508306856693000563427425464362813921769833392043674975334999421612607517883174418286386990392216882121201223045921291765548906614648836378511441315523392277309919117903518771918291865352973851020422513189915520994185617676503957532195887753646467546646471251625435787790070767015633921075542441437285952758584948255048845073079446880104542270670001638469852463104, 846619502833560343958271625614751380244106832564443745977621474658059744567174397910807834448400596146588206449241500331529630964891606116756772245017728096223993300862262948495415279594953882639562919841147328074858684413277342688132407108765633475234950275163274727560247741081161064027174127355383776327703219592578955269721708826403837580501273994761019323833389281926612713187694129841872216872853126034787899658068410255582497593254173735611543425965146953221607289112645205223935553708145568993547115175388084786555762539126205634261995935970161838859817373683602318259678966497253444723138828064234598506624500832073180916824548164939291670298910156827678800281068980102961922306789211500243417947670071165920761166661232059666862282480919664190169532405227846330903844082906359630019034358618525507249394164274773344449637705636773226208565421521960608406623674934889377566408100493850651655221800762367944351882603158581879233507483034743265577238057981622394425138766449209355450521303866650884016692907843061723367779008158330882781814367904307817432046730570554849188980553224512980222773164529066833745340287394943348644719667844995467126761588860693808095795148680386302036490951207138888809306339763026307055615, 7574313708794620181210452781949079826482526233355312315534115462621232116879461453914740755088475920317656890084312051830534642630647454149044388465760224685911703982072861197000220335313393645756543417941191855965984335451071023733929137526098937572099451819194354734554596400810253367056445372682241616529049411165525288313667946008765881153780032833992343146452856376231982736214246484218075633024422061253341771464362901212674217686348123225014645931433687567297404111865191747873758589903801540560439231286714849830846080497054079218734331605462987064690777258836794062037091273557086925945114976825890117255168, 8079131850880468926748035497405267202711263985599006112535476628773482976493052066304793781639341206918290324898095373431348508446134984709214984033453946547314252950081035127065005491779083924540103693124142500956596990602367218629510348208570455117357740687735084409230073002476661373946354446390347222426358089947897192434444203788364228360916172185771055272809835578896336820356006758565953674156228173194902284571778560881828286474052015019116556243411464512211366134654765603070673382616030317012398385228906890416760453250539998923223871722602847250453964594273313068442794805296063480483790389925097567682560, 5547847532686032243755343552268690811719572231743727082182023325436706971081019337467885033011416184883868644433028182624736711511695977844829045188682524629388975483233895134285730099357301067904738029425738874054182972906873307868255995086345207274230027925889681135840827742131839032589175745060401229023478969110351367890459271903416450061776954759492613508124373487985573764057535212937056008013311091256770704114138812067187516665013673919677526585396504917810077956434248430202063589640974890950921555776063099648097596833058426610930100394917755075531222766724468365372861285669756945091690116890485613133824, 493183780823089624789229776889892942120100223404106041467505184848435324595200549713758690431042099170305592056514378118191205750869194033417956130050075183644794694742167370277003882831634154716254161223829297135073217862859316850586896406620697245501009202789352691790272784031187406692771863709395988565761506168126080526135849275609728406274277694079153622214817966607422764075815986582239554015452202204321790030483277490814132016591156064987764130913639988884170697515665688006041839490536559031922691591007566104817141292152652705758650337361069022199644998563145401412250134206890226450087442562495073484799, 16318389515096437254710585370722571000825553677610269128098722759093167060672647084563989238455872668690354713014139830689352349553812949002256609715601902435512689378976409308910857297426556336343145016184087213536734931169780388234815162456658049055806304691852120666029168145476727797987370147880661423363174382791851954239335941630525031382856295294050874729955524097054715493004657107857684063259368723991268497315543611060215565763858070647457604758801401267077112073293386837444279040090727662115751661891778599156913574982089931722286086176396154929979754499719529957888889546972111560930409702287085560110595060850085404665507156795486453673643672121208041905125662711298347760585746724854182868538745986177699019595821212783038634672861688466256106557184165898601644152396974400036399760318256826399339058533825526717008402460626225849154514839340983559668349650435781008700281077381545619015539273811121302598863392727109516947590582855861208623030076087989295509606970713473099804922730075486834945311006048548936020398609618367157276391745192871877285363127686521995320780172913665438798598289793305044732568444221968671132955641014244103257615132356258903583596629077079365467527915245405571257058963609799162641514495, 8079151354097600429148068953715988726927229106005385677838178543574442406500921365009025362474683255075615550136694564427136273405123673723894229445764207915158898666134575689858767006350916828960938022939681067611821705210541752905287808895020640295545172533716657257298031280273682814488910473118960650869997160230551926774252865981839325538250129084034709974982188181437994116738951969425974621551944207602694393953895387992329646237376905564125460191062754157670935983051301607833205557584602499320937343965665063120171471127492572000584131297226658721605821470545730519420296790769321542242557827427100220456960, 7472988666275835339778766877273627457843756981073485009271484310644692563036033103961345206978749766234605711420463623765569997466052896804668967893895561096118551958731921221439836265268566467060764302057617208417675530998762366768262157039752955033915428294200328942791956410514100319056457010703693331111614258167125317610381291864588656193171985279101780144835703935147577510035075455400552892357566425975128858192102757612413423443187293697016515041783088029173485177597859289530667438150426247284865363033053962035999217357620378530802663019937432349634952910793546734918605741731105488161069978488950101114880, 8049171297659605036148492260375761280282178833917330925121872176944065256626574201289487177658521524645017464847034450013232686076732975011027503796686881580930165366647630571626252162300810714801381553898471050632319664555879879502779352212484135277353641584857417027203943810363391396776120349253340868470146307960103999388374507537749205239415051101267126309748024629995607854599765616303404224818674131269223734865866040057202401161959972969690155106245501995189157027599312415824135052343034265367853712730877444305650203806870863251025458368407422788824494362897005128291859369047717471024308593802150873661440, 5429251657769342798126438233372825914731398504967878802376455630832083833376669864306443721899421414613042241734671968406184085948303487361962048733789656509394737512802532096179620652316028958132292829800581736387381508813276502984098077359112991328053008100191600790130057943095881869320602253241097315531681490793190760969420724586113392328704683166511831831041162346267764619378778906036714172027693323653715205649766134928520408619601509763802677508015036895509139347742052388621882638220699565745063999983008681303439320487175475350119879598008906498660859383156934642352760712239366648859665288580893572595712, 7568152808415563198667939773558682506292231900261242462573745923148364672544658603601544672582556893592178816383864310767914692169973102356613693797713103515563189579385547321488613144955757578853280865698836668637112617641201019658105885769130588927434728923694154715573265673136050794556500911979527289585157788465840905156766181389892453625943007680839746181666121314706794349840033216237578584995093723018227318843927603756529744164525461790848350386410314335101032281910800795795726177032496453876972956690978906672750581832454790740491081021141010626921704180004837785054541559369094823184128711138111664422912, 779976893444617184573693145934270919214058122615064664073142281630754277881472375079739783968542112592554309412451826254828394452437050673101571392434946235903524224106749264649681011582713429992663843368860772042649600533438883124392796737050711468127965328045955210441927861989118101971414771652667614673372421249235562328902779380041549018295820655078449610514307810262656141740411698539302325190779024131732691737975961816518308460093419571723009450165964283517412124046468920131858573051498941426395815227856018790081510819441845843699143643261003686021808137840497442298831394336704398184787620370214155801665727454036523958367102459783553294894379520351768857223312324883481709978149103271447939243930610910758362569663754301412769916406714797671317132147091390275210745904622017986730141143253030033099463082139047822091137503321192987733644728771332987074598175930697231782107754990199318311254959215685632752625964210247247616222036839457812192807239988307551821037403591731916819246215898901407268891206653796289740544692607736768146036396298130235454342373490154764257396089192523058703072029624217242583360283905116711318452723336016152462279337704530127628885868329783822271784706057529129087518909669292361383935, 8079251289274426065384968780101346722249119826174108747501695318817090041396568004955110139042814201295335835247209670604048001917009581574381265689436559904753289899840246594467310044848524359850332757293491049491207140036340393716915256467199704510088527496063979703908597586817332607145530021342756657765904687992542225437126610936561356078667161701430053310978369157771721501735127439347798777738750731903269587147793782771698399978348947915026601310171783257274052087016808146125478351506319875605991444722467789647393401454326651112262285602599090112088538792000226391311243876891301438862225743871788305088512, 7574321413769289416726515381973068576790068009318326464789503873406796336141829571921350762332067840577340929684746300125166846071235578204226312579265513127529341795822408086005163155884981953675885375399182400817431136283930099003372084957782961346198190326248803267124653992038706281838689728920706180852462377203117282126925689097546166458405793583923663522619711725384242408859360641594874031995569136574938654183223869947687100555809808378598410453962592118590073681602094860866365279929936376694699188837820183738392727601671696225102569535055560290943809933284656053358717394338066302235559306756656946216960, 8079247662518771210386197126574430142514515201160268103027967570771541258501586136909030037976982848204351746294661518574738703031888999743719461565696765931257487725790166906478655318759163457099236249974397843809178470113061024302978244101895310507045957222235616234476207197196127231242168908347698142137110694213128806474245524834225323347388239160935037274540454823502786773009595189488797968848035018714783554461767428347600539096434365645468618400153294982153869730949242423017630933167256684297073320451203345494984408208200214905034330962204488052888208023366139102227843882189504508910303036425677899300864, 502984358114570692714683909746864803033795073046326274218919399187966675169978526816871302575988264795832009910432227478349446955514005426872656553435072756404749295616014346888393860427672993980174400181200970346274056930836280768159721941673859309758524189581978923001769889294614288715752288953539296925112646492220492360819867909429895942885979717071577927282121145005418332507341297203951425635183814449211919555115494178254900007226130544175832252513502490497081411021426745110945478303590484046900098915721846239153519535989968131436215321848533085218931312142008353017661126139964193197241755214054246318080, 8079155159557501762997921160710258561368673689201962246183796403686550906395396634229575178063986588739028834343647319383200957868089927377124950266472508334444172420337537935087526607429120722252155986791613409465942036774231672160679186496167315123426458666473285524238760407972696546570082429337323398337346874657809886609267615559134861957014268243485652631472800576783458305645462208774915822996922365165094416839700011954959300056937693910243613420817630599874322345252901949040246702449708742068832261820794091763287186798310432492983153957508126807474735547727006928478217095938860291863481588580776832663552, 5453167899142649839984748707833906869341071094163798091102082709223420423767308156823906206008741900672301161482578674944543565533840554646654497054204979290542511391396075567522135706526136739769728779403232955278251294007846139335006905306322786130537333997199845887588821116213729353407084017435104975405528071478739557321455272160118977887066050953330279452960166114881788509813123403618944578468215121890439164994213088408508835428672226487815303362583528496559470202207773972148296720086977814964357228538754038885270420989157507837617017471023093834174329681506619241696449031981245431354171860337165487570944, 8079216767376201014068860177650115876144626009652322695955091775180206605873379601230181708150626964819329610943701534690207621657812010124015379134004662082349264226517081431620945141740665808352343596339134975488826356617241333818278300591646676115982070200784868505245097363617975211617271128352448629332488000316299971906631957331752812155207210216386207719324528980124683046563463617038471576098494109270958554028522176759746147434315538262055593859622355443474473975734668026584391307233245349204920170538730713245925952832110013576670703346753709402898016469166300457548774976379781558305649692984507575042047, 335322905409713795143122606497909868689196715364217516145946266125311116779985684544580868383992176530554673273621484985566297970342670284581771035623381837603166197077342897925595906951781995986782933454133980230849371287224187178773147961115906206505682793054652615334513259529742859143834859302359531283438392547050902887767898465244893931016252487686472532356009673551161648238634783609435549424438069585161335541174360976551205930994680151189343323723916123964871509330249522493140166078098835274988301114087452029852766730507072895161040547011292438169773432025600865139860695830225059428619934648228114333696, 335415515593531129842046904442493402659142202232164927313251500450237299085871227928717557011071624339335102377278445933157274480849145744717632353028743301890164450621701403660787543275130525157936070556621896277340801610299869225944824708349270085028410864173942204076963291599858557522607844246716814186335644491087011227266841052865911310349386983186364342832925526895147144445197468420773344044075345118932539360873475284943714555736264268334477757713589273976987926655453648468057378681323881716549772962398398951124684985836095986202662242806648579446833774706168326817196105589446345633237328390318163230719, 8077279045252976198744857147886722402194577546992947408778794722682337125745468689402793602281846631972393927231172228831510837342209528314686669863979116602072909924994681661657661607454958004560842360647978668710249102825786462430651582995802863189551715319485663842774036611759624522403531907172071520280646413095697430152621295408229996514190266850723858566436338337438893663976211726863963671563204904454651893270679985383642170406231578865995147573264986850181475103970104924729336423944046634516544322742761085808114538796151252305347294200092692370841884443486621986831421315792400409529950944748541753425920, 6532859009384939385725149683222911733689954848104462794912258127818140308147289909775490101394823892226803111750976365167601034018458970524774265224643040511669600622263615170115059082579509131399371236291648988355371848278846770471605020700259350112020452465731325587222377320403458299237722730129255978295268835798618778804272431916807869540120055709537266237905142447045653394477379884832579419732672898674092518071291712380356321737567542205560626015432770245797187264121219265589909253647036676869719154208892269727229656660136428145724223844186962235138625569239682077246172957812173319352803070135640973639680, 5451935276256526642196831766300933129955747741690078473357977934166024225619497622166844138993607524519312572396311826427196230546707040635192326642002013821327107353300838540058543872955939631934922680872337363550262454128475891860070069938957822652477718752923873953966629297589245817388603835875974571334686413880880523623756346794181480086403698637413179782524870478089090469085910592100406175874074069197044109959401257095837216186737403286772986540768069997697821808569658757594386790965095622150068029732035545431419368970375784061338778259766189479137294126029313109755653466200980682111464643034910212227072, 6563925478537880974627515962269806863469353844125895914146028738080434040352351821974900552685244609624793677244248937730545646611533835028138748774616679626350916497077906325870202461433388324746572430480020932726057542891295765276608288317770088172334452858252751949537217073825261755321355136874588018622993523831506962756679955151020923287239113833548653139787134406590291896101467380471870720700167846385645781108517452865780492344877149504089558343175309838224831346970721047035749825108198873632385895345896683097048899865483459289100482804152324331726591590382105672585327949087261478653320193563855205433344, 5553764230890629879261789501939802102570324129842061133827630145238880719023886955481250907910924201796865678853990162124647184810820115594373458975102927000333162897846885869237602908908535146091923048650790706385502874964562576493929346297955088553239444608669799599716614906406010124592005927803830576499316920414978367052413050672102412267052545636440601119003639171679414874280363032553639150760573469732513643624367167763394399766715312077462935079010675298225946669087278071665039525173207006576327717068587870567318882195658230676642838237379447196478059486317321547202631764916540217885457942884966803177472, 503044944497419017299973026341745093538020053567996127543516551185391571166646579736035148596888794025300649424784343951375327916076090282658645774084079135218440385763818595196791898750357618361562526598915684353939721292341431226709148425970499377183370340756216798249918057821472560030822168281778234358824758342504412462725480556752998748400262488992468228937901683456585211548805358046741360319846041780712970900109274225223422564158465636715429896561007197296147122719568007063387013449724733530053774091182695251552473057913485697899878335317838173007193894849084254593269626232401571825229551167747055943679, 4079644060896130821666687313233128167719754764526557763557737667173812289034549107395473587698473342842952796695720962024136456244919045283372503034674435605989165927601089591701863162103727589919392076480632792481714504566053400093676988260848210974854673092606858954776794558444122906501021447307898618219366340016882343668007723821350911794312645797420028826753033452160667089776409049909420112716812480980625217714304218670510958773074813164251707502083918316902746406384906902993632631876480875080140123467180255633117978701339601593672338486178941346607379037067954720452046446035612399322214293893540775615846342692424691470605239710555291677420687987784451128594028073300074585534236319552346863321908797821326342934149112656428971144639193943619971151808204904852328049858759942170186219733531913806718800602114595098372605829246639193155926168623599512103386270773176756368760148435461465809535654163753049487960886816876623644350964469856884932701508062850001615333923613458065649535978724830105946291008927765883072590809019499498434950644978942973619824543495266886474570292063233660333764421291540864978525045536716716271028320063060116782399936640044917734564376606398537835500752095943539093866169013354546642026495, 8049198035577072934982797386533226147682422682437419576859199049723852808529723720172776885412529228397739373753424197391138481903031704337286260962058993375156997369732606030687838405368329320457027692401370856422960491469517305254698799183664973637958980730187478414398963000236738499001418513211723514293630658364970356825299693149058525385887356594314926072159079789382868349467356591145643590779583440014628542230585231853948767643046006361545533261329937857512014512520736135120095373375543634721527589728339118129459380066697575765884569049405541291067205963828167496600354719304650726628220239790602719330304, 7977934181224184884941259449376378862594044717205756461150985142595801922330646667148169915775243984628140925878925612487022476408762853152065746462973582508012676035287292160367582424308325961135946311467974047983768112418260149711822092452250990594743488107484910921516197567175870573440343098478916265980343531758439869456574615080586094842402732028182632239701010852226661170677013550373117049291001196627574557930370455439419443160489357777970487121962697415448975357170909937652374315612466827544779752514407668051952980054666735856740589571327301797204011550268487994467943213116551078722682458466588053995520, 6534334752814556400661014544067507066031315625520516569483369681090737178742733511729013051269038869464411821471648483848875249248603105968837168089452817345247793136981517754843013685181532232575835525667400531934041920297386530672099545974990028594869462145003671091031220340378080633624462085927672063863958487186160343849794537889756889291722794344820472035613156039364388820786900839907497772675186168863695461318131630408849482381106761155169010439471338346237578116644207314073790320485791953877067620638896149269144089161284892273984726143041082159334016676467178219039552390080637912833998137828443412234240, 5453165002252759551240916577942075161461770719412078904126179839933926063986046706206186623207196110340291048937493532763456262482447558786063636913873401116692129986812505692261488259338576682593023062976156432067502252679085647168272984641090023285783413757731132327979961572636625474314150348341541638233151126239996473710025358987091233900463592077623679506842744914272784628984638100308331899167539707829096587018860087468098718334196885878313595021593657156473847365929739110329787890085858875848312687483864802738431135137180507227135748444877950913755178851359972703452488519898391602300047195730481258692608, 62564647776573182308538554280915763473156186537723111623818621052288028808772036385253755393047643454909275417859896952143305998509667927824799606492231363528683572604013863497212056918704971135618081127496393373960535542253648981659407651660910730456178795017780099126485741173410726590998005573071742577101995146398203608655750975649139529101218693985215214840301287003505163603895987313824421124253806712407915720955823535676189312888603418661931828182220411600150976244062636768509610627823573984871780284125011815018614646992330632794998164288365547284336170168847561312326412944593033841309617067776313268161730624014092942127296837691362565946574402151756626353900166755933746692871967964780075180605113255322596792414015638761459825775185497890141116917544072044116785267296834015083485731789833463332848747824364572862623823979016240760595298807837447877665761718037322608703441537296218770909833058182550485413935231075114787513034469154933156813120797786586681476774564318157470263826933438077277504702166197882306531316297543235774733633003873299532389158989985231947908763675534178573757427130938317441096333193110596616283496122173371381761532950514197389100114090701393061444246016177109960916296416829552889692160000, 21216788588011933722009679694586993905561399023348106634521392158681681359511155003734218785904862726976493636918222823774455890120087674291476771535689363166772194434560906334769153817783016545607965886756836757644637721853589123279007900351561479325383432987600628625975946384604865239275727887407316362377543755234516120047712603826920748504448514791012121429322877642108764597220567335622529180352124147783306763163614729913649761353403008223018351341369597190215491356370385197647340338459680773181467177252848072181436082513711614236544986346211968876587536933145815486501178797454760274208375732888190956625742546286026157584946919225872370532660184935755392366412098064681966179614706386977349480170987644459064248543840245780417703287474982221114497994236813338506132734333345673373406328925319286883158375203048296384256572798174935432721900304566422863892144548268783128828717958903041480599370124932539167551712371798657802946395502216021239153714437598595595315735492350851243655856096685723649010565441820379694980213885846909691348270518259790960704432207338330812253740602665150859804687994207145948570403919421072427595191436406989058095465114136539515864590099980494733606939648725311705470052812678129378148745215, 21216788588011933722009679694586993905561399023348106634521392158681681359511155003734218785904862726976493636918222823774455890120087674291476771535689363166772194434560906334769153817783016545607965886756836757644637721853589123279007900351561479325383432987600628625975946384604865239275727887407316362377543755234516120047712603826920748504448514791012121429322877642108764597220567335622529180352124147783306763163614729913649761353403008223018351341369597190215491356370385197647340338459680773181467177252848072181436082513711614236544986346211968876587536933145815486501178797454760274208375732888190956625736991923114408631605939819872009174000973081613183892274548803994923137086900720044094618222950638731455021544357934203834538764942790708062047889448633419962368947153113187598151487371551241907752084382542950553301066016162770662901355573984067157081989658014871783416368193588736479425469217104591760330091986594411505160642375246294187294504361986161258153784417423286224800775611215534516606251402017256796723966010086828715969092033132971264808750003597069808458567797107111640514805263695007455638826310641156058778535045241309741414956823780631744201006548066800327720994423651275117140179493153565907775127552, 21216788588011933722009679694586993905561399023348106634521392158681681359511155003734218785904862726976493636918222823774455890120087674291476771535689363166772194434560906334769153817783016545607965886756836757644637721853589123279007900351561479325383432987600628625975946384604865239275727887407316362377543755234516120047712603826920748504448514791012121429322877642108764597220567335622529180352124147783306763163614729913649761353403008223018351341369597190215491356370385197647340338459680773181467177252848072181436082513711614236544986346211968876587536933145815486501178797454760274208375732888190956625741512481651777469103479762383595780603953988068683623406589338808962118665507783009076087852086881326549929307720500238617526153055418236995602848918573551075047093706224957899468969000217220170547280951052008009444266891470130722650605526459449760812758022984674433333419572960177196485608804661888277359273443616028368129962510935188266434844217179677117665880421206609686500473319899847954050543091920803766516258707286245330423061740113267112626342107165156288612943853095409684468144887946784907236283529309588717139647269808444412567346439615694000267574361465336809896136951410071046548983732794983720954101759, 12481741847574986991994824627427378436969824464153142232055590891013671924616133765197636205358371712098608650615089873518994716723131728625258630185106396388987351136985461252057226106614623695820963236304820998834896470471522712880965950099771507087849595014092207558726404872373518073741181857385200905859443023977467577115743222648499210853077943492316980995579832875526953649992026292007632110609857980700136673915316825666396683023429967384964807146278029721073753919087630594703637886736153958674039392278353972542936982599580923033251896791051252448822223829978746328738965263124721178184022738377659788097280128694870874105638520815588042911681573566318182436270216414528048968451134400131454743607014041143207648565818597394869271208924957714403887189076026982723443481055967418164792267338367696580518394010382555525763638983880551745081973684633730755350754097730777685350626307786825524656049531575614633806365361300393606043940279464610802843372797403984190580694154979524115222992022648496091321424349794179700566803161883549697552096865743828128832161002425414511433552691835049303069959655028577664742493002929151935936841495025490587864634487864535019590115502567897472092389616053307795193301417647409411471179775, 12481741847574986991994824627427378436969824464153142232055590891013671924616133765197636205358371712098608650615089873518994716723131728625258630185106396388987351136985461252057226106614623695820963236304820998834896470471522712880965950099771507087849595014092207558726404872373518073741181857385200905859443023977467577115743222648499210853077943492316980995579832875526953649992026292007632110609857980700136673915316825666396683023429967384964807146278029721073753919087630594703637886736153958674039392278353972542936982599580923033251896791051252448822223829978746328738965263124721178184022738377659788097273594286692246865740663455951681370219758697979758523022275963906431297446078764780318745273092964866649394713159558717951908139120154281211430969501098414307423699246380202535932057465007186755860128236561718975162861541046689454026621870940323162794389735801811656643366243943709207486987390026983322442814405740495446898696491734617553457392083000207621037881415615410743332234665175521914472990971417248003484642232751034738379039415024594453543064505792944377382986621985862263694045937728164748672616967608218349127916553934436730446539122408121355320744118429048879359917526184602174041265500019593755226013696, 12481741847574986991994824627427378436969824464153142232055590891013671924616133765197636205358371712098608650615089873518994716723131728625258630185106396388987351136985461252057226106614623695820963236304820998834896470471522712880965950099771507087849595014092207558726404872373518073741181857385200905859443023977467577115743222648499210853077943492316980995579832875526953649992026292007632110609857980700136673915316825666396683023429967384964807146278029721073753919087630594703637886736153958674039392278353972542936982599580923033251896791051252448822223829978746328738965263124721178184022738377659788097273564426062916243498162849558712968402880545235097187583018177906977165694771123445701662200552477900243899241676629452104803705120879505353884067611353058818268352060011234197276156339816699414450372108119362403380784913301343247300479099448889026274728651712296368668108049137839936248399387424813903407427455861807674875416108394049557759314947213848788920046767709771160970898525258608132277778290926839154765665287066702195951478816263781739656109520173712759937688290912368077503795551879582900958908298208135670666978549847737726046421199288542356174816307242655540192989738615277060200799684962071993609355264, 12481741847574986991994824627427378436969824464153142232055590891013671924616133765197636205358371712098608650615089873518994716723131728625258630185106396388987351136985461252057226106614623695820963236304820998834896470471522712880965950099771507087849595014092207558726404872373518073741181857385200905859443023977467577115743222648499210853077943492316980995579832875526953649992026292007632110609857980700136673915316825666396683023429967384964807146278029721073753919087630594703637886736153958674039392278353972542936982599580923033251896791051252448822223829978746328738965263124721178184022738377659788097273083292954649607456955557241656221041551942175225674769291016827501289571603608686300155007642884635093631906462077570406231458274198838038741497826221020175595246568797151181306198976996055756495107320351788597828850212981447303882148974580884372355624110459374889074602676384222924502744291152988790308680602389529584787280832879941359126797799180678650794518148982692555388259582885622792262674085038424679271871866291218297181903117159495224348010882679537766020129654304229702830664417201074600246867996829748290441203025892039565582333041035483137531893882982809202078629436561900072869443390568628849270063104, 61209819120698757628690559211479133254110397023853924298720635225808483589046884051354795216602791484211097291963618464527847327821195841510223281992991880357214203389029857797681785686357965506101244503374091741366543349649294949186851018605597763887492945379613782937500985236987383351669884053870175459194388976944333355710796891039633512570641034580894352102307367686196639256281797454197701738467513562614823752390414457699369444292465831543650142474412426383808955412845190130557194114314652336706985185507526847646484769411803665793715690071060490996507373475302360208694284491972763256632910979197091946999882895242793583620649068920849879498556591761075736335389122496217955509224740144794523807360912576246462758644655677560355054655358961508246245535707899797539225128596670121151973416023626945190690343870291562401511096544108823476556065937531646994223643303925021054115470024530728457553621396082108962981648091764732082124370391060108029287725912346386840264167884270238782237325265580885908839307766337515188510820939831655009491489559743061665702840271466320653600676241403748882788162612194313079448424165763158203369526141314318900369925089439285194406105700778527528818243453475925341760522691631246380086853631, 4078679179257616517606708266820823870454104654492973686214077102748061418004003645588062219764866671143094528952261052599328791911121390821341310014895923484039787149780096649225238765933246148218674555712771326376954438359129070761685494444820973353785754447151309494912984320705515010588821663961295643607938710889123578484193194244910626965068107639693742170890045574287690744324175283205078594522260252797815373007250437743145096232667490482300292394887672362663794537308192302582287026974069626655776727797687598105788756050749116816687831294319437856587376422294504948170226976182578147998784698879914087562793415302536224279819330619836049928242449369869251692995417896735832620206670299753081229646524212511643197107829270265448186855207180162078088250841917557360338929766401396833605645946547425420052938175227359365333123570461832921525906497916916770114194595344722196735657127186645256655796766897250253164407114709181124429676452224266016831784225254465074271822089369931523449272676771460529405496044833650197527948937840723721362242708188725323529114028792762823727292167805093016895530949607222550799526306427286363952854684136496011253479606435826481239546497356327914488269754669996512999960757929462795375476735, 4078679179257616517606708266820823870454104654492973686214077102748061418004003645588062219764866671143094528952261052599328791911121390821341310014895923484039787149780096649225238765933246148218674555712771326376954438359129070761685494444820973353785754447151309494912984320705515010588821663961295643607938710889123578484193194244910626965068107639693742170890045574287690744324175283205078594522260252797815373007250437743145096232667490482300292394887672362663794537308192302582287026974069626655776727797687598105788756050749116816687831294319437856587376422294504948170226976182578147998784698879914087562791900465991379231183843142119741674028198506660854878639779394239979292128786459063520755520134729856462591464453884299283829418379050293035897915134683493124656557536735284016822407469428146937827392146996288846634845826203339572695226691679422663431710415904868450799484403716659945892645108633924584359800926888407180774137872254618024515836532997708627617547954501340892230238863906684133499043901345687791999675390106314073009323927335513509007969362018599174775713256849987915145186217749980239308740214335305068916348569490910040276438874210460140610056019669898087579017447691029433441770447473489087914049535, 4078679179257616517606708266820823870454104654492973686214077102748061418004003645588062219764866671143094528952261052599328791911121390821341310014895923484039787149780096649225238765933246148218674555712771326376954438359129070761685494444820973353785754447151309494912984320705515010588821663961295643607938710889123578484193194244910626965068107639693742170890045574287690744324175283205078594522260252797815373007250437743145096232667490482300292394887672362663794537308192302582287026974069626655776727797687598105788756050749116816687831294319437856587376422294504948170226976182578147998784698879914087562790890551846558524386969969175464204967775305860701293288254227343720380752410127583127276080810965658896468916735657576957027850171866008175558585656011584976015395942375901471952086689633863025919002255801603532948320260865766780999777978559374520987758080757135941244325748629651046639530603389658744797093229443111775689005711160755437357624309210806281663810262359175898078669077371365165926855561851800885372185117073632531399336662154774755555527956728557241181868325719642747132435134391973954787059603833558643348102526544275651958149414570078973532503495490100350505544257439524277060055493022214782237802495, 995999253730692000421446511995468016838029015025663129338881677227132819151841486258941897884325119488115954219961159738575572511280619903686525763840114163519293313503071157963995010562413725072030655906393521744318909146443185117322060550860495141792431471335711109260582083520315060388875086808518816897923839185902150073669087966265852239091331207016430432661952972915216850190051944499331616038897903139720542450905052378173584250001506159068875341160167811635868985602398802155888709944600802656513264066515348487901461111226593921405668041757064453307901371064458842637662849051309326554652057654197955000453066695144435000780553585264381758557729785263515593797912165440307268878435410904840432320836368982003210936439292208537379585395868507864805389219410405749871396070744125302621906337025297210718969371689617903456921569566062326268846509546475915998839962419360962561155286403296816908505608449754650138629344564771504849887163839419295118604097210821567691292946630658278285134796448733259813935121693386365189588484627181657862645038925186848679625387317317689109915437665394585763067022711200216714246289715395680682439792120844784928423214984050952809899646349901431310636526258834252663984136645424898375680, 995999253730692000421446511995468016838029015025663129338881677227132819151841486258941897884325119488115954219961159738575572511280619903686525763840114163519293313503071157963995010562413725072030655906393521744318909146443185117322060550860495141792431471335711109260582083520315060388875086808518816897923839185902150073669087966265852239091331207016430432661952972915216850190051944499331616038897903139720542450905052378173584250001506159068875341160167811635868985602398802155888709944600802656513264066515348487901461111226593921405668041757064453307901371064458842637662849051309326554652057654197955006987382184581769646973248047411562458005944444780798180017169292661520427270514451821673361720245585267876358695136867937007091887382108171259958370188119770923099095624958433647804303905434954774830541096572529097449778407750112457174421983032538334438094177371498802180345655351940909071157799343247912500168281285121103425105061567883579024091514856503444435857107991557404611360590958411972429221628266344100475739991318544877602100188072373444804177906202769026052845829781147438816985962647099400889196773405715959833293909078710368442149543155596937570479464874270307890571892824898429551379234346345259073535, 995999253730692000421446511995468016838029015025663129338881677227132819151841486258941897884325119488115954219961159738575572511280619903686525763840114163519293313503071157963995010562413725072030655906393521744318909146443185117322060550860495141792431471335711109260582083520315060388875086808518816897923839185902150073669087966265852239091331207016430432661952972915216850190051944499331616038897903139720542450905052378173584250001506159068875341160167811635868985602398802155888709944600802656513264066515348487901461111226593921405668041757064453307901371064458842637662849051309326554652057654197955000452974005954529749115888411050020996191076106356884932076718671043849422214879100685675027799169308709622506036098191019644022082578674978803738795259551354903317286037742804787594430544925130116564767275735978496672335573887821401822608289624945778073732248405470094920281812235623740009016250711936548949212721386961958181317331574634193043377111079933901623117743878185513854003117984235123995843251334647018314810858803585704544649468838698155707681273732634975486775980594108062903268662234183331013161452472129150908352818024852950346784086741932668199095326025677575418482024119277277515461606530689013907456, 995999253730692000421446511995468016838029015025663129338881677227132819151841486258941897884325119488115954219961159738575572511280619903686525763840114163519293313503071157963995010562413725072030655906393521744318909146443185117322060550860495141792431471335711109260582083520315060388875086808518816897923839185902150073669087966265852239091331207016430432661952972915216850190051944499331616038897903139720542450905052378173584250001506159068875341160167811635868985602398802155888709944600802656513264066515348487901461111226593921405668041757064453307901371064458842637662849051309326554652057654197955000452965757342731751621275495741136555249042247080074130200527708813698274396157372790415046899962626498022282977527834874145435147281086116017425993081648567673497507402058452178543095533593408869905957838897956237494058803358757667323749772062825599991952865242931809930120059907311720643747329299420163559035510431190255820200338546240259678927901878652446581737943901126759297228502364094191139522821665387935714536882888570315996948641326637983635554494131449082333440214890946326433557941084169661339646891825600035868863883464009769762322666445657342362214557775466515399944136608267558428920316030330825867264, 995999253730692000421446511995468016838029015025663129338881677227132819151841486258941897884325119488115954219961159738575572511280619903686525763840114163519293313503071157963995010562413725072030655906393521744318909146443185117322060550860495141792431471335711109260582083520315060388875086808518816897923839185902150073669087966265852239091331207016430432661952972915216850190051944499331616038897903139720542450905052378173584250001506159068875341160167811635868985602398802155888709944600802656513264066515348487901461111226593921405668041757064453307901371064458842637662849051309326554652057654197955008532102245128122471715769564694043472195679884473228162148731982261599170928696111674870368543076803006185937371490010562883685165937976537152195900507893945209302510923677827631532975181077035319476917841445411554153638285852348498781574889593514751322689260958781754508140318823947810151193655115503506848970983504737903515796968290132662667749957914174650469599366012166728952806727481530703420481754316284922060608171285372995542278460688801529874304749773138768311756364689622484855002994947492997953136380455248445994569362059756074620062291535629440498161696205381734529679756622877024889680481134313488777216, 4078679179257616517606708266820823870454104654492973686214077102748061418004003645588062219764866671143094528952261052599328791911121390821341310014895923484039787149780096649225238765933246148218674555712771326376954438359129070761685494444820973353785754447151309494912984320705515010588821663961295643607938710889123578484193194244910626965068107639693742170890045574287690744324175283205078594522260252797815373007250437743145096232667490482300292394887672362663794537308192302582287026974069626655776727797687598105788756050749116816687831294319437856587376422294504948170226976182578147998784698879914087562793415325651148287525878807636121894493371995197140735443184061968189312864457404107101059668254988272422249226630573010332083465528944534243634023182433422685191843207650037500620474408262190343810964047601330999887463972960410147334235340211968841436490810865885542333367299960330615400143499965965646857377353607293900411116225453532357687698102536714868232950589935978980228290612113932659800692958274876162318597094423629926400891316573780784280407596379476477605403170472299110306784772859111740453523675464968307777939938719953680129790459528259443188853252456693940848578853728262234794829096882286271121063935, 61209819120698757628690559211479133254110397023853924298720635225808483589046884051354795216602791484211097291963618464527847327821195841510223281992991880357214203389029857797681785686357965506101244503374091741366543349649294949186851018605597763887492945379613782937500985236987383351669884053870175459194388976944333355710796891039633512570641034580894352102307367686196639256281797454197701738467513562614823752390414457699369444292465831543650142474412426383808955412845190130557194114314652336706985185507526847646484769411803665793715690071060490996507373475302360208694284491972763256632910979197091946999890471413412560110577788423219934121096962813629326440996712917002765079850187132797579421106834503179716211974987026899797850667313105533703980093425085179167353196529025017286990546950902942707568727759178970670012944616803589148636784629161122542247739075893322448239251132337895514437273119361517373288446221730762503934780976014525407181553871518997057234849494826387145294586429440057810444773705743852159756891143422531179168451481546745985795541027882527563639523474147445882378414854387622119061517333032952722362192508893190470952141235790811742694320724544129896510557629435608369876029128507469347260727296, 12481741847574986991994824627427378436969824464153142232055590891013671924616133765197636205358371712098608650615089873518994716723131728625258630185106396388987351136985461252057226106614623695820963236304820998834896470471522712880965950099771507087849595014092207558726404872373518073741181857385200905859443023977467577115743222648499210853077943492316980995579832875526953649992026292007632110609857980700136673915316825666396683023429967384964807146278029721073753919087630594703637886736153958674039392278353972542936982599580923033251896791051252448822223829978746328738965263124721178184022738377659788097280128625068054882333610587821834375902267632125910085795730495227945129518937543456911218010385235679087476324736294204294792573873291744340981122415407478122045410945198055082821828931541472670333584028358047678333203885759136184642312021591441958427568321570982043523882310700275276478490417208153983459531609679973697618543438228852278810916400817795695348550939260562038202532384324864533814932694071499647794262759018950738936239668832333539816159532762004932065311220884287203652542755994576882249361096206894228395784564772090666359072106139727594033014091606081193586956474866674023414835070850587174738329600, 21216788588011933722009679694586993905561399023348106634521392158681681359511155003734218785904862726976493636918222823774455890120087674291476771535689363166772194434560906334769153817783016545607965886756836757644637721853589123279007900351561479325383432987600628625975946384604865239275727887407316362377543755234516120047712603826920748504448514791012121429322877642108764597220567335622529180352124147783306763163614729913649761353403008223018351341369597190215491356370385197647340338459680773181467177252848072181436082513711614236544986346211968876587536933145815486501178797454760274208375732888190956625742546304332996813706695183202310341868679319682070113897584744372826802413012384663980419768276374089915626735586199419188054997407551465085452702604155493563218391365428337026676862013650023556173764834391353997170215441169414075427520120095023674285095945522360739453466933629075490308027547314109660017531574675971730017633447615371827468310291578971164556433943482750157179082215399341713220042684789944399516557298921848101784153351658501877373669593386011254924804871873488702041843957434019241206185871962538273659569329737806110575888998325525047508062973236559544514171082174879301717684831965628771294248959, 242809642089806822681253206116199288264222303966156529964219883399010532778575376066395773710596901406072876023743280448977339994793117591142679693899217535860722115709304191143078862355572734874490776452748229501535385892261983578797164197633816564110430773791033048790713174810860041110536424551805266919874794919705947476579934598723745813712770481287498965436118770399425954095603956632721414610291629008949553403034766000427715540954970027832829546232241102336343975451669406659465913153419069376998734933439191991544477425468209250294492132053135177995649444783571494405558830937049517209641520352740704453700050110130725472796210225136790718270766263750845585264304429031870643055049723154039575977382848238609636155522850559963612704026517108841179126127168487238311736830563913729089663815981145954566404275027242675492109191779607689407823949794529295576408480767176876340092206833822512068442404195340202915741778451108564813120129347202536105652070877113570015860026604860719655551709341985662098322533361098465192973650784213395317989704193996640792671082919295925685939909690981912558936330033912214294369429948089624840336294265955278228496703353959163603368731796558095891378122680473203099969675321927265719156735, 473397255384706311034299817630063622073375375071993133527421982621364707676405381434443487183014467609119944242918776090688235097117633528284060693127456944675544497355960567907962865528570583707057761497508740790558858751987246107241584275022566770602657100499613853980619572035421524897424333249612295019323062138964249451086406993134326179964699980801333446557580400328275375268976970298099376430414579517182279128995551728784681274355140782520065741520025526645933621313472853506579303758531693018909363448508737657106045078464249016344710747879704024677470746814479394559908009685843257775904661636680096153600, 8073114459416821118404842741903078320255921334198869229959282347804203004698792117047329499087921105146741787603196656391553460447000668114496445278326370106216126440692776955212355279303887313488061339727026245931650183812716660917408400055892676230015469135785635989313608884865611357290507138381104968781581501185686737015197033955391183130417840297330477716658206841411874951875962825364971029617615313033138365252700523704859130398976533500572227758155583692320985246933840433968844102326307946989039246967774436546348097424343702380117930219491593548295611259358825425176660472417884909740674708220383399510016, 8079154965804476633296223297477233453633889313488048560301641861130175634280156420324623803370116967697342443699398118315245118767899356874760756373969811872167166391329675794079833953493848848298129565498114135510937393100944444437839190503622526439653956208898430006940245776162020118293087515105740915396596988060673173874217433054705084274793454435565016401310401626353115838291349230696348871069669399159692932728361467086866935082437070479867849810998178166089374843865474942048489293689893644192889002990990650657840178094589437933093297740656098275934500848056146477545108528210294945677057502365281052262400, 8077305771883860109441199291719933379823863082364652739008423272594763011311808098738222064908056105373172939595178527603516293026749583631098969132700585883934091091438422432893557016312654947656059775580383371163705193214766379771531806899456820655956714515830782190126423881333320570554442017874245477777485139038594658692359091747436611164610874452048126121265117829810794403463951460264733117994371321976441080201728970683218107859676799242488830760787124512478024967451484352355873983301226969042493350805768617170868500346705787114167313735955093874477318921363064305265332111499095607832789572510198330818560, 8078785138306937316663181478650027328642842380411752717550696466290454776023296865555204700805503025584451439420937648778799693761428076235874856822366609186886202167992659809668269400267431730730144331085063085978675689648366339915616936850316266177114847819269843483420113317495931262819746468915650516199420242718226599735033154065354095148808636330585170552883620534060011306705720918051495639984352674946658182656705174303418986375916996123201299772323414821363162302228690026724461547920602425749518325195552226711506854524223294880976073623374370351608666529155696455058107835758771662049557333367976869494784, 7574321413769289416726515381973068576790068009318326464789503873406796336141829571921350762332067840577340929684746300125166846071235578204226312579265513127529341795822408086005163155884981953675885375399182400817431136283930099003372084957782961346198190326248803267124653992038706281838689728920706180852462377203117282126925689097546166458405793583923663522619711725384242408859360641594874031995569136574938654183223869947687100555809808378598410453962592118590073681602094860866365279929936376694699207626160845929058550462886973497988027760411113679725787353849488981532810814531094413968156135441465199296512, 8079155097481289828239124757926862167628402966885853977891455627916061741542941031716338329861096321803342903360538352050749087088417220322969431834893974516433092818810747152046227019275101578169798007153890341111425985888615375899963459624769470205324588947056098805104284846324615749160948136428175612540795940116979677674736974562569981728729929839006225489770284408198979651056280380846831265583336463435208504454513876220521940404913222325754291099224990499729630427332658344858421513235399050516345592681296306040232781368931027779076686325196029012735816098129179920178470184063377795430060680504979732037632, 8079247662518771210386197126574430142514515201160268103027967570771541258501586136909030037976982848204351746294661518574738703031888999743719461565696765931257487725790166906478655318759163457099236249974397843809178470113061024302978244101895310507045957222235616234476207197196127231242168908347698142137110694213128806474245524834225323347388239160935037274540454823502786773009595189488797968848035018714783554461767428347600539096434365645468618400153294982153869730949242423017630933167256684297073320451203345494984408208200214905034330965655361225881755406065537516870010460841551243596526415447618190573567, 502984358114570692714683909746864803033795073046326274218919399187966675169978526816871302575988264795832009910432227478349446955514005426872656553435072756404749295616014346888393860427672993980174400181200970346274056930836280768159721941673859309758524189581978923001769889294614288715752288953539296925112646492220492360819867909429895942885979717071577927282121145005418332507341300236213324660005953412062482958440797414360402188274199175136844022144269456076835232561822234127659813171913639407520684655650274126229025224990045056916242530814393813333206822809100420463350544425458152785470265347168855392256, 7909644319179003211869637988470978445479264724682543980935450139532107452921815256465931630716060017107895602958367785110733144041578248488808083614888894965132507992899750983930759062836763949662668308853316381048280507571154286182145232918898867552703873119303455882459167251568449140982524588223065712135810885093435533170547957530806462929209180829339971921716649128335277071929087854041446755994770593509273604862227270438598043977010303331800890968452908391219361011725597993326713506657063938971041528034973686893970286692649383525378497304483201931806156566697039833678071903915637634096154052174794826186752, 5520232662691033740577108110042260061042736499802171958705728182137496252901735398089912509251611726668155590239168724403712324086340985196088587257181709607974499823178171600289256707641943350360683063817063921942241075413920696082562307823563875161410633064400688888111606479630703299438457850270950676276302035191970791368043737243349392554297520782910861611231705623928411908026333215184062665091890028852810494566484499741060933159820295859574072839977453213321227458605472350797160638920255504410361580940210410807996093823378510766131714734303091687546441160691677031148492619212908765639992748570480006397952, 503046148399711085349357807595493335773573456062217088364670990370635980426391598174567962228700031565876280612352195247411609703667984666280821416819280454221196294162185296603814214464668291473959707451726706986978283922475661737559608962171128091886298232483474381463989556450918327965547848944038322534358034285878161496047002914374918327248037606169237037713972831761625785399604442104604211134265633336861920421605997353963683331463785311001881333575381567855872921450575537977424730171613154231206417529007766366184079564238366068974529779359554040581622427498043868504576441107166013838537548584545209548800, 5553764770765563978527685489783279829947830108773063345945866589061013758801303862187280466523939553631467563464665120440213454924943355732029028364891993841823461250519278436899814478611671338565763659439473149347506105394013395488638849694657557992489038835116241672189175094072652211150234475225812834790532623845835032634543170854348491828192094790549558381689158577247456506616580748170616968266608433262127487701592045211379921588867534645597344360740605866150994561302730023185763011644626232909929409397055098781646724697321700602885272688678939618505774939687012067299921252147908595700500433520192689012736, 7977941703732412978893587168491596394937760430603240246031917333692352535814584680797689793452764514198081471377494108319599180890919080714729934580626816999718958656670211596190523425154464057661690571202960422217395006102489505669464266958917106579270064105949446976630372446893298114019980593742007035689652235660864279431969564937039307960859376861916848593287742917963938131347865971112818415864638197167385576971563085803510390083091232516540183002234447732983005046960430335322646358554115600630821318958504365505773656026050813282143520654559116879306064068665042512905138740912231277860372549093462623911936, 778502701173071577627215583213858922698684183079126289855414919778154818299143276741173398359295528121689705532732647603644809517041818773891866835376672612083436310664266977914667049439683253503097318758185333973065956032562182878627063052659298142087058249398206067189823636613535851727535944399950746331189961171857156601363569310190433399017843694086611694392996315906577740958111494243669650277857430543455301733814281657204915906862725579956261948306780539170477818228585431043410451278246105922247728082334534770570319667760293862835649913478985865126570985671864102557876739014655278149297526776461998133653832486286435471971781233154898308682876263228664164694665195161500268095181987148055501572450316404034969390849432463333983192806112898322637931572323256867989062620229072277151885461061892618091351671040752749116146184800477672893803842429648107373084906435883018174190931188344988752251374669924516821858142212869877855343125552503849377624801187085876014803046051982370130628859850410277917024335610358740645312745437614109358206705471060620191355830934357416358621306024440137414538034492764107601857201233751567660064786160908289309243309977204218871766817048225012886657445045951914030906432352958405410815, 502984538699914502922091626934927039369128083420459418342092565065753336558940279582651224620759950426918354588567405172754889223652789584415982899845352954255162681875769352099447207784819594947033977309122623741229841325356415344787291022103953616963963373341067560483880614089031153905961141052878310151442637883726554715818096263073183879713145984648093248598531817251174418584961160267470138111070074027061846493838798132981764449479138789962951733510273690918003354062135411821709665108855041290497700655328787806702777745560088700947131865924685278322060807911752200354071300362004403663291346693499270463488, 61210567949581268918850011195709650160216639340852014562374819376047672048557611054791267824352675996685823485390025921955693900985492685491025968208820491264357124746464270037187018757932309659255821016782516485537311652039472235521999154998353781592654672942285245780658899457530740966453558255688689536894966442644669322793346498859857266888095307579059195790999421912484398998171957203332283317419157611679582551980982027852046655404659468186560773226078464543102379609920022659158905617984876189397221474113924851843802464000932137991787875913594694230151810072663579837482055580608658726578910604976027730626906108437575197807884488017283137586926179314141845010031638847775672169486975044445226361311172632543532916750921351357933132393694313692196198168409228858363005601347135498798635750053819485142603541250009606194713937395362326380463447222137751949902206209823184343699060234861646542422672470365547771525370533126528102560562137643376651485740740909244970705082532992430905308636531913930685006202794957887477836210732515044572609301531289822649316221805316687464990599301549887923625425686352048840265406674006006770502742032146235731131252891928191665585701407161945323083431182965204457626953173513220087345053695, 5553764953232005120091420370692051047911656171338593710320322808750027364579733966544370596090010944321211057566530872902268953883375252224546764360744047791734816442885905890081816298337121549959361357162477319965326012542643114800439622619675465782061201343706154149645057805583677585352841336201186629404636885981002616472405964086675564014361210706746662404269281860662439218590842484807714000664118508043913351379260383582301857535727345060611413002997760099909634441250112738508097658729112295958147819292404397426038518691770517456736037760395251151438732516303152468358445265326235884585851501508893201137664, 503046148399711085349357807595493335773573456062217088364670990370635980426391598174567962228700031565876280612352195247411609703667984666280821416819280454221196294162185296603814214464668291473959707451726706986978283922475661737559608962171128091886298232483474381463989556450918327965547848944038322534358034285878161496047002914374918327248037606169237037713972831761625785399604445136866110159087772299712483824931300590069185512511853941962893103206148533435626742990971026994139065039936309591827003268936194253259585253238442994454556991776287941689445320864534350592432438044706708112989437739600109895679, 4079457309611257085397013949411391852119951517423283426007351751478505668835088695432748806808097857997818938422793237619334972825474337968140659224394723582386060357700252247996710053167505375396672556332014444203373846590519658932646376554520358532067140451550946156093476447914069765356724715047265784423606153734090324600172653580749566343491122283021392699811809991927187797108234772482773367259802372300081376803261551394246598281383073290325627158755612648339702129657425649400107066507992772818711004546863818605521069807977217939328681517398037659153180114524355123555483114784439899956028484262166476467021516576983146581358959031779197021047973508938336528241467930250903479710617677034476883938653056381786366888195811687097954806890086594496689889984244355136907287867303772688525342019337043082204878451763642764116574186324091098344135808181720057166577280096020525183068023995235328317209875448059150079133529466897860079180454047076357918687195073213701455679954928801611847285268327344182824784951360410599551382260067755058853118356364746083663590080065028101932634504746599268950111462032542358507515122842120565480509274832536017019151220896291167806877119881841141125246875204385895281692880469321984556138495, 8077398457311570698393210138492876178933530656888488960227050659368766969196427705774767054387123755528239345648058479257109537148980552490211216427776897430658761589257678857466687547368147893896737736486171976124761533702225451225631637430202723829148375580183025377819753382067776629429135357859994016191353220729081162395199794254854144741153961285694614786912895359945105582802346177615712296242994050307916081501464725446781282846033281392727904382379943128516212233095207541655592861103260974318952819331527169546957515751044386380069255812367766652823748973618336880073482910928067113764962088343799909580800, 89884656743115795386465259539451236680898848947115328636715040578866337902750478534092339636381629047709493536610393442723892703359139680285411945688970096609130125172037253621436774932299891699105936947773412806677746790955877242371471120948999501685422324063600101111046408978934887600011489460512861716480, 7977941886198854120457322049400367612901586493168770610406373553381366141593014785154779923018835904887824965479359860781654679849350977207247670576478870949630313849036839049372525244879914269055288268925964592835214913251119224981265039883935014368842226614539359454086255158404323488222587454717380830303756497796031863269832358169366380147028492778113952615867866201378920843322127707749915448262148271949171440649231424174432326029951042931554251644491601966741644926907813050644981005638601663679039728853853664150165450020499630135994285726275428412239021645281182913963662754090558566745723617082163136036864, 5453167899142649839984748707833906869341071094163798091102082709223420423767308156823906206008741900672301161482578674944543565533840554646654497054204979290542511391396075567522135706526136739769728779403232955278251294007846139335006905306322786130537333997199845887588821116213729353407084017435104975405528071478739557321455272160118977887066050953330279452960166114881788509813123403618944578468215121890439164994213088408508835428672226487815303362583528496559470202207773972148296720086977814964357247327094701075936243850372785110502475696378647222956307102071452169870542452174273543086768689021973740650496, 779976893444617184573693145934270919214058122615064664073142281630754277881472375079739783968542112592554309412451826254828394452437050673101571392434946235903524224106749264649681011582713429992663843368860772042649600533438883124392796737050711468127965328045955210441927861989118101971414771652667614673372421249235562328902779380041549018295820655078449610514307810262656141740411698539302325190779024131732691737975961816518308460093419571723009450165964283517412124046468920131858573051498941426395815227856018790081510819441845843699143643261003686021808137840497442298831394336704398184787620370214155801665727225483198198573352067717412027032473679097006596692421286819407966657744384927257725406016446283914707586398920031930882045793566098280544724971580514870781303919619589516490748394364363184417810779613205244100222879006647664189377611351994879517714208985600674968811368922265473304896880777459694138052068855372387448177404079378025897760357680906024617496321334670881772804228259711641398413913106518073426762870926169066958226669834569161131249236951604231528061928295616752892148104211261981155169361208731874950354860574417605170683648706260905831524126471702812421698963297592530901355690138315767414784, 779976893444617184573693145934270919214058122615064664073142281630754277881472375079739783968542112592554309412451826254828394452437050673101571392434946235903524224106749264649681011582713429992663843368860772042649600533438883124392796737050711468127965328045955210441927861989118101971414771652667614673372421249235562328902779380041549018295820655078449610514307810262656141740411698539302325190779024131732691737975961816518308460093419571723009450165964283517412124046468920131858573051498941426395815227856018790081510819441845843699143643261003686021808137840497442298831394336704398184787620370214155802168711812151094651081786369530418097928174593398095131442231724071448385148127630088319241819918875706590372480095981779762216871920720224543973685582164146679960041520636364875124001570926024013273863263340018168365194434157473755893366670445192296833122365512676154783877644284813607027007248169224929677738610702467739977041904748887708135693219705379129748319524736737335151753557196105358694526390468245501660099808101915023046043622428674411286594886992645261338807110619268169648550333214701289483459199626962950471972259325984283898494659553063212847817180471792175289445832197493322284760664883346607702015, 779976893444617184573693145934270919214058122615064664073142281630754277881472375079739783968542112592554309412451826254828394452437050673101571392434946235903524224106749264649681011582713429992663843368860772042649600533438883124392796737050711468127965328045955210441927861989118101971414771652667614673372421249235562328902779380041549018295820655078449610514307810262656141740411698539302325190779024131732691737975961816518308460093419571723009450165964283517412124046468920131858573051498941426395815227856018790081510819441845843699143643261003686021808137840497442298831394336704398184787620370214155801665631095766273896186304448326323866152027542124860095374522371688868831656573014201722764427188833727607706682836568811083837996873911901024229302007528944561663824416910930136707310974960725586241040277735565218835119616897926107953307640319605492855645379394906495298974190077629412729449288772026434709494255520640048620318408701951531776107464222961623937990752753682618576714563029138758443672084739779898256454777155352327858305258580564378143359882798946831798320164389419667660499047600128443995986459535033990844140204558198985891552003615297601217720882198483349588672182345151383902611534847304294989824, 809247968856955730748082690259152417034781911751325578952965981920512619691429523534161007508840274354257681292236754937092153066573304671842715484128090560413723412665727452810886074340199202352510507288045243403660933612702024086710354223008052354259790415422912425942471553467173916092142826175685021137737556393883082238598847364920401417567816808380303491438492739435924182015774517852586159028789222595879631408237776113813092558261632232988532012854499248591592258121145208630323341456498541227394343750078320890992567748842939577748699260853376999108978827464861946074331597878809960368842426279898806175626955105146331706579742527321365270182775301034723705739821794756370082696242776242510948926241037042540610071490159641012115211436025244687300797290618035107457408435911864158741366243796921443098737452191297461716617686392712781613357861215126125055856876374942123167173648433081527467650066437070132779091342232973175844573330163940531631933013125176773874775833343195992557798635104711748347402315968161674454029490849901484936038852169789070852842591339292124649944536145535392627529469745828706809022477595359725255414100727387207519560748793726799855961164215721738906241669452338499412431505308815506538495, 502980746407694488566529565985620076327134865563663391755456081632233447390743471501272861680554552174105116347728673590240601592738322276006129625229468799396481570420914242667326913284740974642982857622767902447158369040433589235608340333071973165649740514400206173359555393406276984911575246966759032398512818662099245260855300836564137206342654365541271500953907700090296610954944035933577176117458622892213380780649415083717611162165965628433442632578078482078642550207253410895661742198299339174948439890396258701484812568893102198927048878419093530890251934631592394892849388698990789762742080275873414512640, 8079154433453931859455635964516591652770355543322635229188537632552950372060612919983835074842300436097369156783645459070279075414948566077002825581947840038920635263084773018301416273263927097531241437089761761440390653687931964383822502485271310929871255281775283294362773535361812067784451003187897782656478367604462594223545572387194141711021703875938413943679732665461980709541699009373684333250129696445822835606916727303661699278712056588641237174309779731515198699276719184974049034670207501485200313704244260102068373835133666737801623620443666563739907297873350386896874736223530771914630388707293214539776, 8079154250987490717891901083607820434806529480757104864814081412863936766282182815626744945276229045407625662681779706608223576456516669584485089586095786089009280070718145565119414453538476886137643739366757590822570746539302245072021729560253403140299092773185370816906890823850786693581844142212523988042374105469295010385682779154867069524852587959741309921099609382046997997567437272736587300852619621664036971929248388932739763331852246173627168532052625497756558819329336469651714387585721438436981903808894961457676579840684849883950858548727355030806949721257209985838350723045203483029279320718592702414848, 8073114276950379976841107860994307102292095271633338865584826128115189398920362012690239369521849714456998293501330903929497961488568771621978709282474316156304771248326149502030353459578437102094463642004022075313830276664086941605607627130874768440443306627195723511857726173354585983087900277405731174167477239050519153177334240723064110944248724381133373694078083557996892239901701088727873997220105238251352501575032185333937194452116723085558159115898429458562345366986457718646509455241821883940820837072425137901956303429894885526267165147775282015362653682742685024118136459239557620855323640231682887385088, 8079154977091060621434186279801487343404847626636431881809340183997537300616966529872485048497915198049285340241781566921145458909658030884607214270620454384532817227970910481905524787703670510858558289068609238848122129625601952848878413571149407333854296157883373046782877696461671172367475568361949603723242612522642302771404822326807789770845152327288548608892677293368475593671200472137818790599412290383308553162031673584037364110077883495229544778560476366115682465305519233717912055365222679020613870713785455309561215665076892912017847111147368663323755391675699455593786502953561114710727349276884573618176, 8079147268354196723205469352336080629840319746290623292051385665589519192575661708683254626211723867672287001793886169091213142088483682159476470858231618438793295802007618696958685022395474982085740090420453659550947083284523708109089058450289756595022111001167276834265276131800001239560435194371415476624281104997727265992417949480659935967535492280116050830198396721877762669232802567613863751785017584653839796965280636016634338231402594003191881933510805748147577021755268023502165831115491891684542029693265492218183746370964242384790361916795032370732612656230345987498444682480891661706631720726944018333696, 7574078477573334072498629507290927183426349699132919892588236368691836213862094960573290216560358335241121452575937357190945521476949965599117725771952529465138850317673242429893750678946909782154563002872413136807433934047499890324788371820022967613347681724673166014367657488916201366685435424532829075356492916292263856099829866601545500942976472829375250119190829664442414361147956108249169433966330809064452566383025090287032632736066644991954308930791170703093742102492368265838229956841783872553872734767966733565730992625727724766881479806914782028666094697833732948058663426536583481764831386256877440466944, 8079155157676404431641593996989549579740180637010565025932513349875323962005928282638264970542686883680371684919916744615550901177796815042150540617030734582383230614230665487116578135060817111825417866196530892243077914020122087425505982651579501641059735341642461684264988421256088037557684420461288616949572603914148365126403050680451077707672318594865063930209087965614231679748820335201337503075298549961158480100754977538764228552330891741016664259557247566536604408346227900428676242170487236264211453665051734686444651013431736208643305429867967467644907466880610374756103256982573213444180112071521344684032, 8079153761902184565246838516223485211398335910993827599480487421944931225020411401886090989738305730156766812511830267019208836980307462491138580731234610553164410482931309092672811637779538175185732384645303112877898830470810213926988729967421897724951028317171172423726174277532574350358361834443480827221063712117299424840895910697083164695945679318388247592534330478048075264440550143606224121230427668640693419803539440722021172134083682174620386604353036829949895223594083830643394714988129929235571783315882121478617275772223815955590242259512951757824941055552674491508949133600705493280897817461834228170752, 8068922770730315856103053447944426934989369147753641670653530660768254120192105817094395429007845093188880750865099831649579289808629285603011991535597403916309800568572641883341459068634397593972438784857165676126770623588749995028644224294765835330729558789575721793746396545076200341546970483681008182230823714600474518765122000426588905227834876418495089059308773619167630320959599475749544956916096263302648302514665193486928913464959999535990258860175232249450493854698185179538068753335056513790100389243033593067603974553967304445163243553960928557771189525601762762619720129986816179478251442396567760273408, 779976893444617184573693145934270919214058122615064664073142281630754277881472375079739783968542112592554309412451826254828394452437050673101571392434946235903524224106749264649681011582713429992663843368860772042649600533438883124392796737050711468127965328045955210441927861989118101971414771652667614673372421249235562328902779380041549018295820655078449610514307810262656141740411698539302325190779024131732691737975961816518308460093419571723009450165964283517412124046468920131858573051498941426395815227856018790081510819441845843699143643261003686021808137840497442298831394336704398184787620370214155801665727225483198198573352067717412027032473679097006596692421286819407966657744384927257725406016446283914707586398920031930882045793566098280544724971580514870781303919619589516490748394364363184417810779613205244100222879006647664189377611351994879517714208985600674968811368922265473304896880777459694138141953512115503243563869338917477134441256529853139946133036375249748110706978738245733738050294735565782920299481319611790850930028974249446543194925921700840658187100332870374328923036511153680261106308982144681628101651530294847542154769655260407516946450535302913532745372276527418501367179598828629131264, 14971341987983045853028741101501194982582975815721450713394272039870009659631693735868277473541945903284560733957774772958960760058079024411685726676274067977952712748235149405896356126488486846162683965109546421397268777457561514976477388581458826009591537051997589139208638644040047372360157442564430700787645372733188447145380550154841922994312921409639875262694919468538456266395988667097089790535605120009377781903632967168781630102945660605775529513178814473621113233266448909352849395008280840190529376190273390505338311142010416734264563086269867667172336565386966560514095888765986525638744410444780852334998226029124408842948197706005902488028638568003241445927055849534408913682111622121793829796560969210845518320014136484196641094017878957714875442938517687616274581490807280566988203828411299674767143854584991653967566460878833385173668592199764191733591044707623953193095374151030502224760911075155395146125577319464540466781134061101020304187577465292505311806342728566105325828420704569155873038038110005404165359369183257582259041229820219801119415476876878465256581280727874130180213864079797017931708154053979209874716762305092640898125398787896869026546296713110487554008776621730170776844529005150020304895, 5049547609179526277817676921315379051193378672878884309859669248937864224094553047947567174888045227051560619789830866750111230714157052136150875052843675418352894530548272057336775437256654635783923583599454933878287424189286732668914723305188640897465460217499202178083102661359137521225793152613804120568338213020992560016412614484877261384497495338931480791292046163782450385207157254918700767197778935589380079709551809208450430600812712334877487751103843772980472938774516650431580192346188890504248465671121892518436464585151042640916830954351029702218796427255776885546270382334565870688837966717486987476992, 503046208594825688751827046658180747885351126186928136405728712329898200889378849096494602910290593442905062171730587812213423793047579385461930198956040520171334089582103631674165330250383825129579566494367258118630212053982373263102131988981159527621444627069837260624693131382390616362284132977151326943134698083046848947713079032256014306190426362028075478152776389176877814092144399491372347651049858825662459471172401908311473659929523357225266263538405600242600724004540582564393793975024495339692864252691622899471454897739151424021176099899099569592084072268595167423087714104165961581825185417991873888255, 4079457309611257085397013949411391852119951517423283426007351751478505668835088695432748806808097857997818938422793237619334972825474337968140659224394723582386060357700252247996710053167505375396672556332014444203373846590519658932646376554520358532067140451550946156093476447914069765356724715047265784423606153734090324600172653580749566343491122283021392699811809991927187797108234772482773367259802372300081376803261551394246598281383073290325627158755612648339702129657425649400107066507992772818710852751134006136716402008581586182826635680415351415066121562500376294656344145321464109163448819138321973050964851206587942252912470545008208010829065249738979264004208973750674069057959322441134915405577852277850492608242526844377895586029470230751633966321072716804069916347350458082804133837041197348895011379065095432906847355059673710861075797023847508768476174999000434075491746634472031814092333703417697604759641246791281511419743047554599030150720053219579280534188516730490274594425406508155400970727986373941612713729720920297654680999695117467138346135570477508077560596056981097653690709882474913202000610614902140090313190927485947821424274881081509697734918675931833916608728872168579479320083831653825475772415, 8077398457311570698393210138492876178933530656888488960227050659368766969196427705774767054387123755528239345648058479257109537148980552490211216427776897430658761589257678857466687547368147893896737736486171976124761533702225451225631637430202723829148375580183025377819753382067776629429135357859994016191353220729081162395199794254854144741153961285694614786912895359945105582802346177615712296242994050307916081501464725446781282846033281392727904382379943128516212233095207541655592861103260974318952819331527169546957515751044386380069255815818639826219030867288946758817406743771103685203234309296072180105216, 89884656743115795386465259539451236680898848947115328636715040578866337902750478534092339636381629047709493536610393442723892703359139680285411945688970096609130125172037253621436774932299891699105955736114074997343569652171154515256929342853679717072117850957823150541215996328926427894336097193048844271616, 5553764953232005120091420370692051047911656171338593710320322808750027364579733966544370596090010944321211057566530872902268953883375252224546764360744047791734816442885905890081816298337121549959361357162477319965326012542643114800439622619675465782061201343706154149645057805583677585352841336201186629404636885981002616472405964086675564014361210706746662404269281860662439218590842484807714001017120252841345726771836386565066979416336465803546046502012228296528039934338336282510162621718605728864467872730862585432398397605353242298911105172515652987071878498293084892826102916493835341799261503499141010948096, 5049547609179526277817676921315379051193378672878884309859669248937864224094553047947567174888045227051560619789830866750111230714157052136150875052843675418352894530548272057336775437256654635783923583599454933878287424189286732668914723305188640897465460217499202178083102661359137521225793152613804120568338213020992560016412614484877261384497495338931480791292046163782450385207157254918700767550780680386812455102127812191215552481356996897055903659990319985332792723453126330967846415060298433245992908503280993513980821890885628354160082369088229464286636440544797149138279837238697997353791510304085277409280, 335384695694854187777796504346538401428975098380108330291697857307980422036398755902277528036703943300598943975541452754628460718496649523989935899007589535419613195623513847641016260988777293480568240724659716871553598278863568148173034981613174988633456835956148073796732926686046898393630419292858556892683780340719035974235868697744770091846343983461082838165504130286108453864740838913579748159487043832545008485429600344892183077889523653999419667597971068806309647707841196497636163916172778809228949279620051963018385533276173362124441925542097715842103086617285484152135946093139969658840102251175065157631, 779976893444617184573693145934270919214058122615064664073142281630754277881472375079739783968542112592554309412451826254828394452437050673101571392434946235903524224106749264649681011582713429992663843368860772042649600533438883124392796737050711468127965328045955210441927861989118101971414771652667614673372421249235562328902779380041549018295820655078449610514307810262656141740411698539302325190779024131732691737975961816518308460093419571723009450165964283517412124046468920131858573051498941426395815227856018790081510819441845843699143643261003686021808137840497442298831394336704398184787620370214155802168615453880844588900988358073188669185822615171186369593441770876835506826551541018594067003177098523439716593268796289433284952387917327896885855442601700966413120032925277025101171402633719566415440458936535565109176547734206876113029581993464802614169568976885418300744079372243701445201577725565731634606902012860540981138276611381427718993443940033201865272873898688036909221904326342709869307268554229110176009892649530582758312484711108553975612396301437328879731185816164778605977351190612490896085375256880229997659740548167117327767325463830686436652194340491702606333308485115577099853290061358541307904, 779976893444617184573693145934270919214058122615064664073142281630754277881472375079739783968542112592554309412451826254828394452437050673101571392434946235903524224106749264649681011582713429992663843368860772042649600533438883124392796737050711468127965328045955210441927861989118101971414771652667614673372421249235562328902779380041549018295820655078449610514307810262656141740411698539302325190779024131732691737975961816518308460093419571723009450165964283517412124046468920131858573051498941426395815227856018790081510819441845843699143643261003686021808137840497442298831394336704398184787620370214155801665630913299832754622569567417552648188201479559329731000066151999855225878142909844632634861117443037864212580970816349028339038442015408506493306155474994650308632050283476954705491249510514192643342554731394601015212468268206796152534715301697703283482870804994017843091478566604038526842427796652640095479878042215580577842080729163910826619247155711635244047344510846502202643051771035753750910956294045821886313719210424129815061757909829649486663314614809682288565389043957966762626895413957094883532300299810343795915862280536647297716278203538958752163050210775977815287998338787094349868785003924897660928]
def dec (l : List (List ℕ)) : List (List ℕ) := l.map (fun s => s.map (fun i => ELEM.getD i 0))
def F8 : List (List ℕ) := dec [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 6], [0, 1, 2, 3, 4, 5, 7], [0, 1, 2, 3, 5, 7], [0, 3, 1, 2, 4, 5, 8], [0, 1, 2, 4, 5, 8], [0, 1, 3, 2, 4, 5, 9], [0, 1, 3, 4, 5, 9], [0, 1, 2, 3, 4, 5, 10], [0, 2, 3, 4, 5, 10], [0, 1, 2, 3, 4, 5, 11], [1, 2, 3, 4, 5, 11], [0, 1, 2, 3, 4, 5, 12], [0, 1, 2, 3, 13, 4, 5], [0, 1, 2, 3, 13, 4], [0, 3, 1, 2, 4, 5, 14], [0, 15, 3, 1, 2, 4, 5], [0, 3, 1, 2, 4, 16, 5], [17, 0, 3, 1, 2, 4, 5], [0, 1, 3, 2, 4, 5, 18], [0, 1, 3, 4, 5, 18], [0, 1, 3, 2, 4, 18], [0, 1, 3, 4, 18], [0, 1, 3, 19, 2, 4, 5], [0, 1, 3, 2, 4, 20, 5], [0, 1, 3, 21, 2, 4, 5], [0, 1, 3, 21, 4, 5], [0, 3, 1, 2, 22, 4, 5], [0, 23, 3, 1, 2, 4, 5], [0, 1, 2, 3, 4, 5, 24], [0, 2, 3, 4, 5, 24], [0, 25, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 26, 5], [0, 27, 1, 2, 3, 4, 5], [0, 27, 2, 3, 4, 5], [0, 3, 1, 28, 2, 4, 5], [0, 29, 3, 1, 2, 4, 5], [0, 3, 1, 2, 30, 4, 5], [0, 3, 2, 30, 4, 5], [0, 3, 31, 1, 2, 4, 5], [0, 1, 2, 3, 4, 5, 32], [33, 0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 34, 5], [35, 0, 1, 2, 3, 4, 5], [0, 3, 36, 1, 2, 4, 5], [3, 36, 1, 2, 4, 5], [37, 0, 3, 1, 2, 4, 5], [0, 1, 3, 2, 38, 4, 5], [39, 0, 1, 3, 2, 4, 5], [0, 1, 40, 2, 3, 4, 5], [41, 0, 1, 2, 3, 4, 5]]
def F7 : List (List ℕ) := dec [[41, 0, 1, 3, 4, 18], [0, 1, 2, 3, 4, 42], [0, 1, 3, 43, 4, 5], [0, 1, 40, 3, 4, 18], [0, 1, 3, 2, 4, 44], [0, 3, 45, 2, 4, 5], [3, 1, 2, 4, 5, 46], [0, 1, 2, 3, 4, 47], [0, 48, 1, 2, 4, 5], [0, 1, 3, 49, 4, 5], [0, 50, 2, 3, 4, 5], [0, 1, 3, 51, 4, 5], [0, 52, 2, 3, 4, 5], [0, 3, 1, 2, 4, 53], [0, 3, 2, 4, 5, 54], [0, 3, 2, 55, 4, 5], [0, 3, 38, 30, 4, 5], [3, 36, 2, 30, 4, 5], [0, 3, 1, 2, 4, 56], [0, 3, 1, 57, 4, 5], [58, 3, 1, 2, 4, 5], [0, 3, 1, 59, 2, 4], [0, 3, 60, 1, 2, 5], [0, 3, 61, 1, 4, 5], [0, 27, 3, 4, 5, 9], [0, 2, 3, 4, 5, 62], [0, 27, 3, 4, 5, 18], [0, 27, 3, 2, 4, 18], [0, 27, 3, 4, 18], [0, 27, 3, 21, 4, 5], [0, 2, 3, 4, 5, 63], [0, 3, 2, 64, 4, 5], [3, 36, 27, 2, 4, 5], [0, 27, 1, 3, 4, 18], [0, 1, 2, 3, 4, 65], [0, 1, 3, 4, 26, 18], [0, 1, 3, 66, 4, 5], [0, 25, 1, 3, 4, 18], [0, 1, 3, 67, 4, 5], [0, 2, 3, 4, 5, 68], [0, 2, 3, 69, 4, 5], [0, 2, 3, 4, 24, 32], [3, 36, 2, 4, 5, 24], [0, 1, 3, 4, 24, 18], [0, 3, 1, 2, 4, 70], [0, 3, 71, 2, 4, 5], [72, 3, 1, 2, 4, 5], [0, 3, 22, 30, 4, 5], [0, 1, 3, 4, 5, 73], [0, 1, 3, 4, 5, 74], [0, 1, 3, 21, 4, 74], [0, 1, 3, 4, 74], [0, 3, 21, 4, 5, 24], [0, 3, 27, 21, 4, 5], [0, 3, 21, 75, 4, 5], [3, 36, 1, 21, 4, 5], [0, 1, 3, 2, 4, 74], [0, 3, 21, 30, 4, 5], [0, 3, 2, 75, 4, 5], [0, 1, 3, 2, 4, 76], [0, 3, 77, 2, 4, 5], [0, 3, 2, 78, 4, 5], [0, 1, 3, 4, 18, 79], [0, 1, 3, 4, 79], [0, 3, 1, 4, 18, 10], [0, 1, 3, 4, 18, 80], [0, 1, 3, 81, 4, 18], [0, 1, 3, 81, 4], [0, 3, 1, 4, 18, 82], [0, 83, 3, 1, 4, 18], [0, 3, 1, 4, 18, 84], [0, 3, 4, 18, 84], [0, 3, 85, 1, 4, 18], [0, 3, 1, 4, 26, 18], [0, 3, 27, 1, 4, 18], [0, 3, 27, 4, 18], [0, 3, 1, 28, 4, 18], [0, 29, 3, 1, 4, 18], [0, 1, 3, 4, 18, 86], [87, 0, 1, 3, 4, 18], [0, 1, 3, 4, 34, 18], [35, 0, 1, 3, 4, 18], [0, 3, 36, 1, 4, 18], [3, 36, 1, 4, 18], [37, 0, 3, 1, 4, 18], [0, 3, 1, 40, 4, 18], [41, 0, 3, 1, 4, 18], [0, 1, 3, 2, 4, 79], [0, 1, 3, 2, 81, 4], [0, 1, 3, 4, 20, 18], [0, 1, 3, 21, 4, 18], [0, 83, 3, 1, 2, 4, 18], [0, 3, 1, 22, 4, 18], [0, 23, 3, 1, 4, 18], [0, 3, 2, 4, 18, 84], [0, 3, 27, 2, 4, 18], [0, 3, 2, 30, 4, 18], [0, 3, 1, 30, 4, 18], [0, 3, 30, 4, 18], [0, 3, 31, 1, 4, 18], [0, 1, 3, 38, 4, 18], [39, 0, 1, 3, 4, 18], [3, 36, 1, 2, 4, 18], [0, 1, 3, 4, 5, 79], [0, 1, 3, 81, 4, 5], [0, 83, 3, 1, 4, 5, 18], [0, 3, 4, 5, 18, 84], [0, 3, 4, 5, 24, 18], [0, 3, 1, 4, 24, 18], [0, 3, 4, 24, 18], [0, 3, 25, 1, 4, 18], [0, 3, 27, 4, 5, 18], [0, 1, 3, 4, 18, 32], [33, 0, 1, 3, 4, 18], [3, 36, 1, 4, 5, 18], [0, 1, 3, 19, 4, 18], [0, 83, 3, 1, 2, 4, 5], [0, 3, 2, 4, 5, 84], [0, 3, 2, 4, 24, 18], [0, 3, 30, 4, 5, 18], [3, 36, 1, 2, 4, 5, 18], [17, 0, 3, 1, 4, 18], [17, 0, 3, 27, 2, 5], [88, 3, 1, 2, 4, 5], [0, 3, 1, 2, 4, 89], [0, 3, 1, 4, 16, 18], [0, 3, 1, 90, 4, 5], [0, 3, 91, 2, 4, 5], [0, 15, 3, 1, 4, 18], [0, 3, 1, 92, 4, 5], [0, 3, 93, 2, 4, 5], [94, 3, 1, 2, 4, 5], [0, 3, 1, 4, 18, 14], [0, 3, 2, 4, 24, 14], [0, 1, 2, 3, 4, 95], [0, 1, 3, 21, 13, 4], [0, 1, 3, 13, 4, 96], [0, 1, 3, 2, 4, 96], [0, 1, 3, 4, 96], [0, 27, 2, 3, 13, 4], [0, 2, 3, 13, 4, 97], [0, 3, 2, 30, 13, 4], [3, 36, 1, 2, 13, 4], [0, 1, 3, 13, 4, 18], [0, 1, 3, 4, 96, 5], [0, 2, 3, 13, 4, 24], [0, 2, 3, 4, 97, 5], [0, 1, 3, 98, 4, 5], [0, 1, 3, 4, 18, 12], [0, 99, 2, 3, 4, 5], [1, 2, 3, 13, 4, 11], [3, 1, 2, 4, 5, 100], [1, 3, 4, 5, 18, 11], [1, 3, 2, 4, 18, 11], [1, 3, 4, 18, 11], [1, 3, 21, 4, 5, 11], [2, 3, 4, 5, 24, 11], [27, 2, 3, 4, 5, 11], [3, 2, 30, 4, 5, 11], [0, 1, 3, 4, 18, 11], [2, 3, 4, 5, 10, 11], [0, 2, 3, 4, 5, 101], [0, 2, 3, 4, 5, 102], [0, 2, 3, 13, 4, 10], [0, 3, 2, 4, 5, 103], [0, 3, 4, 5, 18, 10], [0, 3, 2, 4, 18, 10], [0, 3, 4, 18, 10], [0, 3, 21, 4, 5, 10], [3, 36, 2, 4, 5, 10], [0, 1, 3, 4, 18, 10], [0, 3, 4, 5, 9, 10], [1, 3, 4, 5, 9, 11], [0, 1, 3, 4, 5, 104], [0, 1, 3, 4, 105, 9], [0, 1, 3, 4, 5, 106], [0, 1, 3, 13, 4, 9], [0, 3, 4, 5, 107, 9], [0, 3, 4, 5, 24, 9], [0, 3, 27, 4, 5, 9], [3, 36, 1, 4, 5, 9], [0, 1, 3, 2, 4, 105], [0, 1, 3, 4, 18, 9], [0, 3, 2, 4, 5, 107], [0, 3, 30, 4, 5, 9], [0, 1, 4, 5, 9, 8], [0, 2, 4, 5, 10, 8], [1, 2, 4, 5, 8, 11], [0, 1, 2, 13, 4, 8], [0, 1, 4, 5, 18, 8], [0, 1, 2, 4, 18, 8], [0, 1, 4, 18, 8], [0, 1, 21, 4, 5, 8], [0, 2, 4, 5, 24, 8], [0, 27, 2, 4, 5, 8], [0, 2, 30, 4, 5, 8], [1, 2, 4, 5, 108, 8], [0, 3, 1, 4, 18, 8], [3, 1, 2, 4, 5, 108], [36, 1, 2, 4, 5, 8], [0, 1, 2, 5, 7, 8], [0, 1, 3, 5, 7, 9], [0, 2, 3, 5, 7, 10], [1, 2, 3, 5, 7, 11], [0, 1, 2, 3, 7, 109], [0, 1, 3, 5, 7, 110], [0, 1, 3, 5, 18, 7], [0, 1, 3, 2, 18, 7], [0, 1, 3, 18, 7], [0, 2, 3, 5, 7, 111], [0, 2, 3, 5, 24, 7], [0, 3, 2, 30, 5, 7], [3, 36, 1, 2, 5, 7], [0, 1, 2, 3, 4, 109], [0, 1, 2, 3, 13, 7], [0, 1, 3, 4, 5, 110], [0, 1, 3, 4, 18, 7], [0, 1, 3, 21, 5, 7], [0, 2, 3, 4, 5, 111], [0, 27, 2, 3, 5, 7], [0, 1, 2, 3, 6, 7], [0, 1, 2, 4, 6, 8], [0, 1, 3, 4, 6, 9], [0, 2, 3, 4, 6, 10], [1, 2, 3, 4, 6, 11], [0, 1, 2, 3, 4, 112], [0, 1, 3, 2, 4, 113], [0, 1, 3, 4, 114, 6], [0, 1, 3, 21, 4, 6], [0, 2, 3, 4, 115, 6], [0, 27, 2, 3, 4, 6], [0, 3, 2, 30, 4, 6], [3, 36, 1, 2, 4, 6], [0, 1, 3, 4, 5, 114], [0, 1, 3, 4, 18, 6], [0, 2, 3, 4, 5, 115], [0, 2, 3, 4, 24, 6]]
def F6 : List (List ℕ) := dec [[0, 3, 4, 18, 115], [0, 1, 3, 4, 116], [0, 3, 4, 18, 111], [0, 1, 3, 4, 117], [0, 3, 18, 7, 111], [0, 1, 3, 7, 117], [0, 3, 1, 4, 18, 118], [3, 1, 4, 18, 108], [0, 1, 18, 7, 8], [0, 1, 4, 18, 118, 8], [1, 4, 18, 108, 8], [0, 3, 4, 18, 107], [0, 1, 3, 4, 119], [0, 3, 18, 7, 10], [0, 4, 18, 10, 8], [0, 3, 4, 18, 120], [0, 3, 4, 18, 103], [0, 3, 4, 18, 102], [0, 3, 4, 18, 101], [1, 3, 18, 7, 11], [1, 4, 18, 8, 11], [3, 4, 18, 10, 11], [3, 1, 4, 18, 100], [0, 99, 3, 4, 18], [0, 3, 99, 4, 18], [0, 3, 4, 96, 24], [0, 3, 4, 97, 18], [0, 27, 3, 4, 96], [0, 1, 3, 4, 121], [0, 1, 3, 96, 7], [0, 1, 4, 96, 8], [0, 3, 4, 96, 10], [1, 3, 4, 96, 11], [0, 122, 3, 1, 4, 96], [0, 3, 4, 96, 123], [0, 3, 27, 4, 96], [3, 36, 1, 4, 96], [0, 3, 30, 4, 96], [0, 3, 4, 97, 96], [0, 3, 93, 4, 18], [94, 3, 1, 4, 18], [0, 3, 1, 4, 124], [0, 3, 1, 4, 125], [0, 3, 91, 4, 18], [0, 3, 1, 4, 126], [88, 3, 1, 4, 18], [0, 3, 2, 127, 5], [0, 83, 3, 1, 4, 18], [0, 3, 52, 4, 18], [0, 3, 24, 18, 7], [0, 4, 24, 18, 8], [3, 4, 24, 18, 11], [0, 3, 127, 5, 18], [3, 36, 4, 5, 18, 84], [0, 83, 3, 4, 24, 18], [0, 1, 3, 4, 74], [0, 3, 81, 4, 24], [0, 3, 27, 81, 5], [0, 3, 4, 24, 79], [0, 3, 30, 18, 7], [0, 30, 4, 18, 8], [3, 30, 4, 18, 11], [0, 3, 4, 18, 84], [0, 3, 2, 127, 18], [3, 36, 2, 4, 18, 84], [0, 83, 3, 30, 4, 18], [0, 3, 27, 2, 81], [0, 3, 30, 81, 4], [0, 3, 30, 4, 79], [0, 3, 1, 4, 128], [3, 36, 1, 18, 7], [3, 36, 4, 18, 10], [36, 1, 4, 18, 8], [3, 36, 1, 4, 18, 129], [130, 3, 36, 1, 4, 18], [0, 130, 3, 1, 4, 18], [0, 1, 3, 4, 131], [0, 3, 50, 4, 18], [0, 3, 132, 4, 18], [0, 133, 1, 4, 18], [3, 36, 1, 4, 18, 86], [0, 3, 1, 134, 4], [0, 3, 27, 18, 7], [3, 27, 4, 18, 11], [0, 3, 1, 4, 135], [3, 36, 85, 1, 4, 18], [0, 3, 4, 18, 136], [0, 3, 18, 84, 7], [0, 3, 4, 18, 84, 8], [0, 4, 18, 84, 8], [3, 4, 18, 84, 11], [0, 3, 127, 18, 84], [0, 3, 127, 4, 18], [0, 3, 127, 18], [0, 137, 3, 4, 18, 84], [17, 0, 3, 4, 18, 84], [0, 3, 4, 84, 86], [0, 3, 36, 4, 18, 84], [3, 36, 4, 18, 84], [37, 0, 3, 4, 18, 84], [0, 3, 1, 127, 18], [0, 137, 3, 1, 4, 18], [3, 36, 1, 4, 18, 84], [0, 83, 3, 1, 18, 7], [0, 83, 3, 4, 18, 10], [0, 83, 1, 4, 18, 8], [0, 3, 1, 4, 18, 138], [83, 3, 1, 4, 18, 11], [0, 83, 3, 4, 18, 84], [0, 83, 3, 85, 1, 4], [0, 83, 3, 139, 4, 18], [0, 3, 139, 4, 18], [0, 83, 3, 1, 4, 86], [83, 3, 36, 1, 4, 18], [37, 0, 83, 1, 4, 18], [83, 140, 3, 1, 4, 18], [140, 3, 1, 4, 18], [0, 3, 4, 84, 82], [3, 36, 1, 4, 18, 82], [0, 1, 3, 81, 7], [0, 1, 3, 4, 141], [0, 1, 81, 4, 8], [0, 3, 81, 4, 10], [1, 3, 81, 4, 11], [0, 3, 1, 81, 4, 142], [143, 0, 3, 1, 81, 4], [0, 3, 27, 81, 4], [0, 3, 27, 1, 81], [0, 3, 27, 81], [0, 3, 81, 4, 144], [3, 36, 1, 81, 4], [0, 83, 3, 1, 81, 4], [0, 3, 1, 4, 142, 18], [143, 0, 3, 1, 4, 18], [0, 3, 81, 4, 84], [0, 3, 27, 81, 18], [0, 3, 4, 144, 18], [3, 36, 1, 81, 4, 18], [0, 3, 145, 4, 18], [0, 1, 3, 79, 7], [0, 1, 4, 79, 8], [0, 3, 4, 79, 10], [1, 3, 4, 79, 11], [0, 1, 3, 4, 146], [0, 3, 1, 4, 79, 147], [0, 3, 4, 148, 79], [0, 3, 27, 4, 79], [3, 36, 1, 4, 79], [0, 3, 1, 4, 18, 79, 8], [0, 3, 1, 4, 18, 147], [0, 83, 3, 1, 4, 79], [0, 3, 4, 18, 148], [0, 3, 4, 84, 79], [3, 36, 1, 4, 18, 79], [0, 3, 78, 4, 18], [0, 3, 77, 4, 18], [0, 1, 3, 4, 96], [0, 3, 75, 4, 18], [0, 3, 30, 4, 74], [0, 3, 27, 21, 13], [0, 1, 3, 4, 149], [0, 1, 3, 74, 7], [0, 1, 4, 74, 8], [0, 3, 4, 74, 10], [1, 3, 4, 74, 11], [0, 1, 3, 81, 4], [0, 150, 3, 1, 4, 74], [0, 3, 4, 74, 151], [0, 3, 27, 4, 74], [3, 36, 1, 4, 74], [0, 3, 75, 4, 74], [0, 3, 4, 24, 74], [72, 3, 1, 4, 18], [0, 3, 71, 4, 18], [3, 36, 2, 4, 24, 18], [3, 36, 4, 24, 18], [0, 3, 69, 4, 18], [0, 3, 21, 69, 5], [0, 3, 4, 18, 68], [0, 1, 3, 4, 152], [0, 1, 3, 4, 135], [0, 1, 3, 4, 153], [0, 27, 1, 3, 81], [0, 27, 3, 21, 13], [0, 27, 3, 4, 74], [0, 27, 3, 4, 79], [0, 27, 3, 18, 7], [0, 27, 4, 18, 8], [27, 3, 4, 18, 11], [0, 27, 3, 81, 18], [0, 27, 3, 81, 4], [0, 27, 3, 81], [0, 83, 3, 27, 4, 18], [17, 0, 3, 27, 18], [0, 3, 4, 18, 154], [3, 36, 27, 4, 18], [0, 27, 3, 2, 81], [0, 3, 64, 4, 18], [0, 27, 3, 81, 5], [0, 3, 4, 63, 18], [0, 3, 4, 18, 62], [0, 3, 1, 4, 155], [0, 3, 60, 1, 18], [0, 3, 1, 156, 4], [58, 3, 1, 4, 18], [0, 3, 1, 4, 157], [3, 36, 2, 4, 5, 84], [3, 36, 30, 4, 5, 18], [3, 36, 30, 4, 18], [0, 3, 2, 55, 13], [0, 3, 55, 4, 18], [0, 3, 4, 18, 54], [0, 3, 1, 4, 18], [0, 52, 3, 4, 18], [0, 50, 3, 4, 18], [0, 1, 3, 4, 158], [0, 48, 1, 4, 18], [0, 1, 3, 4, 159], [3, 1, 4, 18, 46], [0, 3, 45, 4, 18], [0, 1, 3, 4, 18], [0, 1, 3, 4, 128]]
def F5 : List (List ℕ) := dec [[3, 36, 4, 18, 154], [17, 0, 3, 18, 154], [0, 27, 3, 141], [27, 3, 81, 11], [0, 3, 127, 74], [3, 36, 4, 74, 151], [3, 36, 4, 18, 148], [0, 83, 3, 4, 148], [0, 3, 1, 18, 160], [0, 3, 4, 84, 147], [0, 3, 4, 18, 148, 8], [0, 1, 4, 18, 147, 8], [3, 36, 4, 148, 79], [0, 3, 1, 160, 79], [3, 36, 4, 144, 18], [3, 36, 27, 81, 18], [143, 0, 3, 27, 18], [0, 3, 1, 4, 18, 161], [0, 3, 4, 142, 84], [36, 1, 4, 142, 18], [3, 36, 81, 4, 144], [0, 3, 81, 62], [3, 36, 27, 81], [143, 0, 3, 27, 81], [0, 3, 1, 81, 4, 161], [0, 3, 27, 81, 142], [0, 3, 4, 144, 142], [36, 1, 81, 4, 142], [0, 27, 81, 8], [0, 3, 27, 141], [0, 3, 162, 18], [3, 36, 139, 4, 18], [0, 83, 3, 162, 18], [140, 3, 139, 4, 18], [140, 3, 4, 18, 84], [0, 83, 1, 4, 79, 8], [3, 36, 1, 127, 18], [3, 36, 4, 84, 79], [3, 4, 18, 84, 46], [3, 36, 81, 4, 84], [3, 36, 4, 84, 82], [163, 3, 4, 18, 84], [0, 3, 127, 79], [0, 3, 18, 164], [0, 3, 127, 82], [0, 83, 3, 127, 18], [0, 3, 127, 165, 18], [166, 0, 3, 127, 18], [0, 3, 127, 86], [0, 3, 36, 127, 18], [3, 36, 127, 18], [37, 0, 3, 127, 18], [0, 3, 81, 127], [17, 0, 3, 127, 18], [3, 36, 127, 4, 18], [0, 137, 3, 127, 18], [3, 36, 127, 18, 84], [3, 127, 18, 11], [0, 127, 18, 8], [0, 3, 4, 84, 79, 8], [0, 3, 127, 18, 8], [3, 36, 4, 18, 136], [3, 27, 81, 11], [3, 36, 4, 84, 86], [3, 36, 167, 4, 18], [3, 36, 4, 84, 129], [36, 1, 4, 18, 79, 8], [36, 4, 18, 84, 8], [3, 36, 18, 84, 7], [0, 3, 55, 81], [3, 36, 2, 127, 18], [3, 36, 4, 18, 84], [0, 3, 69, 81], [3, 36, 127, 5, 18], [0, 3, 127, 18], [3, 36, 2, 127, 5], [88, 3, 4, 18, 84], [0, 3, 27, 81], [0, 3, 127, 96], [3, 36, 4, 96, 123], [0, 27, 3, 81], [3, 4, 18, 84, 100], [83, 1, 4, 18, 100], [0, 83, 3, 4, 120], [3, 36, 4, 18, 120], [4, 18, 84, 108, 8], [0, 4, 84, 118, 8], [1, 4, 18, 108, 118], [3, 1, 4, 18, 79, 108], [3, 4, 18, 84, 108], [83, 1, 4, 18, 108], [0, 3, 4, 84, 118]]
def F4 : List (List ℕ) := dec [[4, 84, 108, 118], [3, 36, 127, 96], [3, 36, 168, 18], [0, 3, 127, 118], [3, 127, 18, 108], [3, 4, 84, 79, 108], [0, 127, 118, 8], [127, 18, 108, 8], [3, 127, 18, 100], [88, 3, 127, 18], [36, 127, 18, 8], [3, 36, 127, 129], [3, 36, 127, 86], [169, 3, 127, 18], [36, 127, 165, 18], [3, 36, 18, 164], [0, 3, 127, 79, 8], [163, 3, 127, 18], [3, 36, 127, 82], [3, 127, 18, 46], [36, 4, 84, 79, 8], [3, 36, 127, 79], [83, 1, 4, 79, 108], [140, 3, 127, 18], [140, 3, 162, 18], [3, 36, 162, 18], [0, 3, 27, 81, 161], [0, 3, 4, 144, 161], [36, 1, 81, 4, 161], [36, 27, 81, 142], [3, 36, 81, 127], [36, 4, 144, 142], [0, 3, 127, 142], [36, 4, 142, 84], [0, 3, 4, 84, 161], [36, 1, 4, 18, 161], [1, 4, 18, 147, 108], [3, 4, 18, 148, 108], [0, 4, 84, 147, 8], [0, 3, 127, 147], [0, 1, 18, 160, 8], [0, 3, 84, 160], [0, 83, 4, 148, 8], [0, 3, 4, 170], [36, 4, 18, 148, 8], [3, 36, 127, 74], [3, 36, 127, 18]]
def F3 : List (List ℕ) := dec [[0, 3, 171], [0, 4, 170, 8], [0, 84, 160, 8], [1, 18, 160, 108], [36, 4, 84, 161], [36, 127, 142], [36, 4, 144, 161], [0, 3, 127, 161], [36, 27, 81, 161], [83, 4, 148, 108], [0, 127, 147, 8], [36, 127, 79, 8], [4, 84, 147, 108], [3, 127, 79, 108], [127, 108, 118]]
def F2 : List (List ℕ) := dec [[127, 147, 108], [36, 127, 161], [84, 160, 108], [4, 170, 108], [0, 171, 8]]
def F1 : List (List ℕ) := dec [[171, 108]]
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
theorem lvl6pa : (expand 6 (F7.take 118)).all (fun x => memL x F6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl6pb : (expand 6 (F7.drop 118)).all (fun x => memL x F6) = true := by decide +kernel
theorem lvl6p : (expand 6 F7).all (fun x => memL x F6) = true :=
  expand_split 6 118 F7 _ lvl6pa lvl6pb
theorem lvl6 : lv 6 F7 F6 = true := by
  simp only [lv, Bool.and_eq_true]
  exact ⟨ng6, lvl6p⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ng5 : F6.all (fun ws => !(ws == [GoalE])) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5pa : (expand 5 (F6.take 111)).all (fun x => memL x F5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5pb : (expand 5 (F6.drop 111)).all (fun x => memL x F5) = true := by decide +kernel
theorem lvl5p : (expand 5 F6).all (fun x => memL x F5) = true :=
  expand_split 5 111 F6 _ lvl5pa lvl5pb
theorem lvl5 : lv 5 F6 F5 = true := by
  simp only [lv, Bool.and_eq_true]
  exact ⟨ng5, lvl5p⟩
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
end PEqualNP.Outside.L_meta_135899

theorem PEqualNP.Outside.L_meta_135899 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 9 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (18422537960096137386 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, hfan, _, hsz, hnc, hev⟩
  exact PEqualNP.Outside.L_meta_135899.refute_core C
    (fun g hg => ⟨(hfan g hg).1, (hfan g hg).2, by simp [PEqualNP.Outside.L_meta_135899.NT]⟩)
    (le_of_eq hsz) hnc hev
