import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135867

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

def P : ℕ := 903
def M60 : ℕ := 67621699985365151533099492469314125634412457732623554832378970755414259527260782012725408753620120050518322559136912470896940487616343748768068989243256265844273495551872650773597634262582584454787101812251032115730947621472199902571314803042180668990660938354910463787007
def P60 : ℕ := 67621699985365151533099492469314125634412457732623554832378970755414259527260782012725408753620120050518322559136912470896940487616343748768068989243256265844273495551872650773597634262582584454787101812251032115730947621472199902571314803042180668990660938354910463787008
def M2 : ℕ := 4572694308910733335065766689473578154490067932703297578860372287291877970388664234634462844811278082405982614214779995051936127481242866482949659016829825680801510281623854078472826324639004551335250233880574569163276387700345409729476058887990530175336115632928584827514546381143898439428944271529819089752718504138183690766311914248957767486052634357866621605311277879410729604818857936161616469962468226740767712595703860990285743160600415788125234715785605086087146355952728074308355562496789612701202626531324371154192292517116948789592063
def NGOAL : ℕ := 4572694308910733335065766689473578154490067932703297578860372287291877970388664234634462844811278082405982614214779995051936127481242866482949659016829825680801510281623854078472826324639004551335250233880574569163276387700345409729476058887990530175336115632928584827514478759443913074277411172037349775627084091680451067211479535278202353226525373575853896196557657759360211282259721023690719529474851882991999643606460604724441469665048543137351637081523022501632359254140477042192624614875317412798631311728282190485201631578762038325805056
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

def SH : ℕ := 1806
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
def GoalE : ℕ := 20909533242744609139551611500823682744736444268299475424456231279755047017082835801810468320565712996529567403350416441866063654569763150978289707212744922553309180683153966863366694869346930451556505128404365673524080095325748372955476340425283106841515785637795336207976646037087649149990117036220108201048606819820519127661542791121868459519204754917320673897424419160314645668776999691421099514806779557601354689003418640559754686212608242925864871167411663179851146348744372235950420984428677217444272853295648708838606952952819689058294560872837651793720302808784396413659031554516816888875474843675507218386439671536727805007799710882552293048121642608286894602183451687247029257555766867964295250278327443597703441974182206674623158146949507412100525511115828715690067742378775490333412050888491417317429515931081386446640058120387856668545844105309298242799309431815028668182896370321810695831792778608210556872939242665432235744828942024791600943281031118902062056557184357884882272383351477211922171289852598292416020228938924285478862311405173738888426597325646094933205975039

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
def rows2P : List (Fin 6 → Bool) := [pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 12, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 28, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 44, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 60, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 13, pt 14, pt 15, pt 16, pt 20, pt 21, pt 22, pt 23, pt 24, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 38, pt 39, pt 41, pt 42, pt 43, pt 45, pt 46, pt 47, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 55, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 13, pt 14, pt 15, pt 16, pt 20, pt 21, pt 22, pt 23, pt 24, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 38, pt 39, pt 41, pt 42, pt 43, pt 45, pt 46, pt 47, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 55, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 13, pt 14, pt 15, pt 16, pt 20, pt 21, pt 22, pt 23, pt 24, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 38, pt 39, pt 41, pt 42, pt 43, pt 45, pt 46, pt 47, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 55, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 13, pt 14, pt 15, pt 16, pt 20, pt 21, pt 22, pt 23, pt 24, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 38, pt 39, pt 41, pt 42, pt 43, pt 45, pt 46, pt 47, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 55, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 13, pt 14, pt 15, pt 16, pt 20, pt 21, pt 22, pt 23, pt 24, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 38, pt 39, pt 41, pt 42, pt 43, pt 45, pt 46, pt 47, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 55, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 13, pt 14, pt 15, pt 16, pt 20, pt 21, pt 22, pt 23, pt 24, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 38, pt 39, pt 41, pt 42, pt 43, pt 45, pt 46, pt 47, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 55, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 13, pt 14, pt 15, pt 16, pt 20, pt 21, pt 22, pt 23, pt 24, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 38, pt 39, pt 41, pt 42, pt 43, pt 45, pt 46, pt 47, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 55, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 13, pt 14, pt 15, pt 16, pt 20, pt 21, pt 22, pt 23, pt 24, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 38, pt 39, pt 41, pt 42, pt 43, pt 45, pt 46, pt 47, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 55, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 13, pt 14, pt 15, pt 16, pt 20, pt 21, pt 22, pt 23, pt 24, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 38, pt 39, pt 41, pt 42, pt 43, pt 45, pt 46, pt 47, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 55, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 13, pt 14, pt 15, pt 16, pt 20, pt 21, pt 22, pt 23, pt 24, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 38, pt 39, pt 41, pt 42, pt 43, pt 45, pt 46, pt 47, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 55, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 13, pt 14, pt 15, pt 16, pt 20, pt 21, pt 22, pt 23, pt 24, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 38, pt 39, pt 41, pt 42, pt 43, pt 45, pt 46, pt 47, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 55, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 13, pt 14, pt 15, pt 16, pt 20, pt 21, pt 22, pt 23, pt 24, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 38, pt 39, pt 41, pt 42, pt 43, pt 45, pt 46, pt 47, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 55, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 13, pt 14, pt 15, pt 16, pt 20, pt 21, pt 22, pt 23, pt 24, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 38, pt 39, pt 41, pt 42, pt 43, pt 45, pt 46, pt 47, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 55, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 13, pt 14, pt 15, pt 16, pt 20, pt 21, pt 22, pt 23, pt 24, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 38, pt 39, pt 41, pt 42, pt 43, pt 45, pt 46, pt 47, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 55, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 13, pt 14, pt 15, pt 16, pt 20, pt 21, pt 22, pt 23, pt 24, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 38, pt 39, pt 41, pt 42, pt 43, pt 45, pt 46, pt 47, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 55, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 13, pt 14, pt 15, pt 16, pt 20, pt 21, pt 22, pt 23, pt 24, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 38, pt 39, pt 41, pt 42, pt 43, pt 45, pt 46, pt 47, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 55, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 13, pt 14, pt 15, pt 16, pt 20, pt 21, pt 22, pt 23, pt 24, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 38, pt 39, pt 41, pt 42, pt 43, pt 45, pt 46, pt 47, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 55, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 13, pt 14, pt 15, pt 16, pt 20, pt 21, pt 22, pt 23, pt 24, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 38, pt 39, pt 41, pt 42, pt 43, pt 45, pt 46, pt 47, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 55, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 13, pt 14, pt 15, pt 16, pt 20, pt 21, pt 22, pt 23, pt 24, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 38, pt 39, pt 41, pt 42, pt 43, pt 45, pt 46, pt 47, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 55, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 13, pt 14, pt 15, pt 16, pt 20, pt 21, pt 22, pt 23, pt 24, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 38, pt 39, pt 41, pt 42, pt 43, pt 45, pt 46, pt 47, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 55, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8, pt 9, pt 10, pt 11, pt 13, pt 14, pt 15, pt 16, pt 20, pt 21, pt 22, pt 23, pt 24, pt 32, pt 33, pt 34, pt 35, pt 36, pt 37, pt 38, pt 39, pt 41, pt 42, pt 43, pt 45, pt 46, pt 47, pt 48, pt 49, pt 50, pt 51, pt 52, pt 53, pt 54, pt 55]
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

def f (x : Fin 6 → Bool) : Bool := (18374705175631630336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def INP2P : List ℕ := [0x2aadaa52d55555b54a5aaaaab6a94b555556d5296aaaaadaa52d55555b54a5aaaaab6a94b555556d5296aaaaadaa52d55555b54a5aaaaab6a94b555556d5296aaaaadaa52d55555b54a5aaaaab6a94b555556d5296aaaaadaa52d55555b54a5aaaaab6a94b555556d5296aaaaadaa52d557ffffffffff00000000001ffffffffffc00000000007ffffffffff00000000001ffffffffffc00000000000000000000000000000001ffffffffffc00000000007ffffffffff00000000001ffffffffffc00000000007ffffffffffffffffffffe00000000003ffffffffff80000000000, 0x3336cc63666666d98c6cccccdb318d99999b6631b333336cc63666666d98c6cccccdb318d99999b6631b333336cc63666666d98c6cccccdb318d99999b6631b333336cc63666666d98c6cccccdb318d99999b6631b333336cc63666666d98c6cccccdb318d99999b6631b333336cc636667ffffffffffffffffffffe0000000000000000000007ffffffffffffffffffffe0000000000000000000000000000000000000000001fffffffffffffffffffff8000000000000000000001fffffffffffffffffffff80000000000fffffffffffffffffffffc000000000000000000000, 0x3c38f07b8787871e0f70f0f0e3c1ee1e1e1c783dc3c3c38f07b8787871e0f70f0f0e3c1ee1e1e1c783dc3c3c38f07b8787871e0f70f0f0e3c1ee1e1e1c783dc3c3c38f07b8787871e0f70f0f0e3c1ee1e1e1c783dc3c3c38f07b8787871e0f70f0f0e3c1ee1e1e1c783dc3c3c38f07b8787ffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000007ffffffffff00000000001ffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000007ffffffffff, 0x3f0083f80007e0107f0000fc020fe0001f8041fc0003f0083f80007e0107f0000fc020fe0001f8041fc0003f0083f80007e0107f0000fc020fe0001f8041fc0003f0083f80007e0107f0000fc020fe0001f8041fc0003f0083f80007e0107f0000fc020fe0001f8041fc0003f0083f807ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000007ffffffffff, 0x3fc000fc0007f8001f8000ff0003f0001fe0007e0003fc000fc0007f8001f8000ff0003f0001fe0007e0003fc000fc0007f8001f8000ff0003f0001fe0007e0003fc000fc0007f8001f8000ff0003f0001fe0007e0003fc000fc0007f8001f8000ff0003f0001fe0007e0003fc000fc0007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000, 0x3fffff000007ffffe00000fffffc00001fffff800003fffff000007ffffe00000fffffc00001fffff800003fffff000007ffffe00000fffffc00001fffff800003fffff000007ffffe00000fffffc00001fffff800003fffff000007ffffe00000fffffc00001fffff800003fffff000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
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

def ELEM : List ℕ := [3049299783890312351792024020213577430234843734165736194693965795974346712698859024516909228037791188765030692974148832060068649839151079138342101443545908114632111158677714309392763558309072580488648362133694402921397887970236633181219905157867714469095192378305375330189109439845830763306245481382490010146068933844793852452193960141039158006578177005792862348711954315347570442010575060279054026076864386911258889590136861327913340224464679363399261118335427035135294517864644770459327238021068781658890671302043057143100859397965489289297920, 3659159740668374822150428824256292916281812480998883433632758955169216055238630829420291073645349426518036831568978598472082379806981294966010521732255089737558533390413257171271316269970887096586378034560433283505677465564283959817463886189441257362914230853966450396226917803474999852162424636993787013965672391426663590569133956459013346525658295131929287914418541594549512562460361127425859913951416290820219139899706959192905046287271679830601628994960056594702768411816444764207821904653065479378429329648055584527282833426635395147235328, 4302792418591077187552630666365998185886935293471660566184281620121656916277620820149860527400798790682624391231442210956516769811560947301341073353927420547092685074702030895070057218399243222150900797459115645984454955257398335821647102826366579551068284078052775863062708806223468421812627989166766185272234703747678772325323125723241899473580951638176988817792532686688597134843112475469983233400229937784916843907170189514478857731442198671825150781071392294152351324816023894675812426747780014937158656068485730173622565691374037003927551, 17583554041727423801672981742793263825521686792245226776377110085470626778446649652772482632102457925248819505996444870154762000808015932658140574842520413131610731949906926257106001984663570888384353335712706214265988635161300364683433653712198632304484848612596002804115897531642875876436720315553761145317369730201334747217259385056162303002584975411264408172217441144437112553679545721852978097872687584762103743433751101887311324401862955908867508164627385084323213792565619021063874461884880960724189860737823228790071675397368732188671, 4554833294947734657050501472166771630799130593814463957230952308649058608252617710499572737335737748895691855278405562800026358268618599726161333751885160327410463164496389468422144997146099826600587413388711189894637178018722051576695502775421065691738065418918813794567268831808192267418054028042823039077195603544073832345278984193274346913771435616044781996893761203765029611890623359106548459020000660198369486670727004796683455118968938285147855383289624315693911205841118397276044147960901201160434091891330312780531728516908975229239296, 4572693218695973393799325969621726937085495211371553051598192352666655970322626674198131370907037140680472981370919321162236755487978615006579473407308911682614494846381293904618858347880330821631259345910786438940488464985477758553208319346233902431127531728612178333328984610658084498013900406379321279429087952226310284534401528418625488133940924785381543798676202550495561260099525458540701340542087586881276975474090159915380079411247858153916188007165841253692297980414989446169575281799578557532114260580388225950629101696907469089931264, 4985218828273910392050319787922028059664933250788655882288889931766319193326814059195834518391382222364810580953200542587275147046423243976314286216494513310386923432380105132882443696994262948818365037992312209284442634293756437810571232971259799345348589118365620801456787872554411419511449758324389797530277777174822166674174427485361985381358360157264917185147053440115084385659843666117693682236435356825453925479691721178854883557527885142506530234144581088074181699438260747051117236023516402341869064185679255760139855316775451307454496359834691901146689528208593530115778425010599391566120468611188806816936889554260149607663240270649284951733836292751406619975583041569156094208213591179458284178194639774996767029810336879264535312451312648873968918653694915688305359797598744911124913694316108334281683795276215617204089215982040161521422221293432355916602722109014129570560077886607793971024601970390837324214683715622286296205500193969865995528431856635993972214814557961977592376660665505855755620848134309646983532843446606345972073560247281036103822752202081959935, 81672956899979198386106008677638730400503277469315760495289516157204850859207671082297529140490564576776862148666878838306019369391805922783564378421806081405930237200897311586452236203154719625280965013213293533439101782814198473406550474155120253477924885913235335601420922569530101065696574034103183328695293013999687575474046630508600286042503598441316163505048759964623805713329153463702499061389689828369479681293882422151478323005354111825310048698595945152430222555131750265491665886937488966638226562933289944010378112337667158194398769733959413006543664513117169590002457052137790976445105845183705278647677332130433007863722195632251975670718481884116783552141804833152087713464542707678472472802293542340316341424862323191704906382716443364369568953172145456486233903332186936387298061108500062931386559814796529656493434570127572166714218436416537749831322493528042223285067570353566509341557023998899771942479546211757230748989968213453436797990083543543678117609699337604328563438066719558121389352622121239878218769855157859078848096967066155463055154947379459423993855, 20829129025247577825431466178352663886402337251610705686854378893353236345639832533608180704285717357711807633507201622511336753548869446431740406579762939442761179895939649658995657181546618944448033642732966440357550862703933430906490121787108493910013554485111243797192806961907289961670275415501895769196092786738152737495238516571980811176567384152995369863012668810758575755417112931462961276226192724280594051261284099073486736020182308890452611247065041330356618733466095228616236849766363412514021631133688920829918807892626143263868334233984223903384750347404062459129892420144236413376445369001099658269334922681283852950823000263661926126218496165259332290344177043553341035985170170047975145435609392353014915930227859380044510342656967758112883430640883426453976073113657636627814267212081007559413893188015726651512270864879803182787555583589190762247461593820264364401202612833214096704482438166293885739658669220724911201149367724555561122425973196384460760045247740948589287397195663386930061347767757607811816383807894888163029306189669726778402179972244345578827284480, 1234178837828940614961900661180662296271164728890752068427306743910230747201789270551837512302833187734933109691789303676263773862647787790227318173524772696656772661246242954139854286709177828967852022255501650930965695258195830723550449438655401490118445604617365820016025968327757708571564307516921453187258107352649624665179961014007405172407102287379048119846962533830415735857752508498643881465126774340515859235723239022069252559463127603414764035730723807790191299626130856695316646605762303891529332480477405973098260203848568139208170906554844317241904462298780149793880149403694812780796921178383110431302044668984408408906845738701695235612158940967988490080040967147247500868087585191661920221301974467024545830794093293777277307508638618446731819950351319097479611448657037431178918394598393191021791097882290831788019307839305565951773764993096950038335236751043773991123251539859878369047722427652178479440065596303962785064760548835693294728985537944100350218194338988803721054292706834924405598281516462960089307094576808628655602092557370953704401807473305055427297280, 4177314321195056720536538343181952102444935182434249513878242586281687657355675965195332598395779560434717252076428221950147552931313609362701039456006404922656772809254878343545876180842533780252015431289160084792456060523915419542457857130252264301646825709310342214161385602012045350929251816872390490905127625517093313915398110134843779447062092893300161177067148186440325033445542297067352298588516126557475073575811509165680276434452929287707198841209836281808104123334589263232952040631132845564297294144676917408580895421898058585477000234283176905819126793923073267310831479716226763643240525876217535368216344828060622535778094281346414129093482158429894732252727218245486711919561093019190255772558653979489216138174663654070787150075701514527142813422580307368059977670198519458721459780853034383524651201439961734181223060386597833013589596276031145804136061162907389392261596908069372493354829975872322536905185015219611785369584290047773031463980369656681630038600433260799478434792978169244752299800306402899128989658752917435577644546661311119492406770115321505855307775, 6966017474786648790372383869455573876160186696745120498974574035193914217310202604631188552090768466450525610622092925269466903204388532965299150748796157861098840788238059763516012628926599892136097047475027682914393399657554245111294271012757404724958319030724507879797210805630865694551540829695234778306181104721729922316434037722604983930252019386370700657025539573126013485387291783857345909299053389271752848737494957325564278609519805880587834665573982316653616924428382860929210533494097609692504282558410519072678181277581747342121170661661192612726160094146781588603722971979371456892436787282350483381089570318823430152487975207377567128428797954844934866314817836242376150731431044335725374667551544615942551410678868393794757288552280715008693252795020025731261516867510387689178616506461112896009943863113492397301487284924613457842368383056508196167559953316067416372562339845014825731596541442907368162848437431798944518098501973158101282588768882869096112092753490337657434568393867485181066697428769451194513409966024138828049472971719407422250243660285036684478775295, 4572694291876639443402516182920933347873522135877090370640840241236126787342634715185068274079165677082036091461103801634607676014417974175182492097582155012843602656103997392322581078257388987123989018342873160126440179023145690526570419274264699550219239132956605846699632098608445024096263533552731907308118948696302607381280980562016532545158705218972179314560630208688610252825883483061098421407205962229039318866021843929092087963020520311577991055001612434436606338267151818159469992366115812443786909933475602057254035919219294805688320, 4554832221767068607447311258867565220011103669308926638188304420079587791232609669512635834163609212494128745188221082327655437742179240557558315061611916997181355354773685980718422266769041661107857740956624468708685463981054119603333402847390268572646358014574386281196621343857831741335690900869412411198164607074081509498399532049883302502553655182454146481009333545571980619164265334586151378154882284850607143278795320782971446567196276127486052335453853134949602847988956025286149437394363946248761442538242936673906794294597149513482240, 4572693780705144118932544257166685849877885799440363083631563140542260541289329793876682281385199195395726083294387706707229612306326012547379392545332709622043751081557258293082749852144010959636690571937659234521871660469241607353246532143366101864897903798124395271444590307782882675301328418042678556404924745144561472453842491514054602785301625029807790547632048036674783221444194349605884484452490436080033226125721888235758051244385280512176199536881038735368354828206530144946341370050762605228113466093947457426217788191777171252969471, 17582992032556698668454694197834351033131098723435194743006322209866055811743529974221572153940403209995717582528059325161905182460618391858221436818722473702354496773942537793214497720983432882953127308839910632882793151397451564645220856579999198534112779100379064688510200406844698589008708652196484169480576811950146827776296289627047651641884730985017659216371954965215151209010654656669834187469838386005853091802022781509339491264440597648855978449429903408266366001024920244297786210700833264724984347178591753201385180527666569150464, 4572416303881822182641030218582983860573590985619769593382492395969083740671695196476440761213743172458241952198911477906437160636949480843021115626906350795028876278809367639020217231320194170572029710885903656776356264285544084907290250751403335628630889363737414869944956478839666653783662092206397325904354880069879776377344142883947897795993284033651252162847252412760893657640291787498772576333189655952849858569490380566942668255391294614144410693024960118416557779439098831229217577801736084265999857473228946562508953997720663772626943, 545107639898211144235326581034051061294986939590624837022765445494359369163675904458754097034362698722585490529763743959632477134815798358699821329945513197617636928755659033767810569226916942055838520239332546902368339267034088685677729928695411660903793994927426428250500168489510828656151979474318158093204395390715152100694382611420780736557804794242218726232148573066804011117329628860784683691830281731844670375331628098187979506626912312198429291582361676640194585185067890444621049997855158424278839189446812846194585680188801024, 4572693744764438064242444857739712024070167356818925004238711566211061048169108325428141278481810931151933035499406252558225436745230832805877550688308662278681896117784535375095648336782843515338776347339297327262412200552041992288941459956881253508378223213937172186706289156094564937258779039070422950292377521870233930081715087986714009539852158037205289183047655893266950843765850839685616659966983312471437558872226117138535707247684830252263170029588420197277716507938384761196546113154951572110036377394762751743861068405583693509296127, 4302791892522612517109511778248013098902263148024288613543762406577251838431139168919850619826025000211164337102955279560528088554308729502042996072927669951025283803298789424593267229496730528443383796030604757662531219690834102085913962215719228473817592592727782009685404260786987982567749356475664514408945134103755126778009566155153378067669718386353243433421079343917207551176787094325067913975334212194756260509034232291323229895005226573478168758648813350566932797292628579648841595392407000359236539254111204380390598982697812584562688, 4570724287896099574197420880156391654899804234474525938909574471617910099467050250750203814265291311045282669202918795206416283343857653789401266943212985700296191021112095202620990042440306952768283042010626376249596034441280800221335377746077937257778992209477061736747411070682942349760160814405823867210335349200989391320320491825514015842333351218454096024665057448991406493640723777158258332804731372266882492766819180902913311537261026550243792678273725862114774661918168045666042809845406807197987013387544619046186430248644981941075967, 4286901425642712270405711258376378161786261652811598584505659457152805425063188279899229450471245228533033577306928978550126844736321893238101140162599595174206957218086325160871212173105036095983205168837200459629496098834839587177007227855709707985027357287494527920882566567348718339470521202803765357139094958090763213350281618091002230545019036035767674790021236441462220253093012057418273359615499225716403837811078013408249001313150110406729213486087290747731487868738974246285813764863274408899605734572271423907967863959638030292090880, 4304746631476356072960077389192671937533173407447164268202394112012670620987017553700728600018674660526744196357272263086633575531758978008339086280899503715124576423273395794848420851154462378178150014403191671619686909507460957962571422108562795602466172742404695648457993574760829295508631580637129111310178973309870902802402809742498078872817242961952131776929038084456412386224518789332093089145140305962796310763905279562672165463569246029820640997176785273832042186036674504429792062137943443553311153263648251151772943435188203853709311, 15629341156448538394226258916119512179283572816741524758264618194456922069049916101904410014226588081129014380166392740037956280609985225660127647870437245099719383378542026478742369229444414861135136391636680579034034385098678223759114371515982580906596184260676217408831128994282002180433128845190835107373100168009204270137575365799982903766293651636121449035712043376621861172273231859743122352962319406882636886698661053694003592274815597913377292059234405404632352571915009267084239071721452344571692665575302250639693931583201882406911, 4572693642005709118129239464226476340782732603346140604252797064433412046113913676832818972275103117327845958267018002171663336322722125487791660903041516504155583531302433521464047111105754207605032582182085433543324713238442514295840108866883466466366359326597435830624790196769084859681328063562904130154461175390978887186354066226092041453160633484240824363927839499446952428599760743080092760256250523338946695144732451302104049790745811048157498526901226543032320090987105121158374768347003310963486816560917217674983541969789406062575616, 3659159317358639097820515329651543512584575089024295880978154243402459979447343826785603472277283449870663854672879917462655798972237784484798334236522484916017444705492117554426127506745463710612604798289134288902841217311319204074832096668791693327675403255981192898931112217363999490494996979810204163240299168261994987917181418651546793206438586433070007349166904645598121393960125842886468494237253354362549420229064667806181075907773726936360318475224671305362746301244329089219022418105640725947056773667526592802928393153753458174590976, 4570126849371724669584723112834076595533764168126001387344439960680520309735633931552826799584627029646401648757689398087176418157498651134276434409984719008089014057863001288374448127843826674112972713304954718933956095621908265435926152428652661674976464183380258970267105564256792310212147656948827631102563094519340809557104408792664058489567403105343202634063649591719723986057381780595884229427762068405653624959314876692092045261687409093609584948338865614515640021319442031963075100989873473613659719876723639164179264326859396753653760, 3643866186244384809616207183588987951547178906687346003519271303137754353755614608367037011396460145767327038089694763184932319918101243557895421074155531056879982497046645351319013139273160249073992734644189754466358547961097745958233236536209661379675832089505005220527081071026399809368331008087782421940304900451396613357308531859623634949862327642630867277248653206594818188293602705936524143543654882612935001611119087297496456144553209022139899429910815295881039596338121129520790951624093206925203701662662258143635297616684973622820864, 3661672144309241155357669342044256650505882151146413618677952326281460364307636488546227160906590531650768387208386021771486255394343968002496396360936831378629700431248141429138206415912872124572953506375639190590160635328100106180665316699191615649344497953470537189386801268701442748609460372370478270026425185237920650383484990233086766520411287586980748445046838138955019690585170092682928570562690782570681346384581597548665050451265352825051202760474492923448521598744281196545085100203560166921240332309657280273492197204576721050796031, 15071150400861090594432463954829529601452016644715041731183738973226317709440990526836395370861352792517263866589021570750886413445342896172265946160778772060443691115022668390215856042678542901808881520506799129782818871345154001482003143961840345874217749108509209644232432305199979429400984938862505084564575918944274932866225610982742308249592520359803877543920896738929984428870580464784321486598195834299897258559112746127307160408189961459293742650191056338570026864729186683800678911390193417913187199136127482580707897456042828627968, 4518825119177650343181284885591428581334669049817973174026285872439578471518780712530154355696124808192782908993543246792526421981830056699098157680305120290114229297732032377343685292551910345881636186258448602383766511793757988226149928790627945697076082173333538356416088125677165227092992184680793434126639524360620638606588606287638708847795306108881537880623384189031176612087095343583558788240814442666293816032457349015958710708514603335032802942854230390193109333559401500880598963715646301454478532332339114031071091105361741953892351, 3443127040081801666521774605030862520834078724652570825790754702851294499997470937039997245350023409007878313806877562636072727636712185568253437405877389994536989167383255688997688195818219972855642645761100327106365909027924307412961060225179891216906432758685687902873538484021303046882060441479759765111267570813721724287868475894616537151443940661224738851587690092206933085216378259312284359110831785938842167774419799691425193310199275167393976833177218498662010403073067158003035367685199192861109453384202200669834308012647690197270528, 4572693571454086497407587215125684773499859704683709345477029612472286033482032509727037705380425454553283795451001555336758906183598207074256296320419415700565402083815576918656515650568183643276070376136868934442852005196281721672068143946775205793826554726933226247742155932417251466070090120698973655033565638196867453411028643258180949233290682034430944269719233341288387233849721528990194190303894098706093296375173653405472717758589661435729389428974684221792632712788002796549783711654439513837644197151030436251516800564574338808807424, 3049299431132199248183762774709619593820479240853579900815128536168716649539453188988002893564402874892219878894066597885546499143531487070665278530435404096681203921243431295355106255621219758843837331907611907419034347759432670062360080557326411106396169379984327415775938118086663795250055767062837634541591247874236683575566845301483696907228419756743461877668923524554744468260378989829561176315057875086442568689053367837820701877122876081586059696526584067034959785491631420079118808166207825353360734731400846842213160530298619570421760, 4567577923634393000829019506056192434744658572407411815658858685341943359488464561377284455876478816187950016511142092205984741509351975899590584300301459227975922242301899318382397606060872199527575163318914130760736276021377229792721044153114062344436731055970018107650466108848692303079798718797826865765001846023462980021800171359432439893601408523793465861202001527060608257029588710347661601026468500371106268577883564709523946904567663958865963354163992064712018552073054759515236608818378094871455448545824751433571341691867659832918016, 3036555155203654008013505986324156626289315755572788336266059419281461961463012173639197509497050121472772531741412302654110266598417702964912850895129609214066652080872204459432510949394300207561660612203491462055298789967581454965194363780174717816396526741254171017105912162805330727644500790627486183458262691365404704775672772974881065026748204098044178484403713992051991796871609709037940884070396546738522107682980301415072848438865953689681153147461059286117187171632708408220134777163591887947869314647548618490061246223006804685619200, 3054324045931322200098336615327346086059155407087385553361023123582128741386104848730651381194175852696515125924654425621264339828754642657523353729921112884380018814698435678658023013591504032292191980868984776527511527545943638544668336191611712813171162435994213658289687040173142769820623097027990851879573882653300764444107035091748332484176503818385834438901068022653255927579921668189415971818554433406361472611056956474202093930121437846860813551756182000387821867918995266957748229247612004378904857728930577876763194910024775816445951, 12559292000717575495360386629024608001210013870595868109319782477688598091200825439030329475717793993764386555490851308959072011204452413476888288467315643383703075929185556991846546702232119084840734600422332608152349059454295001235002619968200288228514790923757674703538297204330869362059104670052919411812420921694422755304184434346987825404258162818292317983103733838751626984332937811491032356182641089659520722513655955598557618745104472447315074743872419831795863738215122522642883235341658240710003433850302495127736163338082205040640, 4482819669079888150576509182387190182093380090426921072719285163719924878978587397133438717646903805274423156033193074153191479953451871799471976959242170332943971927227032130298080613526465825259846954791893109650547919037698046158732791129917718006074782490786744607523858239101549092879598152095122225984238720925130327561593702166043434737192397567854589922242374613135854068989983955323858290833548069487530551418303656300746313694449827337889448093198267170274116235211454423501155179132049984119281604256995350150049370411603553033388031, 2869272533401501388768145504192385434028398937210475688158962252376078749997892447533331037791686174173231928172397968863393939697260154640211197838231158328780824306152713074164740163181849977379702204800916939255304924189936922844134216854316576014088693965571406585727960006967750092239275318454133969434064916667342297215923383698237622742966731076115261244262112388900313507863703580425178968643546255208645182079003394541645884261457050697334963806208552159013529607469214241633984485636798812476767723113533437166674054677735973259837440, 4269019697446437292508833628299008402328781227832030672571552114364085397778402634323672919252907664271042970163808364884096109774811510793678942020964271360484955622148800033149868981632701612684107706987172164089957043158331286453707867221014800256733269329627525462264726167104168933330906559911692952258049454862975071213828680018882179361843547858537685366978161637037180342395685134119674730407569334719268465171616090174442869276660802478109906246267274766445887514089996270152402040923025906310944056747866553553945579646833092093542400, 2439439827112249881433619216170861944187874987332588955755172636779477370159087219613527382430232951012024554379319065648054919871320863310673681154836726491705688926942171447514210846647258064390918689706955522337118310376189306544975924126294171575276153902644300264151301076216661682137763558464584071853691870408482371807499236581170325170392924279184464896152334272859902662075251053585239209620711343012209564318227730346375517235075556715890983867028208863392175415591093264514747101751108354726375944202232088116438113177767792342990848, 1388611167603464650700692816908330328729683668123378528781911137369461097401149325759476644700790654418908893530763518630828202658238685760102928163216651984214704830271696923575739732758467668367933815103292486670518721390276593973621443247747123878335332387896176548525560398393225042460452188615409177765194772085462250479551554716216066401474210862608498980004995755974133226184543365641838676732727856723587905123912142526273829041973124756181737289297019392481886454117302833219095878325473031254340674965654827409025975554191327960058643835254310308994731853727187244720499364667697472318598115246141227403077617713664960868434124921457699689256144970614492582520315739493846314365341751778775546945605956815502986092220644449161016583276849959298127317511597263437041096691363491146203479388894760676215441505409120202604070933314128264019088031511761688289327171834568075855091173001920128749753047012245048045182356289638901821209318819029301125763040228700922326615635947799785181287164340923093304601125185038770178866619724904306218880055178686072276837668931786454750724095, 4572693712557331738850891713327267908065605502008571863028564516394538058745794843938600239169780780102408121083034449006567766461846043901327025485663617307745764978789290124271578571643324771933994788227301932643797421280603306919612073786991727138906163926261645413507424461120918253292566006426834605275356712585090320961679489194003133673030584934050704458136445657605517623349799957169991330208606947971800091141621555078866170393201172346764851461059402381623904682623948551707248771214497264812238553461618014966285419878397200058810368, 4269019203585078947457267884593467431348670937195011861141179950636203309355234464583204050990164024849107830451693237039765098800944081898931389942609565735353685489740803813497148757869707662381372264670656670386648086863205738087304112780256975548954637131978058382086286316641335178052240959864179626411780694504195034786550719243504533822753887709868524707517918529927223979145410635490384740741049973628745349504084695010956778294707488285261242792373713638514280811881037164614728551508107199030819763866636764538289261465343361124663296, 4572675775109056338340426719611960756322869763844590959030021236019097259982803301728369143292775243104853281004236703968368094805645326368962284519667978788202105873424103258366498649626781148698370263290995307107175915222439301079131260704191261005516197310790499832883745019664892317344496595099828396440124343015218639092408646225895677085533397686892939406925297656378839715085174850844106857829055636440200981340746188674660143618807154228353206542513739164319261490565829304410913593161368852355863991207622526894787186961851133674389504, 4251177217285115611218908380853819276805042057801903670772483186994046746048217043094876513295870170061881544437977223715754373237784784150877991253181452899693312913221086243205515329152020290586324857084888046877418305954614036951272109292244604942955137437755839423948249979247468883404463992854687594895120715391830264466699017986260849190081585787689527956946625184423370239201133642382116331598514358477436970501596906296466180776822586534904555087043159917820537229365285363017532595722558255115514157431574339439690121201890933648392192, 4269020242687160110617002068761167214952608895205441683994881528980791987229168128361802940619005210605021648492117617921708170959933293347469438991952549872879382047797847179618389818234240216853715031882293604652809743110256573816662297206771518485517833470946860720483915497229742727398297647712965688173276487822540536322862945374425200556646071355575662451192608255256783453590418517176441169306827131735001220158106238623128006972409267803241591969192803846509221329569567126132421971159508329463575126325650141025408030115905012106264575, 17583008801004605693504541280634451201694019418834215353047695468764037327681155614642461266004911591270141177687191832542700815686233378867643603854241900737184306300859779788585165383124966718777028440591265651413288683236013001729003667955480403519920707293260744584926567406069081809045632514281025230090336770635869638182994029513141108200061478373287323957770822924834001358946162665086539198614890569029348756943602653202173628653397630777181785239098305020989398312994763041043944225402457808093120282954235757327621206325448719466496, 4554830569275412535786060588795666980575958009209025275333286581159232064058974027926869993745345811111142661953893419431861364010208241598724338401368070247284486668237032624389289971577354866503425417725004095116985104549817930293567066451338173388077381855880332105308318012252781361306386217266464642269040327796110949651583510409232698745531626129526993873406313598515437482815651032253125119815633816903491618029475490757466594180930662989751977265411239686042452966535624970876681408987074183962671449303107008633459148709324173906804735, 4016981546762101944275403705869339607639758512094665963422547153326510249997049426546663452908360643842524699441357156408751515576164216496295676973523621660293154028613798303830636228454589968331583086721283714957426893865911691981787903596043206419724171551799969220019116961074855993837148331811994495261243830814542893887568295332891380089892873367187680311364380725210339994423146577336532843992165455600693691049310788931455132827172338160183079761927427374555785872370395193951533058683731737285431263513245275094108996628882955190665216, 4572693570118058746878867655756798480796697294397648597617164584902985196041061536950007643220889064841606114751610466220192417940251548142069595707532471103359316003381419635920649374033842629450485448498333437716735209142312689464314382729475013993950143318963989333142274048017821695953662327596122797192365013864898265377350567768345475317518795749847103311217412469259948660448984679584745678545508405179217416011231797762683701557601461985833872099292077428743805466307821642071040516625101736934098052986320897096470976814005505641938944, 4233014247348675099904057925094770003087492268440978571264551405644431805238209318926957281203686661352683217203458192244761167746433325894052761299901321403314698251643799786104264302607257092062318475520616671356738450402271344386290729560304572565731969647080731713372496280528552799117512527326021744115648651427484760168833775897288189464107227837892229374195232227552919471667129445450108398832749960482070663174597948432934985804244742823390731923710265470596543881113772800156319595651598023802751139777098658951557522042870660140630016, 4572693230673436184531504431823727008634468726153980923462507619280154528548296406798432005987083218095668998224604415810365895225996911425871917812334282701925087567471949077472694539067574774371133561004894549668010247508219588151125307068644960434688823105892808104683567729943244771742498209137953094472380708883341448851889022304154406040316123227720724998630269823466465824750489275778652200819624185214674675762409206122405095099525698248955664737860737173345155134937549499229951020594630873264389713438310771068495488340866800071737344, 4304187895480045807052115153769223142331514183901726773751983818174733427176643134087530564009211878904153767515385638879734444479472553125060727608201566729690874305360829290291373501366157902049216434636940349607582994041782146377339880895251935138649230165933193382474205547946173478690208348930402035359889943721810609901494293364312542269228250715907264804018071127168352103077634661929788704477711402584620653897661469902288100514841841162878684375614817814135763562581097365836956282797028569096158911990742880784064828350170036030144511, 3661671599068518337249500901582097837882054483773002607254622911664753774856870994508097139540492985316789708880076768733874194209222185448705899389948552866235274005599094282669685579311333520403346181480517750027307935376174818817710886713434897420559933812151201931167611938575868954542069284569205534111198152278355185274450724877543745325608764089942771360832391520735416579390436709626162131663432985554948591398091449099979912755516887499919517037548963843385187783264710340565065169967077743768609262731873692802029746735504801038073856, 4266470771709105623753130021521124241539675632113441100885970839025508447531233264148130575544759450812591337917261059002904433126664835558993091911281011580371863806587698063157818459849747138098710157001131575916737223557800250810502758945476200926193536202217284599648086711696068926198557621760692186920488206367097241678524442585650560765877553276987948594116513572378064613367892063871452102006275766684721108790184778191874770919541057343366284652092401216642266044843608997704563548751530527568739785416967665823337657011841355172806656, 4482819667743860400047789623018303889390217680140860324859420136150624041537616424356408655487367415562745475333801985036624991710105212867285276346355225735737885846792874847562214336992124811434262027153357612924431122983729013950979029912617526206198371082817507692923976354702119322763170358992271368143038096593161139527915626676207960821420511283270748963740553741107415495589247105918409779075162375960654671054361800657957297493461627887993930763515660377225288988731273269022411984102712207215735460092285810995003546661034719866519551, 4269019626894814671787181379198216835045908329169599413795784662402959385146521467217891652358230001496480807347791918049191679635687592380143577438342170556894774174661943430342337521095131048355145500941955664989484335116170493829935902300906539584193464729963315879382091902752335539719668617047762477137153917668863637438503257050971087141973596408727805272769555478878615147645645920029776160455212910086415069174726986397680748674205441179502553312109098927854302922453152839603528038055531952462192319847165756262643701738225298097307648, 4572693640402475817494775992983812789538937711002867706820959031350251041184748509500382897683659449673832741427748695231783550430706134769167620167577182987508280234781444782181007579264544991014330669015842837471984557973679675646535595406123236306514665637034351533104931935489769135541614711839483100745020426192615861545940375638289472754234369942740215213725654453012826140518876523793554546146187691106695638708002224530757230349559971708282877732096912781906966027689927009253121893411262691191232504898159523350995165629386582002761728, 4197008797250912907299282221890531603846203309049926469957550696924778212698016003530241643154465658434323464243108019605426225718055140994426580578838371446144440881138799539058659623581812571440529244054061178623519857646211402318873591899594344874730669964533937964480266393952936664904118494740350535973247847991994449123838871775692915353504319296865281415814222651657596928570018057190407901425483587303307398560444255717722588790179966826247377074054302250677550782765825722776875811068001706467554211701754895070535801349112471220125696, 4572693233068928742677940124264127022944263429110466497835370672602854240193430353318492133003092433578708201595341434739991723173600570709730406693339356905787206111690080112043461777305023564919108404023716171813514604012767954070708704613127172035401081381348934058954484353800276826488217769689679457481039260214747681715386521081260189621591162916188561238621083278060646737680682039226242372875126627149244350409415114562422902599869055224029028897564490084895346997566561164374575539076430204416882095098565467988223589653713895760592896, 4304466990857839530952012051249868133620429961987740015265524257785348729356447596875064571330894496548459642772174324464377979413054874289804658459056395966210512151492588969335636757959540838028879562072505290332208601798658908488478436509029006256165419383509276886356504896290714490065724420883129205377420991716636977414469315725561637886238329886544747738754220005870174252992276191510675284613810442382801939007686725337808854892985019925019886481754091162827086126402973031683560288114817865568031960605747999324755262984015057732501503, 3054323500690599381990168174865187273435327739713974541937693708965422151935339354692521359828078306362536447596345172583652278643632860103732856758932834371985592389049388532189502176989965428122584655973863335964658827594018351181713906205854994584386598294674878400070497710047568975753232009226718115964346849693735299335072769736205311289373980321347857354686621404433652816385188285132649532919296636390628717624566808025516956234372972521729127828830652920324488052439424410977728299011129581226273788151146990405300744440952855803723776, 4263921845971773954997426414743240080750570036394851529200389563686931497284063893972588231836611237354139705670713753121712756478518160324307241801597751800258771991026596093165767938066792663513312607015090987743517403957269215167297650669937601595653803074807043737031447256287968919066208683609691421582926957871219412143220205152418942169911558695438211821254865507718948884340098993623229473604982198650173752408753466209306672562421312208622663057917527666838644575597221725256725056580035148826535514086068778092729734376849618252070912, 4518825117574417042546821414348765030090874157474700276594447839356417466589615545197718281104681140538769692154273939852646636089814065980474116944840786773466926001211043638060645760710701129290934273092206006312426356528995149576845415329867715537224388483770454058896229864397849502953278832957372404717198775162257612966174915699836140148869042567380928730421199142597050324006211124297020574130751610434042759595727122244611891267328763995158182148049916629067755270262223388975346088779905681682224220669581419707082714764958917894078463, 4269019556343192051065529130097425267763035430507168155020017210441833372514640300112110385463552338721918644531775471214287249496563673966608212855720069753304592727175086827534806060557560484026183294896739165889011627074009701206163937380798278911653660130299106296499457638400502146108430674183832002016258380474752203663177834083059994922103644958917925178560949320720049952895606705939877590502856485453561670405168188501049416642049291567074444214182556606614615544254050514994936981362968155336349700437278974839176960333010230843539456, 4572693233601260422266036944806438137235328918656352181029340240007898620559015674767394383451094481463828024566616327835464129384179161661698959778007151173312121343738553675281410052468901073929769480250120976734737794347112035386171681845234330168892694331450295382125799159101839505320599894256729760371852271621726844573941520809505919306318949513625858180841264045748242496109613764436817966665238280912482055270378717744923314209678310760720650214662296520562027290436830723717490862503719102945580497505461391300810165131797378407333887, 4572693729734385798372273690240396656508365175421808917808977061509261121284535265144291800989003110395503033794816692815746717643425928896390434688391408506533117612915914613049202505202739471865892523259399163314751185955795821397666462169105710583075963825919048577791197700158256177100739990747612054609578902926306628747201267534525985472616058325186608330049739530587489351873981660693271379049299588250022985688456883541525576351587233950559202357217229806197653853703166989725963526906041360218731003137827310228596354676574297442484224, 4516540025796917276231571075931568548639064811561203150533890846599777140251268485400136963739598472224643547030364394182107748754245673613630749764775008772399924834030522203445558704591894315783019068327873375431576685331251877252865331760583198959919702311465355980403417592604746447026222257656920212556110928812681902853100376317183771555342092602024926931851268229742037540458707139087351304617410099024142359433199923579565219903314347785389627050434605604771245131042739051661467574471588876041918964613806527409617946476092359761199104, 4478266925771216441927261106339036817496930951769602389529185615025281854386588451149985711528206264942708552076458491576777598084591710217709148164412439839367763564706489363016500949344084612483050085079427889464563254248516495573555647776437617130770978140803551303816609088395408429100272081848061069986608267025695454604513259251957708838721067045072528460303728606190508695674643715235067075516589331107652169902907105752713428620400933002337478633684562924685752157101394107753545911114584528602556477575515810254562632931923066754170880, 2579668553777967959170615269731744127304293252523351239278440639259108105367265061135445384487721483254219690255891099694379852618925131256572505788974484598352039944617940105456829297239196012969376511688580944912058245826337823340138164323493235818390255905588702639018413429699709137798091680705809683656570229569706635551110728093822209833180687077041057541590661447916458786340934289723179182255285704618913836643413286486262383636569461129891961160663324653355756434401063865638801451387704130093316861462598571227712544074859081737907779103931779154661466623257050582055963280354452428649237381306624704135884152398829154136730433515852302456592891577438484313579176936627407490769682341884279049128251655888582060846811499498073267184541012842922838963927687907258615225795446189203270355823037710834608284394653709453469733576483058188799841910433013536127188009504392719499160212690638626414198366552305035906698156924582317165574689502968174995550881715967366708813439321390857595415813362698115648498703811060676718308358968270086777506553790961380164314064349917347840, 4572694306906691709272687350420248715435324317274206457070574745937926714227207775468917751571973497838466093165693361377086395116222878084669608097499408784992381160972618154369026909837493030596872842422771324074101193619391861417845417062040242475521498520974729455614723554544753784254302581875542802990917567640229908715794801014204556612394804930990860167558546571368071744717752662053443702324889686450453892049791077526102218859118116613281958727372802825516668992502369589630052578615026024335092284190411043572518749648228690872500223, 4554832732805481012020258979486234939433973633359182504399089128922192942194518260458796264245575182209158797612118453981165399897626554447369276342694413821099978121308306689148766424091450311342490918305237193082948184951372182447791545670262076724594790111881256525658834433358003420422530485237703186378655557774077853711199271165783799841228788722259211012382870525663908710938721536738721416662094286219353153493162044409116943507535651924129066685505241687454958721277133568842537682500826748935378185095682020951874047274263977866035200, 4572694291868321760908952170099959736712724237602935906840934466745422968899422444537429176415915645083831094227177631429990919667377683691557983455634220727413525855603239992896988136457953401045697439026835585049546066674171564256016310255013025204383432680611272076025080304775608107239507562856371746325449995393068557961616058691262693018834833553387221549838439884193491569100431424854683177754235467638988729727569287629370444282391800003718719351807162412084044045708084182425396620701995074392569345983248817869268691465563486354931711, 17583006937843727135165669382545551182964806008234324174154209551108706048132530543484584697997743993350760778225065998389279078661165046977707807516961964399980994131202308455766202309553685181463261648174448427132122513031728397608583355580426936299275381938496113485324748850599705895708196529604965112244896207366706867316288680507478824019909459229332041381433450217896387219098960552786460310620532417210932888090580611052574289694893204453318185945885170277995676022866197792213366914841378678191221272251757103382448615417575886553087, 4572693746367671364876908328982375575313962249162197901670549599294222053098273492760577353073254598805946252338675559498105222637246823524501591423772995795329199414305524114378687868624052731929478260505539923333752355816804830938245973417641483668229916903500256484226147417373880661398492390793843979701818271068596955722128778574516578238778421578705898333249840939701077131846735058972154874077046144703688615308956343909882526688870669592137790824392733958403070571235562873101798988090692191882290689057520446067849444745986517569110015, 3659159739065141521515965353013629365038017588655610536200920922086055050309465662087854999053905758864023614729709291532202593914965304247386480996790756220911230093892268431988276738129677879995676121394190687434337310299521121168159372728681027203062537164403366098707059542195684128022711285270365984556231642228300564928720265871210777826732031590428678764216356548115386274379476908139321699841353458587968083462976732421558226846085840490727008200155742833577414348519266652302569029717324859606175017985297890203294457086232571087421440, 4572693746100465814771164417108598316773329767104985752098576593780361885610079298205171340641347320863610716198797341674791924988577491738064251301195606875887982198218692657831514613317184529164361274977832823988528996606011024496695221174181445308254634621906409101306171040493994707375206832173273808133578146202203118115393163476549483455624044321789130141549476765295389417166587689091065171725369005998313439236167972781324723448673029702158687359271026990326543754418565915675289308184289349013582521559472290898906892156152526676164607, 3049299782554284601263304460844691137531681323879675446834100768405045875257888051739879165878254799053353012274757742943502161595804420206155400830658963517426025078243557026656897281774731566663063434495158906195281091916267600973466143940567522669218780970336138415589227555446400993189817688279639152304868309512824664418515884651203684090806290721209021390210133443319131868609838210873605514318478693384383009226195005685124324023476479913503743788652820242086467271384463615980584042991731004755344527137333517988055035647396656122429440, 4572415213799625306115765953065399571044234768032361832931310742289453847044353199486857406317549615704124462770749141652817342924639858949416536498430639470883709851547628518511636764490025093990810868265464379341568257132451571167978623703970267771180470793674765345885063922564691074773166510029139581242010771428299032771343449368754935894668279131426438731472085380486679334795351487542600392632026273622290385841964295518850700666058966886442506754066743517265670941561500647602231657906042464903230074478695628475243234884791730316509184, 4302530766799160808799937517292497673965545225628340109263924075347262347132238196001133860485471816614162591687095371290164801016931878463761267810470032419306676601464867187349954542334480510844340305228837140208530133219938265400766342227225690565933953471755204138291330074643014976499421232156486878120833645801039794076882870320879669177054504274209582283708744012194633890439756100257894862925614812337464746000145737351332434291245378743372610524355491148109444429273784607071917852917141399939320755778513565852038247084883415811489791, 3658937336645245900210639647543817481148630923332061045250455042110980671465055598893873406767321498559844301956283784755683206331546586454067687020316309828940426188161668019709228995315838791975801616164696553596141366832442899959715239680171501725550049838613514430171245881631614423646198893535049602886981492172020459057959739367005450773610814872556992360447321221229643804717508208495584799047993434189884856678736174854230586363104382891416969776751540620566297550605541369744511516897022656630267114401579244853936162611118367133663232, 3049114447204371583508866372953181234290525769443384204375379201759150559554212999078227838972767915466536918296903153963069338609622155378389739183596924857450355156801390016424357496096532326646501346803913794663451139027035749966429366400142918104625041532177928691809382838309676239542724028500208834247159851132591242859548779231032578213205276789649282720402604004247679810558197627837158096990678673052646986905994541045684623620991931914078711769828330390021568800188891941739901914891033096035422158596646107415311967051701299277987840, 4304746084372472376293570076832424224890616526663153365600171211478308700256703434591440702084569946594846137629500884214868092609612127122658653513573945266392946685454691177047081051479352492471228922715653413832553043385331385995496571810431023906460963275730595759139202426079786125527903056851180315277106499787036274922501839037949395393834567445770199410138254093529871660889938204163026571357888150795245139908562109071837428428862276278365091674958043059025714648266975083200941554590899941270778184675162185026365320375208411008073727, 4570723725753845929167178387475854963534647274019244486077711291891044433408950800709427341175128744358749611536631686387555324972865608510609209534022239193985705977924012423347611469385657437510186546927152379437907041373930931092431420640918948290635716902439504467838976672232753502764637271600704014511795303430993412686240778798023468769790704324668525040154166770890285592688821954790431290446824998287866159589254220515346799925827740189225003980489343233875822177354183217232536344385332354972931106591896327217528749005999984577871871, 4570126185021788543639891076029805960284033214860668761270419839185133613485152763322818240478071269016862580606622814937613467355417143077522184744577473136994804461367994367415000723324695428807949582751758177247414558360494783738130566758919311077443502456881327652466228547906569127399256197270049623367924858609345562080464747941993411949289729503596618743278051517600217466750588717797543179368418171884997958476738105324652770034967823924161875084499603312888543001842408430873758163073256571829104048066002349514782566490457845362851840, 4567577191146001887607794439836099170238544957268711740756733936000875976443062247687787839425660926263073608036889192835953795753210825990861539797416547113692562943602276302965570980565419800857934275785902559157626375963921339715664372773664470659977311716496837423921294013898446229721995314536610088006298150020134886650120545293308393708167050450072873366233265188928844658819534820595644545832832922156024377119295891902195212488099408494661347281688000176882369283096416651165365566525448129345099753731577164571895603098079651629629440, 6966017474786648790372383869455573876160186696745120498974574035193914217310202604631188552090768466450525610622092925269466903204388532965299150748796157861098840788238059763516012628926599892136097047475027682914393399657554245111294271012757404724958319030724507879797210805630865694551540829695234778306181104721729922316434037722604983930252019386370700657025539573126013485387291783857345909299053389271752848737494957325564278609519805880587834665573982316653616924428382860929210533494097609692504282558410519072678181277581747342121173101101019724976041527765997759465667159854358789481392542454987262858459729406043043679870405440328579152983177273910582921234689157105686824412585881062217080356478486787390065621525515651859148207241987670531030371105396215037806492791636681860753892660363757196274095164189709058983625048483078041914222074926916678539367452552648586697732732769294010196492693777180228065510512682852529757308122684501113492153087110599442487609988565894373325552260895694044458872844360544459028157067775247182775848915921639510366681773462804476821766143, 6966017474786648790372383869455573876160186696745120498974574035193914217310202604631188552090768466450525610622092925269466903204388532965299150748796157861098840788238059763516012628926599892136097047475027682914393399657554245111294271012757404724958319030724507879797210805630865694551540829695234778306181104721729922316434037722604983930252019386370700657025539573126013485387291783857345909299053389271752848737494957325564278609519805880587834665573982316653616924428382860929210533494097609692504282558410519072678181277581747342121170357986581148430117537213720414033970810692666585625530498462177555588516960057223119362562416836959432188784746983214767026297111404886686880014435178781405058112892069561897228453335862090856106146025387312603619933450478011607985748675843411959260013660157811836644694042899452667795389247212995331704873714007232987548007470081837340784438130758515496795358208326664994613586014258996902576358947074266079783341344795098280269218869550724347419239924349154861425438586906719390357456444450375121659214401935949604649996947414752827782725632, 4177314321195056720536538343181952102444935182434249513878242586281687657355675965195332598395779560434717252076428221950147552931313609362701039456006404922656772809254878343545876180842533780252015431289160084792456060523915419542457857130252264301646825709310342214161385602012045350929251816872390490905127625517093313915398110134843779447062092893300161177067148186440325033445542297067352298588516126557475073575811509165680276434452929287707198841209836281808104123334589263232952040631132845564297294144676917408580895421898058585477002673723004018069008227542289438172775667591214096232196281048854314845586503915280236063160524514297426153647861477495542787172598539108797385600715929745681961461485596150936730349021310912135178068765408470049479931732956496674604953594324813630296735934755678683788802502516178395863360823945062417085443288146439628175943560399488559717431989832348556958250982310145182439567260266273197024579205001390785241028298597387028005555835508817515369418660006378108144475215897496163643736760504025790304020490863543207608844883293089298198298623, 4177314321195056720536538343181952102444935182434249513878242586281687657355675965195332598395779560434717252076428221950147552931313609362701039456006404922656772809254878343545876180842533780252015431289160084792456060523915419542457857130252264301646825709310342214161385602012045350929251816872390490905127625517093313915398110134843779447062092893300161177067148186440325033445542297067352298588516126557475073575811509165680276434452929287707198841209836281808104123334589263232952040631132845564297294144676917408580895421898058585476999930608565441523084236990012092741079318429521892376334237056044607575643734566460311745852535910928279189449431186799726892235020786889797441202565227464869939217899178925443893180831657351132136007548808112122069494078038293244784209478531543728802856934549733324159401381225922004675125022674979706876094927226755937184583577928677313804137387821570043557116496859629948987642761842417569843630029391155751532216556281885865787164716493647489463106323459838925111040958443671094973036137179153729187385976877853301892160057245037649159258112, 1234178837828940614961900661180662296271164728890752068427306743910230747201789270551837512302833187734933109691789303676263773862647787790227318173524772696656772661246242954139854286709177828967852022255501650930965695258195830723550449438655401490118445604617365820016025968327757708571564307516921453187258107352649624665179961014007405172407102287379048119846962533830415735857752508498643881465126774340515859235723239022069252559463127603414764035730723807790191299626130856695316646605762303891529332480477405973098260203848568139208175209346736839854421571810558397806979051666842837069410464940789687683140475808153328259526671763701906399949261896247549018168595275876749543864160512861612945505105273256449139098023590024305720691304669223204394351170042153199565525410872756659652735987191120973031476502143077819770587057195781230466182710127200705165113246317198927369190921258246231612481143506996095686991242383398287852978735883047888050989494572176391673448089344215377199223051355648274972531078809091539738148689969215629014838631811482158084792406456002868011859968, 1234178837828940614961900661180662296271164728890752068427306743910230747201789270551837512302833187734933109691789303676263773862647787790227318173524772696656772661246242954139854286709177828967852022255501650930965695258195830723550449438655401490118445604617365820016025968327757708571564307516921453187258107352649624665179961014007405172407102287379048119846962533830415735857752508498643881465126774340515859235723239022069252559463127603414764035730723807790191299626130856695316646605762303891529332480477405973098260203848568139208170906554280170946633638976948415927749729503118928408222299517662029614379825113075202087340516271550441186033443567225494779389304955113570428759759064028259800607138135148321168652806237132741280833622097341204830955763203015680039076849725928154511960502179401778380982840657241498285849142606846169812313424010829000277650639924781530233177051063539217036625458805666034700679012589207486785254765063921423964575262060200248600182281423403267858989606509650035596168433502119646977497645234970588064435843420809334294070583361771800147001344, 4985218828273910392050319787922028059664933250788655882288889931766319193326814059195834518391382222364810580953200542587275147046423243976314286216494513310386923432380105132882443696994262948818365037992312209284442634293756437810571232971259799345348589118365620801456787872554411419511449758324389797530277777174822166674174427485361985381358360157264917185147053440115084385659843666117693682236435356825453925479691721178854883557527885142506530234144581088074181699438260747051117236023516402341869064185679255760139855316775451311757288252357304418256201306456606629018041573034888005109882875188440645248076058474110769433688240481813622054689115853279495174284312543612152167135883542204742087476984064368263996526540865322648331343056070311405188609487797001602267575516827218728717506422098118019685944582264198184953445691646554570466556325048559133926168877262392197240278464239851227392103945887598388501001778040690200271539712388726126504562664147959223867220041131440146351025474016072788552913476713958488578925250446965582511327671451661426702805450014666522623, 4985218828273910392050319787922028059664933250788655882288889931766319193326814059195834518391382222364810580953200542587275147046423243976314286216494513310386923432380105132882443696994262948818365037992312209284442634293756437810571232971259799345348589118365620801456787872554411419511449758324389797530277777174822166674174427485361985381358360157264917185147053440115084385659843666117693682236435356825453925479691721178854883557527885142506530234144581088074181699438260747051117236023516402341869064185679255760139855316775451307454495795688396630323367696474727399695877849126226816944459747530371884597380980347938583278196089016599706236360093799040715883963549364497047765687050189059844120338875936397818779173649300882790648771174070748009781770350277475153706428688322077953232494702903467526024458745942713447038856756585900701180439953343671671319776459865256183370083757225275371707402615826612076271207587239622476300720585924639712272050688004885958059299229022099912906179475776696425907606504821197837534191005406015179722936998627870704879711218946801663999, 4985218828273910392050319787922028059664933250788655882288889931766319193326814059195834518391382222364810580953200542587275147046423243976314286216494513310386923432380105132882443696994262948818365037992312209284442634293756437810571232971259799345348589118365620801456787872554411419511449758324389797530277777174822166674174427485361985381358360157264917185147053440115084385659843666117693682236435356825453925479691721178854883557527885142506530234144581088074181699438260747051117236023516402341869064185679255760139855316775451312027189014384370024122693666096454336781373060497779868542652100197027854920007654546069954185233229697072687607279414961277471371942164371076521172995961871674338966720169841016677127053980122514049994681960509688498246755828036028362025774922224509080764223315081800855009069404027211460939263135907180130268392179653956205721304878490744317311008542606819170383605166322173336370733045780323816842808172805916687746140847920266037470547087176016100913345317030388723888021494267367412815990583963547293983517386853821333981408126415891595263, 81672956899979198386106008677638730400503277469315760495289516157204850859207671082297529140490564576776862148666878838306019369391805922783564378421806081405930237200897311586452236203154719625280965013213293533439101782814198473406550474155120253477924885913235335601420922569530101065696574034103183328695293013999687575474046630508600286042503598441316163505048759964623805713329153463702499061389689828369479681293882422151478323005354111825310048698595945152430222555131750265491665886937488966638226562933289944010378112337667158194398769715425611329546939173147307972604289853968932269825275494132432497937271471197526914162203692792950846337507938593033215519466207293038100338967380860785873068394093791520210013749850099789068026412126864102313468480694239347835889105148387667217478142786361977936755758453317523534408986893697581473401624275293572698157419225504980132884548333682592827143171043775867882052745863126439721136856555623152870066735125871228052518067906076044556535264794853636353504487235222469980776800519737098733509461643364311203650049392113644308791296, 20829129025247577825431466178352663886402337251610705686854378893353236345639832533608180704285717357711807633507201622511336753548869446431740406579762939442761179895939649658995657181546618944448033642732966440357550862703933430906490121787108493910013554485111243797192806961907289961670275415501895769196092786738152737495238516571980811176567384152995369863012668810758575755417112931462961276226192724280594051261284099073486736020182308890452611247065041330356618733466095228616236849766363412514021631133688920829918807892626143263868334233984206860973176190589543085511474642800541313014773349563279111814333433439493755917154604901224603974698508562895710345136363178370549644309608974443021757451183371738929340092039678328894220789862114019128769700319857252608502613365024659122843314529128690246662403721939358361180081428171129735444128315080445647114656897964706669326735395032409617304426965328298668501622950794213604267857159491796459343443105061811099844746369532332804880881831684944256058245457512963919933424866100093624720672909121651225117256371192792116392624128, 1234178837828940614961900661180662296271164728890752068427306743910230747201789270551837512302833187734933109691789303676263773862647787790227318173524772696656772661246242954139854286709177828967852022255501650930965695258195830723550449438655401490118445604617365820016025968327757708571564307516921453187258107352649624665179961014007405172407102287379048119846962533830415735857752508498643881465126774340515859235723239022069252559463127603414764035730723807790191299626130856695316646605762303891529332480477405973098260203848568139208175209346698762023821191607614781925935616438412400068788483799282151271296102733895351947867917070341123810424675009436451296159116516060871769833112991448806893292212837179216238710024636375963431734419556456850815410718460414015860723952552294734063028786257454554244045549463464966707661770596012935997585658714576679049975963050504772132650632015177394025443251338352723297813855701682956768488165293859208881419169230389763079040012865601939684140387581042329748519758318143541653310071982750603001594499489295064467693149053145837150928895, 4177314321195056720536538343181952102444935182434249513878242586281687657355675965195332598395779560434717252076428221950147552931313609362701039456006404922656772809254878343545876180842533780252015431289160084792456060523915419542457857130252264301646825709310342214161385602012045350929251816872390490905127625517093313915398110134843779447062092893300161177067148186440325033445542297067352298588516126557475073575811509165680276434452929287707198841209836281808104123334589263232952040631132845564297294144676917408580895421898058585477003589768306109897906387418836349033995600242002891259767869814999776791698973197289732036926181260354797226281000165398198974614827768184763451724297482554607497751289592182615164497101628238228722385583368545405575171543602577204601673364720984986165771165403699774555628299029397004527287447311973493890060599618182600775152711885136327150663046116701972845030915401224498500205222203544995703543980807446571751356455988845058692211003765327320064735318419895519813809370260115859180858041832219208565815306525908886419442890671673044306493440, 6966017474786648790372383869455573876160186696745120498974574035193914217310202604631188552090768466450525610622092925269466903204388532965299150748796157861098840788238059763516012628926599892136097047475027682914393399657554245111294271012757404724958319030724507879797210805630865694551540829695234778306181104721729922316434037722604983930252019386370700657025539573126013485387291783857345909299053389271752848737494957325564278609519805880587834665573982316653616924428382860929210533494097609692504282558410519072678181277581747342121173407286365038742469329237740627611401045536400751361725192427973529935229658916247636271790454628148197219477721132046827094946950555965825222115878724689519690224050747276206621216894171163436594794387521007006541331338448248241166968581001279673729108852536117211974883152339298498558695492694377821715019782941077781400459664041978379942444708935521289657706920280980342184028024834057181630385023938652991042230934931959608182559094015403710818501042684581896560733104771364160816783682471443903318105073237992661793097806812718317072023552, 4572675178897575199671987712223512750329521472452625781784105742369391250527243278957848641530481611770651553176356437039273138957623460164182829691738399160297045979133712431864430466083971056757964889717613795337202740757068227760596760744174151494909693197265817881011163081914692025076517080003489158729551567198556237510808950590678430190412408557120364120322837846271590274681642614999441812904003421613971537061510624627241116152135451039841646723542839966246613934026141316522433705795995171036017459891241550325504666386228765838540800, 4268760226086120216912412922134453728006736077220737886125530882462810783375898198709518974561875081653151685615664415548297074053471017529745634857035694800430497219521946022994100494535145257305101885525479312528831594637850049953001112960200085346475058145049100168533108924953552600061976525876499305999576739065891417784125426744872967651121487555936673887345071201497333458362356728701020429686909335317211801413816841779322666031798956049061137158357339463286671509343942309945206588540975946438088138960310823935041130362063226077708288, 4268982630109249138852202098846929163139917634887560274507834795521046167149473429235936641439903009611344215228359229264696247528905726041688469568974474709048604421773535174556187769190193561915678303921216042438367693369691109810749759469469840983839239160402036134588780846796938028578202269335236717078267638320534549295299643836880863403168967815308969441316291574817202216105209647631295544590332191947546084634787626117997125955966252988245796376565855437423142370554845704408516976297018769186250354206787163608387801177580254091280384, 4268945562772060985195570569394849923951054041943089876444117476678006936520544224148200363626898354951645460292910093645296385282999941289697997116984678057612253221398270315962506556747685511147248900855259920786778343581050933167791651717924881710945208991176546806912835526489707123825497978758780481898485821778094027376770607654879547444494387772080253515654421512597224089814734161142916358773095049175823704097959162061551382635271703498381686506864436108400397227019695138664631911671011632061556651665707773662830022708327416089018368, 4572693744639672826838984665425107856658198882706608047240124948850503771520924265713554813533060451178858076990513699488974091539626475551509921059089647997230744110273174383711754209791309724164402657598733701109000515317430098230629824668106138320841126428757165626588012248602011184407439478625020535552343222321723188786741259925406416644994083053430922712214801025840170587884069966589388005172425893620678721795437772642711052038254025634374094481671669861989282119552370225185445538282935161939383593435795385046169330328143179397726207, 4572415739743324739155424648868780490616938439367416828573243338473301648242650791002280848943572926202509558390343519979554678976287719494346984150211375785499959115439508997604532626401003996523954179953411641510080307464403910845400129025842503660894065493819752639144091560508617761166705582274838837365266041523711937023683180875535864405721437399475817645010683855831288662579895995591287057262364580361692132163311908246181673293065134366900413228572572125562655080698881426618101914389399069310499407334102787570783463516027440624304127, 4572677391535241117908117797942281002538328507210737285493600883247696217388033415151007515858899900270971357934690359645906647770916788331926789693668763913285967588676672705324635302465766707830514672183690147286005129501863981266280889624983392646028396100117324363915470292089071206479912339285118144516667099470350915272123436277898094702247884763443224179094472530325251906983252370803375427736979705809144230070336360409328096733261954295352953485288473271605561976241120714221996488220037684308337307624074951892367782122518061816741887, 4572693746634876914982652240856152833854594731219410051242522604808082220586467687315983365505161876748281788478553777321418520285916155310938931546350384714770416630392355570925861123930920934694595246033247022678975715027598637379796725661101522028205199185094103867146123794253766615421777949414414151270058395934990793328864393672483673021932798835622666524950205114106764846526882428853244576428723283409063791381744715038440329929068309482116894289514440926479134219695610723715051886880867708583611864851896089528852307943210683839021055, 4269019695575998441768626245182567592544353853431545625567741075767064225361043272435830832229556718674694217184660840120903026234126188288617561162922548924396435109540979837319656194484624193328288808293222468673393528682774641362852601516794531736906293358470593781824891528944967255167907649567701751280368580798218207966679374333112515879762907060120308025075612416197366339634653544952046813945829363781642232662097492274538246595277323248256181986341254037244469802332770307633896267197109769837368569290733215768954340109206101763817472, 4269019697179231742403089716425231143788148745774818522999579108850225230290208439768266906821000386328707434023930147060782812126142179007241601898386882441043738406061968576602695726325833409918990721459465064744733683947537480012157114977554761896757987048033678079344749790224282979307621001291122780689809329996581233607093064920915084578689170601620917175277797462631492627715537764238585028055892196013893289098827719045885066036463162588130802781145567798369823865629948419539149142132850389609622880953490910092942716449608925823631360, 17583008268672926105407720738323336910628529872948532159078128063719656962095834165740210818002863706150318206412298737070294605107642426899090519186447633212269074252386216550636890219247457708115952214186460730190098348891931686266026435848322270028307757191899421413611762104506402976663507947230722339277424724814614013703788001121803035839375952822574396931885369436885783291428273579225444785899666825305195040499588566515563190290142461936790701131960699356471489653630079937160704651858827784786801650442538037440895658136413717659647, 4269019696912026192297345804551453885247516263717606373427606103336365062802014245212860894389093108386371897884051929237469514477472847220804261775809493521602521189975137120055522471018965207153873735931757965399510324736743673570606362734094723536782704766439830696424773413344397025284335442670552609121569205130187396000357449822947989795534793344704148983577433288225804913035390394357495325704215057308518113026039347917327262796265522698151699316023860830293297048812951462112639462226447546740914713455442754924000163859774934930685952, 17583008534838765899456131009478894056161274645891373756062911766241847144888494890191336042003887648710229692049745284806497710396937902883367061520344766974726690276622998169611027801186212213446490327388863190801693516063972343997515051901901336774114232242580082999269164755287742392854570230755873784683930428304195442981287865244667878203269251541222868041975753280683662505894136184513241680955493706924047470981390157608160970409192313433485203354361414638928019900743582896911213100994867235405515384098790095051595258773941725954047, 20829131526986393188138147366321174463727995938243376420623224825260088274653327586769514782110051660480140925809230596316037620358060179005868226930694199432284929050942990387317424916731098181238439075450238503130925811048606472045623763022353222916819925525813971256433072153086592588054092544817767090203027031160617854798496776262367567511575787032730764819367783117606958743650506148541765673677113958430975789743188620653802706387195858722221719472366508884353051690985916174430629672117642916311832651717058655809005185860843029575627193007980997398620547095319871795852131374770821300260694571317311727350418819336156292593733413193172629251748077842905793916155685692605583763308457301362819356280941125452749511406339671547896416123860480229201199045612301316540164012198631280782558757123360596359166200038132650004845947396471002119856604803202092680532182605829750275275892712048713703176020510890314972672159715920985944818781612814223903815539399683855364120929430895535523521117393084909414674517098783769771266113609638781477263117561634696520772576872053880837835325440, 4570126287229471024554480620153539904168607207670719934512576780953654643677534481512050326494464462959868591091402289268315459786506605855484377000793972501778529014674918509101069554789177158854876218221480722122267102554558396307022195323493672707833188876342701701358671165806603463216624114143707778404023048749344830923024695765173511417024756211557631649552758913618603085105479958228057187069855694426637291781749916304525533650254122732590796254628554938945659709292348527692179123360128770467969850871102379594171125129506617116590080, 4567577361492139355798777013375655743379501611952130362826995505615077693430365111336507982786316249501416958844854983387123783138359930620798526891110712721665437199113816539109019033006222684269478668235440133949047282954027360663817087047955073377293455748932460838742031710398503456084275175992707013066461800253467001387720458331941892821058761630007894876691110848959487356077686887979834558668562126392089935400318604321957435293134377597847174660453681389141575071689012095774938015799799027305872124354277113705510455620532657025187840, 17583552045483625346309904709126585234026100995173914798991232316554200407501694219389043452094778356049483363715595762133238711138299862776066507338291909913178611768131064114799970120122912098405317486694687759679024881370995431697269033310355631710936285732491040911685377650782830255003753189115125304768576954029474027636010404134675985273385235021400874846539562315953018445185576182194501384953985972620710514820239168692827973508989069683658741496622020469372999616333042843454676509622318230279646517259956065722262436349142947069951, 3659159739065141521515965353013629365038017588655610536200920922086055050309465662087854999053905758864023614729709291532202593914965304247386480996790756220911230093892268431988276738129677879995676121394190687434337310299521121168159372728681027203062537164403366098707059542195684128022711285270365984556231642228300564928720265871210777826732031590428678764216356548115386274379476908139321699841353458587968083462976732421558226846085840490727008204229814786246386521056157976465179517547654608685541055775324922461943999131524788813561856, 3049299782554284601263304460844691137531681323879675446834100768405045875257888051739879165878254799053353012274757742943502161595804420206155400830658963517426025078243557026656897281774731566663063434495158906195281091916267600973466143940567522669218780970336138415589227555446400993189817688279639152304868309512824664418515884651203684090806290721209021390210133443319131868609838210873605514318478693384383009226195005685124324023476479913503743792726892194754976275564405780673791915433226389414817109741434172088651830818706650677903360, 2579668553777967959170615269731744127304293252523351239278440639259108105367265061135445384487721483254219690255891099694379852618925131256572505788974484598352039944617940105456829297239196012969376511688580944912058245826337823340138164323493235818390255905588702639018413429699709137798091680705809683656570229569706635551110728093822209833180687077041057541590661447916458786340934289723179182255285704618913836643413286486262383636569461129891961160663324653355756434401063865638801451387704130093316861462598571227712544074859081737925362110869622881796632292639596133238928086362686752823391590857733410184016682942313738834728177509203063234817957575827763392240341983605115298286644306284260043259453964344348263156365184679536528832715461270054961476959416304867198581375873125502545737761533824319933033245253415349177930106088023301044738117799720403443476690011871543519069671919970667795631816770201423125797117477368777476195221920179107883641462327019940998508332525844175781361698532976111324521570008852890085223200346948277998778805548064762612929481925803900927, 4572693746361433103006735319366645366943363825456582053820620268426194189265864289774848029825817074807292504413230931844642655376966605661783209942312045081256641813929956064809493162274476042370759576018511742026081771555074236235330391653202727908853062064241256156220233571999252973755925412771573858964816556091171418657380087171451198594035517829517180009708198196329738119052646015317343441337318273761150673455116926685091293928399129361243337046996896441638648851816262146301243959341105060667250671506609784735530215048940059348697087, 4572693746095267263212686909095489809797831080683639212223635484723671999083071629050396904601816050864732592927593485296906452271677310185798933399978147947494184197905719283190519024692537287865429037905309339565470176387902195577598903037149148842107255589190575494634576169348471634339734350488048707519410050387681837228102587307328333751671624530798531538598107812485940239838180152712055644442262446879531821024635125093998696148280079509746642544774495726356192321569148643341493450891969021216631957772953532677919515448302531340402687, 4572693710686892888110684330210827098281178127608086816024753477797516886328435482050758152146429834506059368103886924243374682921160721396265644627621894871657244466181469928441365784495247352578175889533352237227233906805046661828756808082771458619079187955104713733067589822961716575129567096082843404297675838520333457714530183508233470190949944135633327116233896436765703620588768368002363413746866977034173858632102957178961547711817693116911127201133381652422486970866722589188742997488581128338663066004484677181294180340770209729085440, 4536970645661296429245955798078911154257459501322676909739527150804233774385762928421491809993953185297417116258439155619096162886872910366751400597354759244640443394426841253930262807359022696985205201674034744186051379210270009429739257815958585475290294590255474618673749908957384415025729866408773997762684851128523544354557831349787219887334567567747676027769191234268694609679663371611942969076728891757235591676338006554735809144740830282812243780861579512161738354887649481051158453315957137458847541231229161171784138485523737355485184, 4572693235464421300824375816704527037254058132066952072208233725925553951838564299838552260019101649061747404966078453669617551121204229993588895574344431109649324655908211146614229015542472355467083247042537793959018960517316319990292102157609383636113339656805060013225400977657308881233937330241405820489697811546153914578884019858365973202866202604656397478611896732654827650610874802673832544930629069083814022283751328882571498670511623885281636893499876513797436073633313935459483003733159692292284274814368022420599996853177372370796544, 4304746086235633254851908948730513124909345740073753256779064697395964031536252059662598578652577114192765518028963010049021514346637195454548589309911225202730149997624348648379900014552923774008542689508070231056834209555535670599616992122806077373681608601085360390238804244635255501441240492835856375394952039711463344927444338086809449290381820536800738707892288718160934730538362021501427698917462483239417761500576429799625095729479482344736908060794410587448759224853125090146802954120438727212901678680911090231625203911287976646148095, 4269019203585078947457267884593467431348670937195011861141179950636203309355234464583204050990164024849107830451693237039765098800944081898931389942609565735353685489740803813497148757869707662381372264670656670386648086863205738087304112780256975548954637131978058382086286316641335178052240959864179626411780793865352942020626512943358925435120988781755108722712213844126871519506824471615099240118446403648258900648604284106455363416582296983498365871918080497006695872787391811107890115426986709247621642164840917004133920595815482255212544, 4251177762392755509430052616180400310856103352788843261397320209759492240407586206770780972049967204424580267023467753479498332870261918966676349953002782845206510530858014998864549096962589517503266912923408286209965208322953303985360794969974533638366798341549834351374610608047652007763759549514197755087644495499650938861094533409742437963702162635368180805606026610721072523807421683365562751272978136578464184501543614457748590591125065045196267571547532740627358751225532731972053088936623486485153442956195777624526355350323457547042816, 4016981546762101944275403705869339607639758512094665963422547153326510249997049426546663452908360643842524699441357156408751515576164216496295676973523621660293154028613798303830636228454589968331583086721283714957426893865911691981787903596043206419724171551799969220019116961074855993837148331811994495261243930175700801121644089032745771702259974439074264326542077977134465449931723192562633892663745429893047896772472087617093200788831039800231032548470581768235836726666416635648563880902709444097652858508291701645423707574054647995826175, 1470199375093992965955289367307627029170716615765146505499715116082516207698377033105684574462292603760529063372264995249915556350451236086195686935213719201595189827139932846126379816722467558039400452645900038661272168672712639276124395517153895043227786288880620525189770904167344777700966127151807872621350983070327119139322012128646538314740480284911768190124903576982412716917911764683296557092393229189266422243226462195702085358294681804829413383108163367026756709383580529490184516337202162701850496406794887673590547546928365780964831382063124558031333973318706922886554241756596394833245213792481881321176061869024533443725606669383885133852622745215203002399475881002148652933267468461100585104425997915500599179204161325521434328182512461818168422467643886490940066421479365275040166552118328355881879367341992558516493016464021492192160520630034285294936521130761061249289790353089119659241616149890802899653579893062138381160733679649743139773078575470047970005454554287980191590766420306383741948390320106676011472814541885863714133986112176535515386473586574980720623615, 4554830567404973685045853205679226170791530634808540228329475542562210891641614666039027906721994865514793908974745894668668280469522919093662957543326347811195966155629212428559077184429277447147606519031054399700421590074261285202711800747117904868250405884723400424868483374093579683143387306922473441291359453731354086404434204723463035263450985331109616531503764377675623480054619443085497203353893845965865385519956892857561971499547183759898253005485218956841035254778399008358175635261158047489095961845973670848467909171697183577079807, 4554832698736253518382062464778323624805782302422498779985036814999352598797057687729052235573444117561490127450525295870931402420596733521381878923955580699505403270205998641920076813603289734660182039815329678124664003553350978258161002815403956181131561305394131842694686894057991975150074512946483801366622827727411430763679288558057100018650446486272206710291301393657780171487091123261883414094948445372140042391491440749264427652297235096636295564318725117621263649301430409387564260595527519840587560574949336211249207941286607393390592, 4554813125822618110535881045524100279781198671352803911538596078174272426115948519650288215950990679506578541984270296787437899423899637009552351365137577705432086103354555043874616459839704019082988051576318861398590116413987258932175015744728780789068426482127160656990226096814084464952172433465779355125613590599668351101687493382408550059096529638595833437800727686882504712874214863349501367885783867999067086346357190432712497644579046226017594940085694360787088639612360388186027898516424788654277440547521375286039596930465895800635392, 1388611167603464650700692816908330328729683668123378528781911137369461097401149325759476644700790654418908893530763518630828202658238685760102928163216651984214704830271696923575739732758467668367933815103292486670518721390276593973621443247747123878335332387896176548525560398393225042460452188615409177765194772085462250479551554716216066401474210862608498980004995755974133226184543365641838676732727856723587905123912142526273829041973124756181737289297019392481886454117302833219095878325473031254340674965654827409025975554191327960058648086431527594110343072635568098539776169709755274222268887729328221449823665930708055744947420791627761570800582947838208336893553524277997192356594933231675240258519177901746191607549796469451602908133934847345004735817551877473992368800655735751146434526332516515639389755388367671487475397306982951613983152227153518553793870852554336704281254587707818277709993637429471415421557423281283937540917333387778562733541825607218792796412770386320085842251384083011125138354550324133196399215447462561334394212610260411716527790133677388399116287, 1388611167603464650700692816908330328729683668123378528781911137369461097401149325759476644700790654418908893530763518630828202658238685760102928163216651984214704830271696923575739732758467668367933815103292486670518721390276593973621443247747123878335332387896176548525560398393225042460452188615409177765194772085462250479551554716216066401474210862608498980004995755974133226184543365641838676732727856723587905123912142526273829041973124756181737289297019392481886454117302833219095878325473031254340674965654827409025975554191327960058648104274005884993173622353432427288091909021550903864223682987216994467302978756937396699266354478176374383473329631454613485546549865682134931926504674327699943380715497795340305748415129073354344872085143181766800711040280038078403949292880285677940385682253231269997266396938065169859238840963695965770368400092559906497293851208901188370970935908980249057778122624661245411521990943183853868023264648393082767995702326193196864862231225123033437469150682177130549070927517809077812762886922014076056248624469419288045792009040992556514541567, 1388611167603464650700692816908330328729683668123378528781911137369461097401149325759476644700790654418908893530763518630828202658238685760102928163216651984214704830271696923575739732758467668367933815103292486670518721390276593973621443247747123878335332387896176548525560398393225042460452188615409177765194772085462250479551554716216066401474210862608498980004995755974133226184543365641838676732727856723587905123912142526273829041973124756181737289297019392481886454117302833219095878325473031254340674965654827409025975554191327960058643835253748033138311770612738627295178729194495988431070497396458743607327815517117642388954818805252041988430408744396762064913120412782674303637871272337809515851954725316995439127019936365544375928289002631751643016838924516664691417358136602138056348472446926195255073082822230070780063766992012859080605371403558495391889724313991601760627053166397884794672685939479744080424064314131593449315785074085969421841826269554970481202404415693479172946738069758933696588988927921419585562944108982402101289293499257790651497684357880189800153087, 1388611176156409738645971716995663380543051879889927449836038314895269193477786848565358045223028965905393765658992945252762222778399789597180387929718349671671287065300147669231926754156083968665508043114760142884276971990936536051676701663776916788141425532626443299884667894058307225598801447873419798102573669224456744569395421797642053415443363967047511643298755734229918468894330891482427890714678354055890980614077526242072502628635162156121214901698935119634971895005685200872808458660186161013432382811067551086336063429847928738358591096350325625591733006728085194544309193384348429555204610543325088080898429535849272582526158628237042202654581855895282907587136741197225272016387781180050889048637212235044792885279136182496988962877470499289080444632201494704084224074732418490460685673576464351754465395047342031552347706880757086166445880059118352016035764970605385221518259165431121447992302398782686642988157960215357726566035306154904831311507302311010308403875931858730213890461153749981631538276260985067730736375827387321023020150189736841889850053872848735532220415, 4269019695575998441768626245182567592544353853431545625567741075767064225361043272435830832229556718674694217184660840120903026234126188288617561162922548924396435109540979837319656194484624193328288808293222468673393528682774641362852601516794531736906293358470593781824891528944967255167907649567701751280368680159376115200755168032966907492130008132006892040269907730397013879996067381076761313323225793801155783806617081370036831717152167782409179906678917862144401785810683523636257263405610892547913366986595352101162493752905952334446591, 4572693744764438064242444857739712024070167356818925004238711566211061048169108325428141278481810931151933035499406252558225436745230832805877550688308662278681896117784535375095648336782843515338776347339297327262412200552041992288941459956881253508378223213937172186706289156094564937258779039070422950292377521870233930081715087986714009539852158037205289183047655893266950843765850839685616659966983312471437558872226117138535707247684830252263170033662492149946688680475276138015302435257888359441908878667043650452623667932248309783068671, 4251177217285115611218908380853819276805042057801903670772483186994046746048217043094876513295870170061881544437977223715754373237784784150877991253181452899693312913221086243205515329152020290586324857084888046877418305954614036951272109292244604942955137437755839423948249979247468883404463992854687594895120715391830264466699017986260849190081585787689527956946625184423370239201133642382116331598514358477436970501596906296466180776822586534904555082969087965151565056828393986198776273619621467783641656159293440730927521675226317374619648, 4572675211096363842569976843814983255173285428988824459194347017695210421507344489799750583179261730821971470358802070386314052893967958585108846252435509845803100317628200283262907289424054214084454869513571614878923407679532786859372037894812003518545946032596010883535475983055501792185974141950717342763903423180465797211179627512635466530910109994689991080511857757437904811372241439308651899009409291523558415653662630387189009325990388637480693588877407759547863466781509890277657676078315050989105098227121795989900865708243762255233024, 2571115608690022680270527936679930759092526703602297112100914831163031467844459179734923146176234998382091460829269165674259691515088053796806004091287028016117011493872283918435431680938898438741365044032367186661457585884259768081722134530583429725245525638837343531522748347516570788538833670085472304759431235075616791684029302106808240680076248064377763781612405662673748998815093700509197231757953401543423671259697487812675721599169521652279559244936171567914868052033410153058466738257945038385471448738921261139836887474080781790646683088615182153508465725307226772227246629397215822153940197445946883324061968087115062103023654173338904019707610787113417492577473557669756444740281066542176017872832114081789002355078163525693666564001021889795718359696420864131231856868101931996985674119362171810718646172824761176696166947660910830951294553769286827534051972195026292412996701697940387158811828913707230105027580468676960449087563899262626528477271627985578468829380376358254298602986474371178497422757513508806962205875953465946682495503021348367779373002069135851520, 4554832732805481012020258979486234939433973633359182504399089128922192942194518260458796264245575182209158797612118453981165399897626554447369276342694413821099978121308306689148766424091450311342490918305237193082948184951372182447791545670262076724594790111881256525658834433358003420422530485237703186378655557774077853711199271165783799841228788722259211012382870525663908710938721536738721416662094286219353153493162044409116943507535651924129066689579313640123930893814024945661294004603763536267250686367962919660636646800928594139807744, 17583008801004605693504541280634451201694019418834215353047695468764037327681155614642461266004911591270141177687191832542700815686233378867643603854241900737184306300859779788585165383124966718777028440591265651413288683236013001729003667955480403519920707293260744584926567406069081809045632514281025230090436131793776872258787729367532720567162550259871339152066137124481541720359998789801038576011320588542899901463191748700758750528242164930179705576762129920921381790907979043404940433903580518637917978816372089535774850025299290095615, 4269019697446437292508833628299008402328781227832030672571552114364085397778402634323672919252907664271042970163808364884096109774811510793678942020964271360484955622148800033149868981632701612684107706987172164089957043158331286453707867221014800256733269329627525462264726167104168933330906559911692952258049554224132978447904473718736570974210648930424269382172456951236827882757098970244389229784965764738782016316135679269941454398535647012262904166604938591345819497567909486154763037131527029021488854443728689886153733290532942664171519, 17583006937843727135165669382545551182964806008234324174154209551108706048132530543484584697997743993350760778225065998389279078661165046977707807516961964399980994131202308455766202309553685181463261648174448427132122513031728397608583355580426936299275381938496113485324748850599705895708196529604965112244796846208799633240494980653087211652808387342748026187138136018248846857685124428071960933224102397697381743570991515553989167820048670300320265608221345378063692544952981789852370706340255967646423576389620771174294971717725315923968, 4269019697439159320326965117080656492563083066842145516746634561684719556640591897506988708797563886272613597584122965955056447971151256620507496959259828860733638421710637308652475157558195474865602575085639285897674694852978925966973021829169585204126938683825358412924493347500436631081245085552377811398214120722645277971621873381972569776310160151150847322846245103103951494135914583189061392211220151952974199675470103412186431056110672208733043505972130996887395508100812088885087840716171971677815265997297830755107666343813825167360000, 4572693710686892888110684330210827098281178127608086816024753477797516886328435482050758152146429834506059368103886924243374682921160721396265644627621894871657244466181469928441365784495247352578175889533352237227233906805046661828756808082771458619079187955104713733067589822961716575129567096082843404297675838520333457714530183508233470190949944135633327116233896436765703620588768368002363413746866977034173858632102957178961547711817728952827002041926678618830003893438281158697942429778202740832405985402142661047657674853997939169165311, 4554830567404973685045853205679226170791530634808540228329475542562210891641614666039027906721994865514793908974745894668668280469522919093662957543326347811195966155629212428559077184429277447147606519031054399700421590074261285202711800747117904868250405884723400424868483374093579683143387306922473441291359453731354086404434204723463035263450985331109616531520362439951145564907456663984110654059710301693024730941315183267422488659763326654003298139279728388060916383960290782663505809250681463387419164546789380629361351870225341342547967, 4572693746627598942800783729637800924088896570229524895417605052128716379448656950499299155049818098749852415898868378392378858482255901137767486484645942215019099429954192846428467299856414796876090114131714144486693366722246276893061880269256306975598868539291936817805890974650034313172116475055099010410223061794661000086657587035574063436399411128235828480818288580173535998267111877922631238232374100642769525885598728276183891708518179212740031549219297156920642213706426542447737686674013773950483074101327366730014394640191416912838655, 2579668553777967959170615269731744127304293252523351239278440639259108105367265061135445384487721483254219690255891099694379852618925131256572505788974484598352039944617940105456829297239196012969376511688580944912058245826337823340138164323493235818390255905588702639018413429699709137798091680705809683656570229569706635551110728093822209833180687077041057541590661447916458786340934289723179182255285704618913836643413286486262383636569461129891961160663324653355756434401063865638801451387704130093316861462598571227712544074859081742176798799507777596430092868439618174600317133785998054216978457073688929496927424834659986366287152190546519641253731698341510547705365225244968653692231266280714158669231493208238255331435692826362075477763481516316367646702329270111216742589977926109563714293631492659499813339620964621377383144184809469168422708651221502806562342616908599262067272810946651489810782749671375541351701876629131111404053284610407657648373990505613304090762569647039581757067399942585450831474118694572985505468738107455346797287006730334504423270451681165312, 2579668553777967959170615269731744127304293252523351239278440639259108105367265061135445384487721483254219690255891099694379852618925131256572505788974484598352039944617940105456829297239196012969376511688580944912058245826337823340138164323493235818390255905588702639018413429699709137798091680705809683656570229569706635551110728093822209833180687077041057541590661447916458786340934289723179182255285704618913836643413286486262383636569461129891961160663324653355756434401063865638801451387704130093316861462598571227712544074859081737907778541655922734578352174639625261420490078870564901031387698822828954333687605080349674830614227858151476720366673846920877118252465764616680020290241375853185397896753148341616860138727882857418279337213466358622166291180915557579281998906438042072353907988556750466185697504521885446303411461078119706139733707240116098679667433030298255379324690446683546053125601248340277614722649616210423631829746171264253781591735764121953477281333015382517169144649203090103512241586460467373042692437064152496015827125509336040179740158084966776832, 4269019695575998441768626245182567592544353853431545625567741075767064225361043272435830832229556718674694217184660840120903026234126188288617561162922548924396435109540979837319656194484624193328288808293222468673393528682774641362852601516794531736906293358470593781824891528944967255167907649567701751280368580798218207966679374333112515879762907060120308025075612416197366339634653544952046813945829363781642232662097492274538246595277323248256181990415325989913441974869661684452652589300046557169241070563014114477716939635870718037590016, 4269019697179231742403089716425231143788148745774818522999579108850225230290208439768266906821000386328707434023930147060782812126142179007241601898386882441043738406061968576602695726325833409918990721459465064744733683947537480012157114977554761896757987048033678079344749790224282979307621001291122780689809329996581233607093064920915084578689170601620917175277797462631492627715537764238585028055892196013893289098827719045885066036463162588130802781145567798369823865629948472195294976405457427862129344435744776543055773930981324371263488, 4269019696912026192297345804551453885247516263717606373427606103336365062802014245212860894389093108386371897884051929237469514477472847220804261775809493521602521189975137120055522471018965207153873735931757965399510324736743673570606362734094723536782704766439830696424773413344397025284335442670552609121569205130187396000357449822947989795534793344704148983577433288225804913035390394357495325704215057308518113026039347917327262796265522698151699316023860830293760217169900674238187911887888949413314632123622999532165968215129556648984576, 4572675212966802693310184226931424064957712803389309506198158056292231593924703851687592670202612676418320223337949595149507136434653281090170227110477232281891620830236020479093120076572131633440273768207521310295486922155089431950227303599032272038372922003752942563975310621214703470348973052294708543741584297245222660458328933198405130012990750793107368422414406978277718814133273028476279815471149262461184648163181228287093632007373867867334417848803428488749281178538735852796163449804231187462680585684255133774892105245870752584957952, 87328467080011960520136030230829431214190423189669910572874632945564236039793657873491929927509279033884231982127637323072905591795676316529338466120860834573432727716668000475678968622333414286280560584026108362120087148269360294419884624830231120854150561106465399913185518477052453009772213813007115267103089436210473064578394418651693988270706508051661350271102599521856959476557796492255167910108553231076083661535900595517298591573818357372590150581912854296334290543323191169422744723706210450748755484870573060433280797136950371876902409159174628367015631485416865223357120931595170646106690613424985368615797673756165493504833830471054385601384893048992289193885723814920978259041410637314669829352780453898997812348586537685906892958474767438088071110850364735983288454046838206547720423752433112349234494147604963934276756278922450360963622963801246539347188693155708939599264946417601717158429421079681636954369140881296119528182094826027037160405230305246026140440562320732865494362835348568519071752053913802904992306422594181191043570176289469824371062687719055425535, 1388611167636744592677133590838631235546078096962937084894962215881234669759424179933818595675585356020023620659667135076827945927188728965694669251802261702842940558812663657994635402102427264867146166185049170157731788513236360285209206899171364317673099287292014162344078326391921860293675337484117390295690409817520594814531491942213832887909888501147172181029485094410926164872130087532268984958338559047838111643329128455129076799119669648788505684603526902579516173349078832620416459734352843523705859108516642772779916866189990888273239509885661659136631199544693454911264838843688762729613990607681424194855523544411974683257639186717986580584576119813998338509021991574389911999520900806608899136493574928723735886778677999469807807797352564928995219816560676862178389470219593699867615983319746239867077844800798546709837951757194596445752152266369539126596281172352730652819300960485901718156710118962504869951244074446246845131132616694975029291105983893904164210724515645446611577383836931089089448655598354214861408241412123776940674791010557261406185206618132218533380095, 4251177217285115611218908380853819276805042057801903670772483186994046746048217043094876513295870170061881544437977223715754373237784784150877991253181452899693312913221086243205515329152020290586324857084888046877418305954614036951272109292244604942955137437755839423948249979247468883404463992854687594895120814752988171700774811686115240802448686859576111972140920498623015892581335067736154710198644683023054406874813955900108336907310969179965927020070867843104953600168957263739568101438793023558430140630506184296143245807554603157291008, 1388611176156409738645971716995663380543051879889927449836038314895269193477786848565358045223028965905393765658992945252762222778399789597180387929718349671671287065300147669231926754156083968665508043114760142884276971990936536051676701663776916788141425532626443299884667894058307225598801447873419798102573669224456744569395421797642053415443363967047511643298755734229918468894330891482427890714678354055890980614077526242072502628635162156121214901698935119634971895005685200872808458660186161013432382811067551086336063429847928738358591096349761479296462183406253460678178773483772545182629988882604007263976209979940066260959829161085788153075866482152789196896400729163548199908059260016648769434473372916341415707291280021460992488990929222047179580445053191286643689475801309213793727781157472939113657137822292698050177541648297690026985539076850402255351168144343141463572058689110460115570038776796542864227104953118881726756039821240635501157783824567158558367963016273194351825774956565092822108428246641754618926926485549280431853901053175222479518829761315480251924479, 1388611176156409738645971716995663380543051879889927449836038314895269193477786848565358045223028965905393765658992945252762222778399789597180387929718349671671287065300147669231926754156083968665508043114760142884276971990936536051676701663776916788141425532626443299884667894058307225598801447873419798102573669224456744569395421797642053415443363967047511643298755734229918468894330891482427890714678354055890980614077526242072502628635162156121214901698935119634971895005685200872808458660186161013432382811067551086336063429847928738358590792675714161295690449795024019974557032097643558288298321723152160288325819274248961792600600257818907263010530884265115067569430309841536001299391915625730572493977737180999469927936129879558337820350577096884007125287659480580808455883065442760542082827273163292389215574833302302046249669169138960028951211009843143396483281736375309633394050078931792511753969282540313093725734787413315784826480407262883332064083214540194465529991992245420198561991635419661990279434398253263574782854253623614632761580406279024289603341002564878836170752, 17583006937843727135165669382545551182964806008234324174154209551108706048132530543484584697997743993350760778225065998389279078661165046977707807516961964399980994131202308455766202309553685181463261648174448427132122513031728397608583355580426936299275381938496113485324748850599705895708196529604965112244896207366706867316288680507478824019909459229332041381433450217896387219098960552786460310620532417210932888090580611052574289694893204453318190019957122946967848559757574610969689011791855303556344191570362737339152893580288557318143, 1388611167603464650700692816908330328729683668123378528781911137369461097401149325759476644700790654418908893530763518630828202658238685760102928163216651984214704830271696923575739732758467668367933815103292486670518721390276593973621443247747123878335332387896176548525560398393225042460452188615409177765194772085462250479551554716216066401474210862608498980004995755974133226184543365641838676732727856723587905123912142526273829041973124756181737289297019392481886454117302833219095878325473031254340674965654827409025975554191327960058648086430965318253922989521119481114455534236553790334741269879645737654073863734160737265468114675422103869974846721620477819286358197566825181629124453790709209164867946403238644642349088385834962253146087519798520435144879130701642689467428846742999303609884682034679021332801477539663468230984867546675500492118950325656356423331977862609817134752185574322629632564664167450663265447773975565647383588444446858812327866461266947383181238280014077501825112918851517126218293206782603095539831540657216803450930832130091187805559771123448545279, 2579668553777967959170615269731744127304293252523351239278440639259108105367265061135445384487721483254219690255891099694379852618925131256572505788974484598352039944617940105456829297239196012969376511688580944912058245826337823340138164323493235818390255905588702639018413429699709137798091680705809683656570229569706635551110728093822209833180687077041057541590661447916458786340934289723179182255285704618913836643413286486262383636569461129891961160663324653355756434401063865638801451387704130093316861462598571227712544074859081737925361548593766461713517844022170812603454884878799225205541908373937660381820135623834259528611971851502237498591739845310156196913630811594387827807203340253166392027955456797383062448281568038881540985387914785754288804212643955187865354486864978371629289927052863951510446355121591342011607990683084818384629914606822965995956113537777079399234149676015587434559051466236664833821610168996883942450278588475186669682316375174527766976226219835835355090534373368099188264452658259586409607278442830687237099377266439422628355575660853329919, 1388611176156409738645971716995663380543051879889927449836038314895269193477786848565358045223028965905393765658992945252762222778399789597180387929718349671671287065300147669231926754156083968665508043114760142884276971990936536051676701663776916788141425532626443299884667894058307225598801447873419798102573669224456744569395421797642053415443363967047511643298755734229918468894330891482427890714678354055890980614077526242072502628635162156121214901698935119634971895005685200872808458660186161013432382811067551086336063429847928738358591096349761479296462183406253460678178773483772545182629988882604007263976209979940066260959829161085788153075866482152789196896400729163548199908059260016648769434473372916341415707291280021460992488990929222047179580445053191286643689475801309213793727781157472939113657137822292698050177541648297690026985539076850402255351168144343141463572058689110460115570038776796542864227104953118881726756039821240635501157783824567158558367963016273194351825779030637045491080600783533131437683248588486067763726402325456121188281429287980096525697023, 1388611176156409738645971716995663380543051879889927449836038314895269193477786848565358045223028965905393765658992945252762222778399789597180387929718349671671287065300147669231926754156083968665508043114760142884276971990936536051676701663776916788141425532626443299884667894058307225598801447873419798102573669224456744569395421797642053415443363967047511643298755734229918468894330891482427890714678354055890980614077526242072502628635162156121214901698935119634971895005685200872808458660186161013432382811067551086336063429847928738358590792675714161295690449795024019974557032097643558288298321723152160288325819274248961792600600257818907263010530884265115067569430309841536001299391915625730572493977737180999469927936129879558337820350577096884007125287659480580808455883065442760542082827273163292389215574833302302046249669169138960028951211109204301303717357530075164025006417180003679095769163577854512741266096201249440499325857803692902845615227734129289964115113867089954351559911973083486890211417876166479577143850462124737343306378102141160621811494646264729406799871]
def dec (l : List (List ℕ)) : List (List ℕ) := l.map (fun s => s.map (fun i => ELEM.getD i 0))
def F8 : List (List ℕ) := dec [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 6], [0, 1, 2, 3, 4, 5, 7], [0, 1, 2, 3, 5, 7], [3, 0, 1, 2, 4, 5, 8], [0, 1, 2, 4, 5, 8], [0, 1, 3, 2, 4, 5, 9], [0, 1, 3, 4, 5, 9], [0, 1, 2, 3, 4, 5, 10], [0, 2, 3, 4, 5, 10], [0, 1, 2, 3, 4, 5, 11], [1, 2, 3, 4, 5, 11], [0, 1, 2, 3, 4, 5, 12], [0, 1, 2, 3, 13, 4, 5], [3, 0, 1, 2, 4, 5, 14], [15, 3, 0, 1, 2, 4, 5], [3, 0, 1, 2, 4, 16, 5], [17, 3, 0, 1, 2, 4, 5], [0, 1, 3, 2, 4, 5, 18], [0, 1, 3, 4, 5, 18], [0, 1, 3, 2, 4, 18], [0, 1, 3, 4, 18], [0, 1, 3, 19, 2, 4, 5], [0, 1, 3, 2, 4, 20, 5], [0, 1, 3, 21, 2, 4, 5], [3, 0, 1, 2, 22, 4, 5], [23, 3, 0, 1, 2, 4, 5], [0, 1, 2, 3, 4, 5, 24], [0, 25, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 26, 5], [0, 27, 1, 2, 3, 4, 5], [3, 0, 1, 28, 2, 4, 5], [29, 3, 0, 1, 2, 4, 5], [0, 3, 1, 2, 30, 4, 5], [0, 3, 31, 1, 2, 4, 5], [0, 1, 2, 3, 4, 5, 32], [33, 0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 34, 5], [35, 0, 1, 2, 3, 4, 5], [3, 0, 36, 1, 2, 4, 5], [37, 3, 0, 1, 2, 4, 5], [0, 1, 3, 2, 38, 4, 5], [39, 0, 1, 3, 2, 4, 5], [0, 1, 40, 2, 3, 4, 5], [1, 40, 2, 3, 4, 5], [0, 40, 2, 3, 4, 5], [40, 2, 3, 4, 5], [41, 0, 1, 2, 3, 4, 5]]
def F7 : List (List ℕ) := dec [[41, 0, 1, 3, 4, 18], [40, 3, 2, 4, 5, 9], [40, 3, 4, 5, 9], [40, 2, 3, 4, 5, 42], [2, 3, 4, 5, 42], [40, 3, 2, 4, 5, 18], [40, 3, 4, 5, 18], [40, 3, 2, 4, 18], [40, 3, 4, 18], [40, 3, 19, 2, 4, 5], [40, 3, 2, 4, 20, 5], [40, 3, 21, 2, 4, 5], [40, 2, 3, 4, 5, 43], [44, 40, 2, 3, 4, 5], [40, 2, 3, 4, 45, 5], [46, 40, 2, 3, 4, 5], [46, 40, 2, 3, 5], [3, 40, 47, 2, 4, 5], [48, 3, 40, 2, 4, 5], [3, 40, 2, 49, 4, 5], [3, 50, 40, 2, 4, 5], [0, 40, 3, 4, 5, 9], [0, 2, 3, 4, 5, 42], [0, 40, 3, 4, 5, 18], [0, 40, 3, 2, 4, 18], [0, 40, 3, 4, 18], [0, 46, 40, 2, 3, 5], [40, 3, 2, 38, 4, 5], [39, 40, 3, 2, 4, 5], [1, 40, 3, 4, 5, 9], [1, 2, 3, 4, 5, 42], [1, 40, 3, 4, 5, 18], [1, 40, 3, 2, 4, 18], [1, 40, 3, 4, 18], [1, 46, 40, 2, 3, 5], [40, 3, 2, 30, 4, 5], [31, 40, 3, 2, 4, 5], [0, 1, 40, 3, 4, 18], [0, 1, 46, 2, 3, 5], [41, 40, 2, 3, 4, 5], [39, 3, 40, 2, 4, 5], [0, 1, 3, 2, 4, 51], [0, 3, 52, 2, 4, 5], [3, 40, 2, 38, 4, 5], [37, 3, 40, 2, 4, 5], [3, 0, 1, 2, 4, 53], [3, 0, 1, 54, 4, 5], [3, 0, 55, 2, 4, 5], [3, 36, 40, 2, 4, 5], [35, 40, 2, 3, 4, 5], [0, 56, 2, 3, 4, 5], [40, 2, 3, 4, 34, 5], [33, 40, 2, 3, 4, 5], [0, 1, 3, 57, 4, 5], [0, 58, 2, 3, 4, 5], [40, 2, 3, 4, 5, 32], [0, 3, 1, 2, 4, 59], [3, 31, 40, 2, 4, 5], [3, 1, 60, 2, 4, 5], [3, 40, 2, 30, 4, 5], [29, 3, 40, 2, 4, 5], [3, 0, 1, 2, 4, 61], [3, 0, 1, 62, 4, 5], [3, 63, 1, 2, 4, 5], [3, 28, 40, 2, 4, 5], [0, 27, 1, 3, 4, 18], [27, 40, 2, 3, 4, 5], [1, 64, 2, 3, 4, 5], [0, 1, 3, 4, 26, 18], [40, 2, 3, 4, 26, 5], [0, 25, 1, 3, 4, 18], [0, 1, 3, 65, 4, 5], [25, 40, 2, 3, 4, 5], [1, 66, 2, 3, 4, 5], [0, 1, 3, 4, 24, 18], [40, 2, 3, 4, 5, 24], [23, 3, 40, 2, 4, 5], [3, 0, 1, 2, 4, 67], [3, 40, 2, 22, 4, 5], [0, 1, 3, 2, 4, 68], [0, 3, 2, 69, 4, 5], [1, 3, 2, 70, 4, 5], [3, 40, 21, 2, 4, 5], [3, 40, 2, 4, 20, 5], [3, 40, 19, 2, 4, 5], [0, 1, 3, 4, 18, 71], [0, 1, 3, 4, 71], [0, 3, 1, 4, 18, 10], [0, 1, 3, 4, 18, 72], [0, 1, 3, 73, 4, 18], [3, 0, 1, 4, 18, 74], [75, 3, 0, 1, 4, 18], [75, 0, 1, 4, 18], [0, 3, 1, 4, 18, 76], [0, 3, 77, 1, 4, 18], [0, 3, 1, 4, 26, 18], [0, 3, 27, 1, 4, 18], [3, 0, 1, 28, 4, 18], [29, 3, 0, 1, 4, 18], [0, 1, 3, 4, 18, 78], [79, 0, 1, 3, 4, 18], [0, 1, 3, 4, 34, 18], [35, 0, 1, 3, 4, 18], [3, 0, 36, 1, 4, 18], [37, 3, 0, 1, 4, 18], [3, 0, 1, 40, 4, 18], [3, 1, 40, 4, 18], [3, 0, 40, 4, 18], [3, 40, 4, 18], [3, 41, 0, 1, 4, 18], [0, 1, 3, 2, 4, 71], [0, 1, 3, 4, 20, 18], [0, 1, 3, 21, 4, 18], [75, 0, 1, 2, 4, 18], [3, 0, 1, 22, 4, 18], [23, 3, 0, 1, 4, 18], [0, 3, 1, 30, 4, 18], [0, 3, 31, 1, 4, 18], [0, 1, 3, 38, 4, 18], [39, 0, 1, 3, 4, 18], [3, 1, 40, 2, 4, 18], [3, 0, 40, 2, 4, 18], [3, 40, 2, 4, 18], [0, 1, 3, 4, 5, 71], [75, 0, 1, 4, 5, 18], [0, 3, 1, 4, 24, 18], [0, 3, 25, 1, 4, 18], [0, 1, 3, 4, 32, 18], [33, 0, 1, 3, 4, 18], [3, 1, 40, 4, 5, 18], [3, 0, 40, 4, 5, 18], [3, 40, 4, 5, 18], [0, 1, 3, 19, 4, 18], [75, 0, 1, 2, 4, 5], [3, 40, 2, 4, 5, 18], [17, 3, 0, 1, 4, 18], [17, 3, 40, 2, 4, 5], [3, 0, 1, 2, 4, 80], [3, 0, 1, 4, 16, 18], [3, 0, 1, 81, 4, 5], [3, 0, 82, 2, 4, 5], [3, 83, 1, 2, 4, 5], [3, 40, 2, 4, 16, 5], [15, 3, 0, 1, 4, 18], [15, 3, 40, 2, 4, 5], [3, 0, 1, 84, 4, 5], [3, 0, 1, 4, 18, 14], [3, 40, 2, 4, 5, 14], [0, 1, 3, 13, 4, 18], [0, 1, 3, 4, 85, 5], [0, 2, 3, 4, 86, 5], [1, 2, 3, 4, 87, 5], [40, 2, 3, 13, 4, 5], [0, 1, 3, 4, 18, 12], [40, 2, 3, 4, 5, 12], [1, 3, 4, 5, 18, 11], [1, 3, 2, 4, 18, 11], [1, 3, 4, 18, 11], [1, 2, 3, 4, 5, 88], [2, 3, 4, 5, 89, 11], [0, 1, 3, 4, 18, 11], [0, 2, 3, 4, 5, 89], [40, 2, 3, 4, 5, 11], [2, 3, 4, 5, 10, 11], [0, 3, 4, 5, 18, 10], [0, 3, 2, 4, 18, 10], [0, 3, 4, 18, 10], [0, 2, 3, 4, 5, 90], [2, 3, 4, 5, 91, 10], [0, 1, 3, 4, 18, 10], [1, 2, 3, 4, 5, 91], [40, 2, 3, 4, 5, 10], [0, 3, 4, 5, 9, 10], [1, 3, 4, 5, 9, 11], [0, 1, 3, 4, 5, 92], [0, 1, 3, 4, 93, 9], [3, 1, 40, 4, 5, 9], [3, 0, 40, 4, 5, 9], [3, 40, 4, 5, 9], [0, 1, 3, 2, 4, 93], [0, 1, 3, 4, 18, 9], [3, 40, 2, 4, 5, 9], [0, 1, 4, 5, 9, 8], [0, 2, 4, 5, 10, 8], [1, 2, 4, 5, 11, 8], [0, 1, 4, 5, 18, 8], [0, 1, 2, 4, 18, 8], [0, 1, 4, 18, 8], [1, 40, 2, 4, 5, 8], [0, 40, 2, 4, 5, 8], [40, 2, 4, 5, 8], [3, 0, 1, 4, 18, 8], [3, 40, 2, 4, 5, 8], [0, 1, 2, 5, 7, 8], [0, 1, 3, 5, 7, 9], [0, 2, 3, 5, 7, 10], [1, 2, 3, 5, 7, 11], [0, 1, 3, 5, 18, 7], [0, 1, 3, 2, 18, 7], [0, 1, 3, 18, 7], [1, 40, 2, 3, 5, 7], [0, 40, 2, 3, 5, 7], [40, 2, 3, 5, 7], [0, 1, 3, 4, 18, 7], [40, 2, 3, 4, 5, 7], [0, 1, 2, 3, 6, 7], [0, 1, 2, 4, 6, 8], [0, 1, 3, 4, 6, 9], [0, 2, 3, 4, 6, 10], [1, 2, 3, 4, 6, 11], [0, 1, 3, 2, 4, 94], [0, 1, 3, 4, 95, 6], [1, 40, 2, 3, 4, 6], [0, 40, 2, 3, 4, 6], [40, 2, 3, 4, 6], [0, 1, 3, 4, 5, 95], [0, 1, 3, 4, 18, 6], [40, 2, 3, 4, 5, 6]]
def F6 : List (List ℕ) := dec [[40, 3, 4, 5, 95], [0, 1, 3, 4, 96], [3, 40, 4, 5, 95], [40, 3, 2, 4, 94], [40, 3, 4, 95, 6], [3, 40, 4, 95, 6], [3, 40, 2, 4, 94], [40, 2, 3, 6, 7], [40, 2, 3, 5, 97], [40, 2, 4, 6, 8], [40, 2, 5, 7, 8], [0, 1, 18, 7, 8], [0, 1, 4, 18, 98], [0, 1, 3, 4, 99], [3, 40, 2, 4, 93], [3, 40, 4, 6, 9], [3, 40, 5, 7, 9], [3, 40, 4, 93, 9], [3, 40, 4, 5, 92], [2, 3, 4, 5, 100], [1, 3, 4, 18, 91], [0, 3, 4, 18, 90], [0, 3, 18, 7, 10], [0, 4, 18, 10, 8], [3, 0, 4, 18, 90], [3, 4, 18, 91, 10], [2, 3, 4, 5, 101], [0, 3, 4, 18, 89], [1, 3, 4, 18, 88], [1, 3, 18, 7, 11], [1, 4, 18, 11, 8], [3, 4, 18, 10, 11], [3, 1, 4, 18, 88], [3, 4, 18, 89, 11], [40, 3, 4, 85, 5], [2, 3, 4, 102, 5], [3, 40, 4, 85, 5], [0, 3, 4, 86, 18], [1, 3, 4, 87, 18], [3, 40, 84, 4, 5], [3, 103, 2, 4, 5], [3, 104, 2, 4, 5], [3, 105, 2, 4, 5], [3, 0, 1, 4, 106], [3, 40, 81, 4, 5], [3, 0, 1, 4, 107], [3, 0, 82, 4, 18], [3, 83, 1, 4, 18], [3, 0, 1, 4, 108], [3, 40, 2, 4, 80], [75, 0, 1, 4, 18], [3, 40, 4, 18, 6], [3, 40, 5, 18, 7], [3, 40, 4, 18, 12], [3, 40, 13, 4, 18], [3, 33, 40, 4, 18], [33, 3, 40, 4, 18], [0, 3, 58, 4, 18], [3, 40, 4, 32, 18], [3, 25, 40, 4, 18], [3, 1, 66, 4, 18], [3, 40, 4, 5, 71], [3, 40, 2, 18, 7], [3, 40, 4, 18, 9], [3, 39, 40, 4, 18], [3, 40, 2, 4, 71], [3, 40, 4, 18, 7], [3, 40, 18, 7], [3, 0, 40, 18, 7], [3, 0, 4, 18, 42], [3, 40, 4, 18, 11], [3, 0, 40, 4, 18, 109], [3, 0, 110, 40, 4, 18], [3, 0, 46, 40, 18], [3, 79, 40, 4, 18], [3, 35, 40, 4, 18], [3, 1, 40, 18, 7], [3, 1, 4, 18, 42], [3, 1, 40, 4, 18, 109], [3, 1, 110, 40, 4, 18], [3, 1, 46, 40, 18], [3, 0, 1, 110, 4, 18], [3, 0, 1, 46, 18], [3, 41, 40, 4, 18], [35, 3, 40, 4, 18], [0, 3, 56, 4, 18], [3, 40, 4, 34, 18], [79, 3, 40, 4, 18], [0, 3, 111, 4, 18], [112, 0, 1, 4, 18], [0, 3, 1, 4, 18, 109], [3, 1, 40, 4, 18, 78], [3, 40, 4, 18, 78], [3, 27, 40, 4, 18], [3, 1, 64, 4, 18], [3, 77, 40, 4, 18], [3, 1, 113, 4, 18], [114, 0, 1, 4, 18], [3, 0, 1, 4, 18, 109], [3, 0, 40, 4, 18, 76], [3, 40, 4, 18, 76], [75, 0, 1, 18, 7], [75, 0, 4, 18, 10], [75, 1, 4, 18, 11], [0, 1, 4, 18, 115], [75, 0, 1, 73, 4], [0, 3, 4, 116, 18], [1, 3, 4, 117, 18], [3, 40, 73, 4, 18], [118, 0, 1, 4, 18], [0, 3, 119, 4, 18], [120, 1, 3, 4, 18], [3, 40, 4, 18, 72], [3, 1, 4, 18, 91], [3, 40, 4, 18, 10], [0, 1, 3, 71, 7], [0, 1, 4, 71, 8], [0, 3, 4, 71, 10], [1, 3, 4, 71, 11], [0, 1, 4, 71, 121], [3, 1, 40, 4, 71], [3, 0, 40, 4, 71], [3, 40, 4, 71], [0, 1, 4, 18, 121], [75, 0, 1, 4, 71], [3, 40, 4, 18, 71], [3, 40, 19, 4, 18], [3, 40, 4, 20, 18], [3, 40, 21, 4, 18], [1, 3, 70, 4, 18], [0, 3, 69, 4, 18], [3, 40, 2, 4, 68], [3, 0, 1, 4, 18], [3, 40, 2, 4, 67], [3, 40, 4, 24, 18], [1, 66, 3, 4, 18], [40, 3, 65, 4, 5], [3, 40, 65, 4, 5], [25, 3, 40, 4, 18], [1, 3, 66, 4, 18], [3, 40, 4, 26, 18], [1, 64, 3, 4, 18], [27, 3, 40, 4, 18], [1, 3, 64, 4, 18], [3, 63, 1, 4, 18], [3, 0, 1, 4, 122], [3, 40, 2, 4, 61], [3, 40, 62, 4, 5], [3, 40, 30, 4, 18], [3, 1, 60, 4, 18], [3, 31, 40, 4, 18], [0, 3, 1, 4, 18], [3, 40, 2, 4, 59], [0, 58, 3, 4, 18], [3, 40, 57, 4, 5], [40, 3, 57, 4, 5], [0, 56, 3, 4, 18], [40, 2, 3, 4, 5], [3, 0, 55, 4, 18], [3, 0, 1, 4, 123], [3, 40, 2, 4, 53], [3, 40, 54, 4, 5], [3, 40, 38, 4, 18], [0, 3, 52, 4, 18], [3, 40, 2, 4, 5], [0, 1, 3, 4, 18], [39, 3, 40, 4, 18], [3, 40, 2, 4, 51], [0, 1, 46, 3, 18], [46, 40, 2, 3, 5], [75, 0, 1, 40, 4, 18], [0, 1, 3, 4, 18, 109], [0, 1, 3, 110, 4, 18], [0, 1, 3, 46, 18], [0, 40, 3, 4, 18, 76], [1, 40, 3, 4, 18, 78], [41, 40, 3, 4, 18], [40, 3, 2, 4, 59], [1, 46, 40, 3, 18], [1, 40, 3, 4, 71], [1, 40, 3, 18, 7], [1, 40, 4, 18, 8], [40, 3, 4, 18, 10], [75, 1, 40, 4, 18], [1, 3, 40, 4, 18, 109], [1, 3, 110, 40, 4, 18], [1, 3, 46, 40, 18], [40, 3, 4, 18, 76], [77, 40, 3, 4, 18], [40, 3, 4, 26, 18], [27, 40, 3, 4, 18], [3, 28, 40, 4, 18], [29, 3, 40, 4, 18], [40, 3, 30, 4, 18], [31, 40, 3, 4, 18], [40, 3, 4, 24, 18], [25, 40, 3, 4, 18], [1, 3, 4, 18, 42], [40, 3, 2, 4, 51], [0, 46, 40, 3, 18], [0, 40, 3, 4, 71], [0, 40, 3, 18, 7], [0, 40, 4, 18, 8], [40, 3, 4, 18, 11], [75, 0, 40, 4, 18], [0, 3, 40, 4, 18, 109], [0, 3, 110, 40, 4, 18], [0, 3, 46, 40, 18], [40, 3, 4, 18, 78], [79, 40, 3, 4, 18], [40, 3, 4, 34, 18], [35, 40, 3, 4, 18], [3, 36, 40, 4, 18], [37, 3, 40, 4, 18], [40, 3, 38, 4, 18], [39, 40, 3, 4, 18], [40, 3, 4, 32, 18], [33, 40, 3, 4, 18], [0, 3, 4, 18, 42], [3, 40, 2, 4, 124], [3, 40, 2, 125, 5], [3, 40, 2, 4, 126], [3, 40, 127, 4, 5], [3, 128, 40, 2, 4], [3, 129, 40, 2, 5], [3, 130, 40, 4, 5], [46, 40, 2, 3, 6], [46, 40, 2, 5, 8], [46, 40, 3, 5, 9], [40, 2, 3, 5, 131], [46, 40, 3, 2, 5, 18], [46, 40, 3, 5, 18], [46, 40, 3, 2, 18], [46, 40, 3, 18], [48, 3, 46, 2, 5], [46, 40, 3, 4, 18], [40, 3, 4, 45, 18], [44, 40, 3, 4, 18], [40, 3, 132, 4, 5], [40, 2, 3, 133, 5], [40, 3, 2, 4, 5, 109], [40, 3, 2, 4, 43, 18], [40, 3, 4, 43, 18], [40, 3, 2, 4, 68], [3, 2, 134, 4, 5], [40, 3, 4, 18, 71], [40, 3, 4, 71], [40, 3, 4, 18, 7], [40, 3, 18, 7], [3, 40, 4, 18, 8], [40, 4, 18, 8], [3, 40, 4, 18, 42], [40, 3, 4, 18, 72], [40, 3, 73, 4, 18], [3, 40, 4, 18, 74], [75, 3, 40, 4, 18], [75, 40, 4, 18], [3, 40, 4, 16, 18], [17, 3, 40, 4, 18], [3, 40, 4, 18, 109], [3, 110, 40, 4, 18], [3, 40, 4, 45, 18], [3, 46, 40, 4, 18], [3, 46, 40, 18], [3, 40, 47, 4, 18], [48, 3, 40, 4, 18], [40, 3, 2, 4, 71], [40, 3, 2, 18, 7], [40, 2, 4, 18, 8], [40, 3, 4, 20, 18], [40, 3, 21, 4, 18], [75, 40, 2, 4, 18], [3, 40, 22, 4, 18], [23, 3, 40, 4, 18], [3, 40, 2, 4, 18, 109], [3, 110, 40, 2, 4, 18], [3, 46, 40, 2, 18], [3, 40, 49, 4, 18], [3, 50, 40, 4, 18], [40, 3, 4, 5, 71], [40, 3, 4, 18, 6], [40, 3, 5, 18, 7], [40, 4, 5, 18, 8], [40, 3, 4, 18, 12], [40, 3, 13, 4, 18], [75, 40, 4, 5, 18], [3, 40, 4, 18, 14], [15, 3, 40, 4, 18], [3, 40, 4, 5, 18, 109], [3, 110, 40, 4, 5, 18], [3, 40, 4, 43, 18], [3, 44, 40, 4, 18], [3, 46, 40, 5, 18], [40, 3, 19, 4, 18], [75, 40, 2, 4, 5], [3, 40, 2, 4, 5, 109], [3, 110, 40, 2, 4, 5], [3, 40, 2, 4, 43, 18], [3, 46, 40, 2, 5, 18], [3, 40, 49, 4, 5, 18], [2, 3, 4, 6, 42], [2, 3, 5, 7, 42], [2, 4, 5, 42, 8], [2, 3, 5, 42, 135], [3, 4, 5, 18, 42], [3, 2, 4, 18, 42], [3, 4, 18, 42], [40, 2, 3, 5, 135], [40, 3, 4, 18, 42], [46, 2, 3, 5, 42], [40, 3, 4, 6, 9], [40, 3, 5, 7, 9], [40, 4, 5, 9, 8], [3, 4, 5, 9, 42], [40, 3, 4, 5, 92], [40, 3, 4, 93, 9], [3, 46, 40, 5, 9], [40, 3, 2, 4, 93], [40, 3, 4, 18, 9], [41, 3, 40, 4, 18]]
def F5 : List (List ℕ) := dec [[40, 3, 4, 99], [40, 3, 4, 18, 71, 42], [40, 3, 4, 18, 136], [40, 3, 4, 18, 137], [40, 3, 18, 135], [3, 4, 18, 42, 136], [3, 4, 18, 137, 42], [3, 18, 42, 135], [3, 40, 2, 4, 5, 138], [3, 46, 110, 2, 5], [3, 40, 133, 18], [3, 40, 4, 5, 18, 138], [3, 46, 110, 5, 18], [75, 110, 40, 4, 5], [3, 40, 2, 4, 18, 138], [3, 46, 110, 2, 18], [75, 110, 40, 2, 4], [75, 40, 49, 4, 18], [3, 139, 40, 4], [3, 40, 18, 131], [3, 46, 40, 18, 140], [3, 141, 46, 40, 18], [3, 40, 4, 18, 140], [3, 40, 4, 142, 18], [3, 110, 40, 4, 18, 138], [3, 40, 4, 18, 138], [3, 46, 110, 4, 18], [3, 46, 110, 40, 18], [3, 46, 110, 18], [3, 40, 4, 18, 143], [3, 40, 144, 18, 109], [3, 40, 144, 18], [3, 46, 40, 18, 109], [145, 40, 4, 18, 109], [145, 40, 4, 18], [48, 3, 4, 18, 109], [75, 4, 18, 42], [75, 40, 4, 18, 109], [75, 110, 40, 4, 18], [75, 110, 40, 4], [75, 40, 146, 4, 18], [147, 75, 40, 4, 18], [75, 3, 110, 40, 4], [75, 48, 40, 4, 18], [3, 40, 146, 4, 18], [3, 148, 40, 4, 18], [3, 40, 4, 109, 74], [3, 40, 4, 18, 136], [3, 40, 4, 18, 137], [3, 40, 18, 135], [3, 4, 18, 109, 42], [3, 110, 4, 18, 42], [3, 46, 18, 42], [75, 40, 4, 18, 42], [4, 18, 42, 8], [40, 4, 18, 109, 8], [110, 40, 4, 18, 8], [40, 3, 71, 7], [75, 40, 4, 43, 18], [40, 3, 133, 18], [40, 3, 4, 142, 18], [75, 40, 4, 45, 18], [3, 4, 45, 18, 109], [46, 40, 3, 73, 18], [75, 46, 40, 4, 18], [46, 3, 110, 4, 18], [40, 3, 4, 18, 140], [46, 40, 3, 18, 71], [46, 40, 3, 71], [46, 3, 18, 42], [3, 46, 40, 18, 74], [75, 3, 46, 40, 18], [75, 46, 40, 18], [46, 3, 40, 18, 109], [46, 3, 110, 40, 18], [46, 3, 110, 18], [48, 3, 46, 18], [46, 40, 3, 18, 140], [141, 46, 40, 3, 18], [75, 46, 40, 2, 18], [46, 3, 110, 2, 18], [75, 46, 40, 5, 18], [46, 3, 110, 5, 18], [75, 46, 40, 2, 5], [46, 3, 110, 2, 5], [40, 3, 18, 131], [46, 40, 18, 8], [3, 40, 4, 149], [3, 129, 40, 18], [3, 40, 150, 4], [3, 40, 4, 151], [3, 40, 125, 18], [0, 3, 40, 4, 18, 138], [0, 3, 46, 110, 18], [0, 46, 3, 110, 18], [46, 40, 3, 18, 78], [1, 3, 40, 4, 18, 138], [1, 3, 46, 110, 18], [1, 46, 3, 110, 18], [46, 40, 3, 18, 76], [40, 3, 4, 18, 109], [0, 1, 3, 4, 18, 138], [46, 40, 3, 18], [46, 3, 40, 18], [3, 40, 4, 123], [3, 40, 4, 122], [3, 134, 4, 18], [3, 40, 4, 18, 71, 42], [3, 40, 4, 18, 152], [3, 40, 4, 18, 153], [3, 40, 4, 109, 71], [3, 110, 40, 4, 71], [3, 46, 40, 18, 71], [75, 40, 4, 71], [40, 4, 18, 121], [3, 4, 71, 42], [3, 40, 4, 71, 152], [3, 40, 4, 153, 71], [3, 46, 40, 71], [40, 4, 71, 121], [40, 4, 71, 8], [3, 154, 4, 18], [3, 155, 4, 18], [3, 156, 4, 18], [118, 40, 4, 18], [3, 40, 73, 4, 109], [3, 46, 40, 73, 18], [3, 4, 157, 18], [75, 40, 73, 4], [40, 4, 18, 115], [114, 40, 4, 18], [3, 40, 4, 18, 109], [112, 40, 4, 18], [3, 46, 40, 18], [75, 0, 1, 46, 18], [3, 0, 1, 4, 18, 138], [3, 110, 40, 4, 18], [75, 0, 1, 110, 4], [3, 46, 40, 18, 76], [75, 1, 46, 40, 18], [3, 1, 40, 4, 18, 138], [3, 1, 46, 110, 18], [75, 1, 110, 40, 4], [3, 46, 40, 18, 78], [75, 0, 46, 40, 18], [3, 0, 40, 4, 18, 138], [3, 0, 46, 110, 18], [75, 0, 110, 40, 4], [3, 40, 71, 7], [3, 18, 7, 42], [3, 40, 18, 97], [3, 40, 18, 109, 7], [3, 110, 40, 18, 7], [75, 40, 18, 7], [75, 40, 4, 18], [3, 40, 4, 108], [3, 40, 4, 107], [3, 40, 4, 106], [3, 105, 4, 18], [3, 104, 4, 18], [3, 103, 4, 18], [3, 40, 4, 18], [3, 4, 102, 18], [40, 3, 4, 18], [3, 4, 18, 101], [3, 4, 18, 100], [3, 40, 4, 99], [40, 4, 18, 98], [40, 18, 7, 8], [40, 3, 18, 97], [3, 40, 4, 96], [40, 3, 4, 96]]
def F4 : List (List ℕ) := dec [[3, 18, 109, 97], [75, 40, 18, 97], [3, 0, 46, 18, 138], [3, 1, 46, 18, 138], [75, 110, 40, 4], [3, 46, 71, 152], [40, 4, 121, 152], [40, 4, 109, 121], [75, 40, 4, 153], [3, 46, 18, 152], [75, 0, 1, 4, 138], [114, 46, 40, 18], [1, 46, 3, 18, 138], [75, 1, 46, 110], [1, 3, 46, 18, 138], [75, 1, 40, 4, 138], [112, 46, 40, 18], [0, 46, 3, 18, 138], [75, 0, 46, 110], [0, 3, 46, 18, 138], [75, 0, 40, 4, 138], [46, 40, 18, 98], [46, 3, 2, 5, 138], [46, 3, 110, 18], [75, 46, 40, 18], [46, 3, 5, 18, 138], [46, 3, 2, 18, 138], [46, 3, 110, 140], [46, 3, 110, 18, 138], [46, 3, 18, 138], [46, 3, 40, 18, 138], [46, 40, 18, 115], [46, 3, 18, 137], [46, 40, 71, 121], [46, 3, 71, 152], [46, 3, 18, 71, 42], [46, 40, 18, 121], [75, 46, 40, 71], [46, 3, 18, 152], [46, 3, 110, 71], [46, 3, 4, 18, 138], [75, 46, 40, 73], [40, 3, 4, 18, 158], [40, 4, 109, 98], [75, 46, 18, 42], [3, 40, 18, 71, 135], [3, 40, 4, 71, 137], [3, 40, 4, 18, 159], [3, 46, 148, 18], [75, 48, 46, 18], [147, 75, 46, 18], [75, 160, 40, 18], [75, 110, 40, 7], [75, 110, 4, 42], [110, 40, 4, 115], [75, 110, 146, 4], [145, 46, 40, 18], [75, 40, 144, 18], [145, 40, 144, 18], [3, 46, 110, 71], [46, 110, 18, 8], [75, 46, 110, 18], [75, 3, 46, 110], [75, 46, 110], [75, 46, 110, 40], [75, 46, 110, 4], [3, 40, 4, 161, 138], [3, 4, 18, 162, 138], [3, 46, 4, 18, 138], [3, 46, 40, 18, 138], [3, 46, 18, 138], [75, 40, 4, 18, 138], [75, 3, 40, 4, 138], [75, 40, 4, 138], [3, 46, 110, 18, 138], [75, 110, 40, 4, 138], [3, 40, 4, 18, 158], [75, 40, 4, 142], [75, 141, 46, 40], [3, 46, 110, 140], [163, 46, 40, 18], [3, 110, 18, 131], [75, 40, 18, 131], [75, 40, 125, 18], [75, 46, 110, 2], [3, 46, 2, 18, 138], [75, 40, 2, 4, 138], [75, 46, 110, 5], [3, 46, 5, 18, 138], [75, 40, 4, 5, 138], [75, 40, 133, 18], [3, 46, 110, 18], [3, 40, 4, 18, 138], [3, 46, 2, 5, 138], [75, 18, 42, 135], [3, 18, 135, 136], [75, 4, 42, 136], [75, 40, 18, 135], [3, 18, 109, 135], [3, 46, 18, 137], [75, 40, 4, 136], [40, 3, 4, 71, 137], [40, 3, 18, 71, 135], [40, 4, 18, 121, 42], [75, 40, 4, 71, 42], [3, 4, 18, 153, 42], [3, 4, 109, 71, 42], [3, 46, 18, 71, 42]]
def F3 : List (List ℕ) := dec [[75, 135, 136], [3, 46, 18, 138], [75, 4, 162, 138], [3, 46, 161, 138], [75, 110, 131], [75, 146, 4, 138], [75, 160, 110], [3, 46, 18, 159], [3, 46, 71, 137], [40, 4, 121, 137], [3, 18, 153, 135], [3, 109, 71, 135], [40, 18, 121, 135], [75, 40, 71, 135], [75, 40, 4, 158], [75, 46, 4, 138], [46, 18, 121, 42], [75, 46, 71, 42], [46, 3, 71, 137], [3, 18, 164], [46, 110, 115], [75, 46, 40, 138], [46, 3, 161, 138], [75, 46, 18, 138], [75, 3, 46, 138], [75, 46, 138], [3, 46, 140, 138], [75, 46, 110, 138], [46, 3, 140, 138], [163, 46, 110], [75, 46, 2, 138], [75, 46, 5, 138], [46, 3, 18, 138], [75, 4, 153, 42], [4, 109, 121, 42], [40, 4, 165], [46, 121, 152], [75, 40, 4, 138], [75, 46, 110], [75, 1, 46, 138], [75, 0, 46, 138]]
def F2 : List (List ℕ) := dec [[4, 165, 42], [46, 3, 166], [3, 46, 166], [163, 46, 138], [109, 121, 135], [75, 153, 135], [3, 71, 164], [46, 121, 137], [75, 4, 167], [75, 160, 138], [75, 46, 138]]
def F1 : List (List ℕ) := dec [[121, 164], [165, 135]]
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
theorem lvl6a : (expand 6 (F7.take 109)).all (fun x => memL x F6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl6b : (expand 6 (F7.drop 109)).all (fun x => memL x F6) = true := by decide +kernel
theorem lvl6 : lv 6 F7 F6 = true := by
  simp only [lv, Bool.and_eq_true]
  exact ⟨ng6, expand_split 6 109 F7 _ lvl6a lvl6b⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ng5 : F6.all (fun ws => !(ws == [GoalE])) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5a : (expand 5 (F6.take 160)).all (fun x => memL x F5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5b : (expand 5 (F6.drop 160)).all (fun x => memL x F5) = true := by decide +kernel
theorem lvl5 : lv 5 F6 F5 = true := by
  simp only [lv, Bool.and_eq_true]
  exact ⟨ng5, expand_split 5 160 F6 _ lvl5a lvl5b⟩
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
end PEqualNP.Outside.L_meta_135867

theorem PEqualNP.Outside.L_meta_135867 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 9 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (18374705175631630336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, hfan, _, hsz, hnc, hev⟩
  exact PEqualNP.Outside.L_meta_135867.refute_core C
    (fun g hg => ⟨(hfan g hg).1, (hfan g hg).2, by simp [PEqualNP.Outside.L_meta_135867.NT]⟩)
    (le_of_eq hsz) hnc hev
