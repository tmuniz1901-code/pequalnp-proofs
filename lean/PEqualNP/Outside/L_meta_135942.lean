import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135942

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

def P : ℕ := 880
def M60 : ℕ := 8061134813471454564702450331367746071149403778627342561766978592325956765086744071570087522699847227396765060321916636335485039665263146015175460486800225477728068298324662539195732386420081192825687147647265448061340763744378078290380812053940375922997109693874175
def P60 : ℕ := 8061134813471454564702450331367746071149403778627342561766978592325956765086744071570087522699847227396765060321916636335485039665263146015175460486800225477728068298324662539195732386420081192825687147647265448061340763744378078290380812053940375922997109693874176
def M2 : ℕ := 64981894480961462577763636111762624444879576411484799491239134103066674731347010189132090045110289827419799937257209806090488193053188105110246781021456650944422652310434132210628296272702251476051319427264368317242946029926221878688978376999195492307650790066426577986853578482053683834308007356097208028028241303362956539989339635339970406648328582233867530324449687091867099366295092525001798406413914601966549079686840585030235831149531347081808046308788179403665400797546113754895537262211598952905015757598396975740119678975
def NGOAL : ℕ := 64981894480961462577763636111762624444879576411484799491239134103066674731347010189132090045110289827419799937257209806090488193053188105110246781021456650944422652310434132210628296272702251476051319427264368317242946029926221878688978376999195492307650790066426569925718765010599119131857675988351136878624462676020394773010747309383205319904257012146344830477222290326806777449658757039962133143267899426506062279461362856961937506486992151349421626227595353716517753532098052414131792884133308572092961817222473978630425804800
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

def SH : ℕ := 1760
def DM : ℕ := 5
def bhv (e : ℕ) : ℕ := Nat.land e M2
def dpt (e : ℕ) : ℕ := Nat.shiftRight e SH
def mkE (x d : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft d SH)
def tgd (x d : ℕ) : ℕ := Bool.rec d DM (Nat.beq x M60 && Nat.ble d DM)
def eAnd (a b : ℕ) : ℕ :=
  mkE (Nat.land (Nat.land a b) M2) (tgd (Nat.land (Nat.land a b) M2) (max (dpt a) (dpt b) + 1))
def eOr (a b : ℕ) : ℕ :=
  mkE (Nat.land (Nat.lor a b) M2) (tgd (Nat.land (Nat.lor a b) M2) (max (dpt a) (dpt b) + 1))
def eNot (a : ℕ) : ℕ :=
  mkE (Nat.xor M2 (Nat.land a M2)) (tgd (Nat.xor M2 (Nat.land a M2)) (dpt a + 1))
def GoalE : ℕ := 324909472404807312888818180558813122224397882057423997456195670515333373656735050945660450225551449137098999686286049030452440965265940525551233905107283254722113261552170661053141481363511257380256597136321841586214730149631109393444891884995977461538253950332132897995402705881722983873990368148232111289544985144157344466925290502656617119985714481256860351469475832224395818748111798110048657295215588185293232198659680653219477480410195931141426651625133722705474651253178630115241430689136285145337132728367907875810292269055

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
  unfold eAnd; rw [land_eq a b, land_eq b a, Nat.and_comm a b, max_comm (dpt a) (dpt b)]

lemma eOr_comm (a b : ℕ) : eOr a b = eOr b a := by
  unfold eOr; rw [lor_eq a b, lor_eq b a, Nat.or_comm a b, max_comm (dpt a) (dpt b)]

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
def rows2P : List (Fin 6 → Bool) := [pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 16, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 0, pt 1, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 19, pt 20, pt 21, pt 22, pt 23, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 51, pt 52, pt 53, pt 54, pt 55, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 19, pt 20, pt 21, pt 22, pt 23, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 51, pt 52, pt 53, pt 54, pt 55, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 19, pt 20, pt 21, pt 22, pt 23, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 51, pt 52, pt 53, pt 54, pt 55, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 19, pt 20, pt 21, pt 22, pt 23, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 51, pt 52, pt 53, pt 54, pt 55, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 19, pt 20, pt 21, pt 22, pt 23, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 51, pt 52, pt 53, pt 54, pt 55, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 19, pt 20, pt 21, pt 22, pt 23, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 51, pt 52, pt 53, pt 54, pt 55, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 19, pt 20, pt 21, pt 22, pt 23, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 51, pt 52, pt 53, pt 54, pt 55, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 19, pt 20, pt 21, pt 22, pt 23, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 51, pt 52, pt 53, pt 54, pt 55, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 19, pt 20, pt 21, pt 22, pt 23, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 51, pt 52, pt 53, pt 54, pt 55, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 19, pt 20, pt 21, pt 22, pt 23, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 51, pt 52, pt 53, pt 54, pt 55, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 19, pt 20, pt 21, pt 22, pt 23, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 51, pt 52, pt 53, pt 54, pt 55, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 19, pt 20, pt 21, pt 22, pt 23, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 51, pt 52, pt 53, pt 54, pt 55, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 19, pt 20, pt 21, pt 22, pt 23, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 51, pt 52, pt 53, pt 54, pt 55, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 19, pt 20, pt 21, pt 22, pt 23, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 51, pt 52, pt 53, pt 54, pt 55, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 19, pt 20, pt 21, pt 22, pt 23, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 51, pt 52, pt 53, pt 54, pt 55, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 19, pt 20, pt 21, pt 22, pt 23, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 51, pt 52, pt 53, pt 54, pt 55, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 19, pt 20, pt 21, pt 22, pt 23, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 51, pt 52, pt 53, pt 54, pt 55, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 19, pt 20, pt 21, pt 22, pt 23, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 51, pt 52, pt 53, pt 54, pt 55, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 19, pt 20, pt 21, pt 22, pt 23, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 51, pt 52, pt 53, pt 54, pt 55, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 19, pt 20, pt 21, pt 22, pt 23, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 51, pt 52, pt 53, pt 54, pt 55, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63]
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

def avD (av : Finset ℕ) (x d : ℕ) : Prop := x = 0 ∨ x = M2 ∨ ∃ e ∈ av, bhv e = x ∧ dpt e ≤ d

def bstepE (av : Finset ℕ) (E : ℕ) : Prop :=
  (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ E ∈ bopP a b) ∨ (∃ a ∈ av, E ∈ uopP a)

def dfG (D : List ℕ) (g : Gate) : ℕ := (g.inputs.map fun i => D.getD i 0).foldr max 0 + 1

def dstepG (D : List ℕ) (g : Gate) : List ℕ := D ++ [dfG D g]

lemma dfG_one (D : List ℕ) (op : GateOp) (i : ℕ) : dfG D ⟨op, [i]⟩ = D.getD i 0 + 1 := by
  simp [dfG]

lemma dfG_two (D : List ℕ) (op : GateOp) (i j : ℕ) :
    dfG D ⟨op, [i, j]⟩ = max (D.getD i 0) (D.getD j 0) + 1 := by
  simp [dfG]

theorem getD_app_lt {D : List ℕ} {v i : ℕ} (h : i < D.length) : (D ++ [v]).getD i 0 = D.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left h]

theorem getD_app_eq {D : List ℕ} {v : ℕ} : (D ++ [v]).getD D.length 0 = v := by
  simp [List.getD_eq_getElem?_getD]

lemma avD_mono {av : Finset ℕ} {x d d' : ℕ} (h : avD av x d) (hle : d ≤ d') : avD av x d' := by
  rcases h with h0 | h1 | ⟨e, he, hb, hd⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨e, he, hb, le_trans hd hle⟩)

lemma avD_sub {av av' : Finset ℕ} {x d : ℕ} (h : avD av x d) (hs : av ⊆ av') : avD av' x d := by
  rcases h with h0 | h1 | ⟨e, he, hb, hd⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨e, hs he, hb, hd⟩)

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
    eAnd e1 e2 = mkE (bhv e1 &&& bhv e2) (tgd (bhv e1 &&& bhv e2) (max (dpt e1) (dpt e2) + 1)) := by
  unfold eAnd; rw [land_bhv]

lemma eOr_mkE (e1 e2 : ℕ) :
    eOr e1 e2 = mkE (bhv e1 ||| bhv e2) (tgd (bhv e1 ||| bhv e2) (max (dpt e1) (dpt e2) + 1)) := by
  unfold eOr; rw [lor_bhv]

lemma eNot_mkE (e : ℕ) : eNot e = mkE (M2 ^^^ bhv e) (tgd (M2 ^^^ bhv e) (dpt e + 1)) := rfl

lemma okE_mkE {z dz : ℕ} (hlow : ∀ r, 2 * P ≤ r → z.testBit r = false) (h0 : z ≠ 0) (h1 : z ≠ M2)
    (hd : dz ≤ DM) :
    bhv (mkE z (tgd z dz)) ≠ 0 ∧ bhv (mkE z (tgd z dz)) ≠ M2 ∧ dpt (mkE z (tgd z dz)) ≤ DM := by
  rw [bhv_mkE _ _ hlow, dpt_mkE _ _ hlow]; exact ⟨h0, h1, tgd_le hd⟩

lemma not_case (av : Finset ℕ) {x di dg : ℕ} (h : avD av x di) (hnt : NT = true)
    (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) (hle : di + 1 ≤ dg) (hdg : dg ≤ DM) :
    avD av (M2 ^^^ x) dg ∨ ∃ dz ≤ dg, bstepE av (mkE (M2 ^^^ x) (tgd (M2 ^^^ x) dz)) := by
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
        refine ⟨dpt e + 1, by omega, Or.inr ⟨e, he, ?_⟩⟩
        unfold uopP; simp only [hnt, ↓reduceIte]
        refine Finset.mem_filter.mpr ⟨?_, okE_mkE hlow hz0 hz1 (by omega)⟩
        rw [Finset.mem_singleton, eNot_mkE, hb]

lemma and_case (av : Finset ℕ) {x y di dj dg : ℕ} (hx : avD av x di) (hy : avD av y dj)
    (hxl : ∀ r, 2 * P ≤ r → x.testBit r = false) (hyl : ∀ r, 2 * P ≤ r → y.testBit r = false)
    (hdi : di + 1 ≤ dg) (hdj : dj + 1 ≤ dg) (hdg : dg ≤ DM) :
    avD av (x &&& y) dg ∨ ∃ dz ≤ dg, bstepE av (mkE (x &&& y) (tgd (x &&& y) dz)) := by
  by_cases hz0 : x &&& y = 0
  · exact Or.inl (Or.inl hz0)
  · by_cases hz1 : x &&& y = M2
    · exact Or.inl (Or.inr (Or.inl hz1))
    · rcases hx with hx0 | hx1 | ⟨e1, he1, hb1, hd1⟩
      · simp [hx0] at hz0
      · left; rw [hx1, Nat.and_comm, land_M2 hyl]; exact avD_mono hy (by omega)
      · rcases hy with hy0 | hy1 | ⟨e2, he2, hb2, hd2⟩
        · simp [hy0] at hz0
        · left; rw [hy1, land_M2 hxl]; exact avD_mono (Or.inr (Or.inr ⟨e1, he1, hb1, hd1⟩)) (by omega)
        · by_cases he : e1 = e2
          · left; rw [← hb1, ← hb2, ← he, Nat.and_self]; exact Or.inr (Or.inr ⟨e1, he1, rfl, by omega⟩)
          · right
            have hlow : ∀ r, 2 * P ≤ r → (x &&& y).testBit r = false := fun r hr => by
              rw [Nat.testBit_land, hxl r hr]; rfl
            have hm : max (dpt e1) (dpt e2) ≤ dg - 1 := max_le (by omega) (by omega)
            refine ⟨max (dpt e1) (dpt e2) + 1, by omega, Or.inl ⟨e1, he1, e2, he2, he, ?_⟩⟩
            unfold bopP
            refine Finset.mem_filter.mpr ⟨?_, okE_mkE hlow hz0 hz1 (by omega)⟩
            rw [eAnd_mkE, hb1, hb2]; simp

lemma or_case (av : Finset ℕ) {x y di dj dg : ℕ} (hx : avD av x di) (hy : avD av y dj)
    (hxl : ∀ r, 2 * P ≤ r → x.testBit r = false) (hyl : ∀ r, 2 * P ≤ r → y.testBit r = false)
    (hdi : di + 1 ≤ dg) (hdj : dj + 1 ≤ dg) (hdg : dg ≤ DM) :
    avD av (x ||| y) dg ∨ ∃ dz ≤ dg, bstepE av (mkE (x ||| y) (tgd (x ||| y) dz)) := by
  by_cases hz0 : x ||| y = 0
  · exact Or.inl (Or.inl hz0)
  · by_cases hz1 : x ||| y = M2
    · exact Or.inl (Or.inr (Or.inl hz1))
    · rcases hx with hx0 | hx1 | ⟨e1, he1, hb1, hd1⟩
      · left; rw [hx0, Nat.zero_or]; exact avD_mono hy (by omega)
      · rw [hx1, Nat.or_comm, lor_M2 hyl] at hz1; exact absurd rfl hz1
      · rcases hy with hy0 | hy1 | ⟨e2, he2, hb2, hd2⟩
        · left; rw [hy0, Nat.or_zero]; exact avD_mono (Or.inr (Or.inr ⟨e1, he1, hb1, hd1⟩)) (by omega)
        · rw [hy1, lor_M2 hxl] at hz1; exact absurd rfl hz1
        · by_cases he : e1 = e2
          · left; rw [← hb1, ← hb2, ← he, Nat.or_self]; exact Or.inr (Or.inr ⟨e1, he1, rfl, by omega⟩)
          · right
            have hlow : ∀ r, 2 * P ≤ r → (x ||| y).testBit r = false := fun r hr => by
              rw [Nat.testBit_lor, hxl r hr, hyl r hr]; rfl
            have hm : max (dpt e1) (dpt e2) ≤ dg - 1 := max_le (by omega) (by omega)
            refine ⟨max (dpt e1) (dpt e2) + 1, by omega, Or.inl ⟨e1, he1, e2, he2, he, ?_⟩⟩
            unfold bopP
            refine Finset.mem_filter.mpr ⟨?_, okE_mkE hlow hz0 hz1 (by omega)⟩
            rw [eOr_mkE, hb1, hb2]; simp

theorem gate_stepD {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (av : Finset ℕ) (D : List ℕ)
    (hinv : ∀ i, D.getD i 0 ≤ DM → avD av (beh W i) (D.getD i 0))
    (g : Gate) (hg : okGateN g) :
    ∃ z, beh (W.map (fun w => step w g)) L = z ∧
      (dfG D g ≤ DM → avD av z (dfG D g) ∨ ∃ dz ≤ dfG D g, bstepE av (mkE z (tgd z dz))) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen, hnt_g⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen hnt_g
  have hi := beh_lt2P hN
  have hmk : ∀ r, 2 * P ≤ r → M2.testBit r = false := fun r hr => by rw [testBit_M2]; simp; omega
  have hmk' : ∀ r, r < 2 * P → M2.testBit r = true := fun r hr => by rw [testBit_M2]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨M2, beh_new hl hN _ _ ?_, fun _ => Or.inl (Or.inr (Or.inl rfl))⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, beh_new hl hN _ _ ?_, fun _ => Or.inl (Or.inl rfl)⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨M2, beh_new hl hN _ _ ?_, fun _ => Or.inl (Or.inr (Or.inl rfl))⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, beh_new hl hN _ _ ?_, fun hd => Or.inl ?_⟩
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
      · rw [dfG_one] at hd ⊢; exact avD_mono (hinv i (by omega)) (by omega)
    · refine ⟨beh W i, beh_new hl hN _ _ ?_, fun hd => Or.inl ?_⟩
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
      · rw [dfG_one] at hd ⊢; exact avD_mono (hinv i (by omega)) (by omega)
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, beh_new hl hN _ _ ?_, fun hd => ?_⟩
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
      · rw [dfG_one] at hd ⊢
        exact not_case av (hinv i (by omega)) hnt_t (hi i) (by omega) hd
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, beh_new hl hN _ _ ?_, fun hd => ?_⟩
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr]⟩
      · rw [dfG_two] at hd ⊢
        have h1 := le_max_left (D.getD i 0) (D.getD j 0)
        have h2 := le_max_right (D.getD i 0) (D.getD j 0)
        exact and_case av (hinv i (by omega)) (hinv j (by omega)) (hi i) (hi j) (by omega) (by omega) hd
    · refine ⟨beh W i ||| beh W j, beh_new hl hN _ _ ?_, fun hd => ?_⟩
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr, hi j r hr]⟩
      · rw [dfG_two] at hd ⊢
        have h1 := le_max_left (D.getD i 0) (D.getD j 0)
        have h2 := le_max_right (D.getD i 0) (D.getD j 0)
        exact or_case av (hinv i (by omega)) (hinv j (by omega)) (hi i) (hi j) (by omega) (by omega) hd
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, beh_new hl hN _ _ ?_, fun hd => ?_⟩
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
      · rw [dfG_two] at hd ⊢
        have h1 := le_max_left (D.getD i 0) (D.getD j 0)
        exact not_case av (hinv i (by omega)) hnt_t (hi i) (by omega) hd
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildD (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g) :
    ∀ (L : ℕ) (W : List (List Bool)) (D : List ℕ) (av : Finset ℕ), (∀ w ∈ W, w.length = L) →
      W.length = 2 * P → D.length = L → (∀ e ∈ av, bhv e ≠ M60) →
      (∀ i, D.getD i 0 ≤ DM → avD av (beh W i) (D.getD i 0)) →
      ∀ o, beh (stepAll gs W) o = M60 → (gs.foldl dstepG D).getD o 0 ≤ DM →
      build bopP uopP GoalE gs.length av := by
  induction gs with
  | nil =>
    intro L W D av _ _ _ hnoG hinv o ho hdo
    exfalso
    have h := hinv o hdo
    rw [show beh W o = M60 from ho] at h
    rcases h with h0 | h1 | ⟨e, he, hb, _⟩
    · exact hM60_proper.1 h0
    · exact hM60_proper.2 h1
    · exact hnoG e he hb
  | cons g gs ih =>
    intro L W D av hl hN hD hnoG hinv o ho hdo
    obtain ⟨z, hbz, hcase⟩ := gate_stepD hl hN av D hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = 2 * P := by simp [hN]
    have hD' : (dstepG D g).length = L + 1 := by simp [dstepG, hD]
    have hzlow : ∀ r, 2 * P ≤ r → z.testBit r = false := fun r hr => hbz ▸ beh_lt2P hN' L r hr
    have hgs : ∀ g' ∈ gs, okGateN g' := fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')
    have hnew : ∀ av' : Finset ℕ, av ⊆ av' → (dfG D g ≤ DM → avD av' z (dfG D g)) →
        ∀ i, (dstepG D g).getD i 0 ≤ DM →
          avD av' (beh (W.map (fun w => step w g)) i) ((dstepG D g).getD i 0) := by
      intro av' hsub hz i hi
      by_cases hiL : i = L
      · have hq : (dstepG D g).getD i 0 = dfG D g := by rw [hiL, ← hD]; exact getD_app_eq
        rw [hq] at hi ⊢; rw [hiL, hbz]; exact hz hi
      · rw [beh_old hl g hiL]
        rcases Nat.lt_or_gt_of_ne hiL with hlt | hgt
        · have hq : (dstepG D g).getD i 0 = D.getD i 0 := getD_app_lt (by omega)
          rw [hq] at hi ⊢; exact avD_sub (hinv i hi) hsub
        · rw [beh_beyond hl (by omega)]; exact Or.inl rfl
    rw [List.length_cons]
    have ho' : beh (stepAll gs (W.map (fun w => step w g))) o = M60 := ho
    have hdo' : (gs.foldl dstepG (dstepG D g)).getD o 0 ≤ DM := hdo
    by_cases hdg : dfG D g ≤ DM
    · rcases hcase hdg with hin | ⟨dz, hdz, hstep⟩
      · exact Or.inl (ih hgs (L + 1) _ (dstepG D g) av hl' hN' hD' hnoG
          (hnew av (Finset.Subset.refl _) (fun _ => hin)) o ho' hdo')
      · by_cases hzg : z = M60
        · have hE : mkE z (tgd z dz) = GoalE := by rw [hzg, tgd_goal (le_trans hdz hdg), hGoalE_def]
          rw [hE] at hstep
          rcases hstep with ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
          · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, GoalE, hz, build_goal (Finset.mem_insert_self _ _)⟩)
          · exact Or.inr (Or.inr ⟨a, ha, GoalE, hz, build_goal (Finset.mem_insert_self _ _)⟩)
        · have hbE : bhv (mkE z (tgd z dz)) = z := bhv_mkE _ _ hzlow
          have hdE : dpt (mkE z (tgd z dz)) = dz := by rw [dpt_mkE _ _ hzlow, tgd_ne hzg]
          have hnoG' : ∀ e ∈ insert (mkE z (tgd z dz)) av, bhv e ≠ M60 := by
            intro e he; rcases Finset.mem_insert.mp he with rfl | he'
            · rw [hbE]; exact hzg
            · exact hnoG e he'
          have hinv' := hnew (insert (mkE z (tgd z dz)) av) (Finset.subset_insert _ _)
            (fun _ => Or.inr (Or.inr ⟨_, Finset.mem_insert_self _ _, hbE, by rw [hdE]; exact hdz⟩))
          have hrest := ih hgs (L + 1) _ (dstepG D g) _ hl' hN' hD' hnoG' hinv' o ho' hdo'
          rcases hstep with ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
          · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, _, hz, hrest⟩)
          · exact Or.inr (Or.inr ⟨a, ha, _, hz, hrest⟩)
    · exact Or.inl (ih hgs (L + 1) _ (dstepG D g) av hl' hN' hD' hnoG
        (hnew av (Finset.Subset.refl _) (fun h => absurd h hdg)) o ho' hdo')

def f (x : Fin 6 → Bool) : Bool := (1971420054094076 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def INP2P : List ℕ := [0xaaad55556aaaaad55556aaaaad55556aaaaad55556aaaaad55556aaaaad55556aaaaad55556aaaaad55556aaaaad55556aaaaad55556aaaaad55556aaaaad55556aaaaad55556aaaaad55556aaaaad55556aaaaad55556aaaaad55556aaaaad55556aaaaad55556aaaaad55556aa00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff0000000000000000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000, 0xccce6666730ccce6666730ccce6666730ccce6666730ccce6666730ccce6666730ccce6666730ccce6666730ccce6666730ccce6666730ccce6666730ccce6666730ccce6666730ccce6666730ccce6666730ccce6666730ccce6666730ccce6666730ccce6666730ccce6666730fffffffffff0000000000000000000000ffffffffffffffffffffff0000000000000000000000ffffffffffffffffffffff0000000000000000000000fffffffffff0000000000000000000000ffffffffffffffffffffff0000000000000000000000ffffffffffffffffffffff, 0xf0f78787bc0f0f78787bc0f0f78787bc0f0f78787bc0f0f78787bc0f0f78787bc0f0f78787bc0f0f78787bc0f0f78787bc0f0f78787bc0f0f78787bc0f0f78787bc0f0f78787bc0f0f78787bc0f0f78787bc0f0f78787bc0f0f78787bc0f0f78787bc0f0f78787bc0f0f78787bc0000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000, 0xff07fff83fcff07fff83fcff07fff83fcff07fff83fcff07fff83fcff07fff83fcff07fff83fcff07fff83fcff07fff83fcff07fff83fcff07fff83fcff07fff83fcff07fff83fcff07fff83fcff07fff83fcff07fff83fcff07fff83fcff07fff83fcff07fff83fcff07fff83fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xfff807ffc00fff807ffc00fff807ffc00fff807ffc00fff807ffc00fff807ffc00fff807ffc00fff807ffc00fff807ffc00fff807ffc00fff807ffc00fff807ffc00fff807ffc00fff807ffc00fff807ffc00fff807ffc00fff807ffc00fff807ffc00fff807ffc00fff807ffc00fffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000, 0xfffff800000fffff800000fffff800000fffff800000fffff800000fffff800000fffff800000fffff800000fffff800000fffff800000fffff800000fffff800000fffff800000fffff800000fffff800000fffff800000fffff800000fffff800000fffff800000fffff800000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

def ELEM : List ℕ := [51987102057550020463180175115567622391412844993094109739040759796892942133515353020490272892831281052004656743616531775347063582999700573601697482102377434084436282141142461797825865648682778677768909816835526028755536766508529241168675271281441554348664316044089471451882404701753743012728937141186971932852651995474185734618762204916362529877760689288566538834638966333202296694701587863470114594115584895047806574890717499171732608140045286469086427652450888771494456159736270446885586265713348746668595130261236417927426605055, 61165962634734481439860520784785111803420820001983447467752745807574967141875837040103064475059155115627863864636573816069825645463989703183597550602878731366763315245823162854612103903569617987376012937653822081166826944953090599954561755417044525885676575762995568368846151377848187433007036099930563281453420338971935653108032271911859365368798694505930069555593325925330114870554296000644016511129204326417811447772000979948434258341930179450748155434344585256748715039651837881622070089840014448373833850440950517666959851520, 64735991198544478035145996925726862895837805704378849139483816024504931599449912300779596680476551547566599596735916699665816000956458585479594608248628819023511864063476412960130915226391185128417313510405486271177787414285801001916955287661408652050782060401563721565207149012599341898606785676553410214269717773221472261505853471339865603259967507540225328464896714338921513869981903984600385503652152651196487289180360520742555907568714667292079956417073835775789215867682769393024358137913658288588323809179224314195057049600, 64973993102798477808165028668456312968665604751205209250932554038966929229954850651491365494171044643029181978875872891905548691322623177632661078758345491533961767317986629633832169314579289604486733548588930550511851445574648362047781523144366260461789092710801606506099362326370650232097100349407671157812692707823003463006543125707503168190746001408983825765070328100688349064235005909299745681888408118173487461581010264824511297175369963198414739050355392642214304661771166476474032519571922784482505722638264440447282708480, 64981863495183257412052409114104795822344474837522796928922713505890451713909201563123427363815326026288024665255316831026053144911643501152648375696775236618614177362540293715331028256472071081008191443136075371112613767635505998827761054747209935977791461838833427054511249551815698638475901507378872606640563260032567979471816245922637428123034184773043092321648219375130930089504590013207826488182686385025979985937434844339998336284278227935334542145972840402310106385826767299661629913167013292980665053904082763055418572800, 99642606640644335393684597889807521133484707745942086389632356727359156111743317845190493247643811059608922793884601635196722725482782270247618726363087932052255197616400591161575155151391701668897726758601534163237481298732973218663230038402187390309534182998790733395866397596167656713011994479391193888160104701946361953093663378667346162248182104281209735333400832237269801226247109292583020166552588900018881397885114082395596480323775964891932793532655829612380468449302727331945057729989444465147159216460050622086209601536, 43323907108623834225643269108841564724249618946717746733192138828408303112284079101819614637386193749132551652387843849601850939131919186143071477954350759014490125418827572559481812628035765391701347071623060704986141444418546431654453731881494523307874375613922226432326934967800007580655207679392998335284828371627520344049984999757147391844474385856880614512847755277072603326345275541940749783766754859834835263586327316310349619185672306141995355745424174242504032445803068047489467823925189482052903263873924347064263639040, 125632191487452444450666118558126914871936909016839369065078810104075438596750134655383574372794243396367885476634193601933168182755213699717643795736553562935516514564437707616989115670731345352675168984385789204990088972046546211537855718759139671962306088792074120462050099037493461548988165053383192436033858271881257205553763096686104572770710135331972478662985263556739297527389939162831441024157580058796858599965611903146957409301004321882765082482795592208948821751328838672221070884072291669384370692871904094385720000511, 105759202904117783537670649968286032313826789746140431136407631308116652825930901549200799695149726571171709180348259016803705290029181240565978481423375805188931529140982907447036365541748663467635328052366916371354163993228282278658686213943891842898101840575090290232751012733952475456312698089384250216157387072805234124900421172976419838526525540687681713514763545945224574896764471759876716318807068588364837694572595739170489972924266205878282762812316406174684110452882262962678875910956642008503120899098166498117273255936, 128694455801163457283360412148865893103602802025530362047015521533999966890923034970986059507516201948428306211190578261048947680673103858981184109176766987081167216144536092388314143535261222863544670811438703049284696455995798510328286027353038190910750690934680660542129230575803087225965560402133727456637344244520134952236275369372527731983404704142864031202576909440912342032725284832711646788916719801820907176159413727148765566902398973878076840985028712131899438627664870476223736527231759827733647730413502318094189592576, 108139221946657781267860967395580533042104780214404032250895011452736629130980285056318487832094657525797533001747820939201032193690827162096643186520542530293430561686085074184048906423629708228329528434201359164694804306116755879966948568773467927008172163667469059030325011157119911766712531140466148170874719818843938047659908616233214142154973587260684415967714163317814775279616361848068722075515349702764207272473747598858606436195341125276528017253504069920858211376001293350245109354154037811963898297051213185203491045376, 129884465322433456148455570862513143467741797259662162604259211606309955043447726724544903575988667425741218121890359222247611132503926819746516461725350349633416732417087175756820413976201745243891771002355924445955016612440035310982417204767826232965785852480870044940916229787386805381165476927674676434736308932730967637874609125543739666246125470604156587658929680481913540649301002728476010024731387012200213439666621408254770752858108542321163387526570298904765838532576771600059791132108007864487360291198729427536069001216, 108300534004143306957007833591733314851653214251349486064226886222075147509369649599191221648536986786958606284057495712902379464364730672934927790800399970351938854400963369718912690928656042286709609246437137177741691084777052632582634206310803861051617367443265490098677702679398335680155943697697181782675838401169521016545066938980263117888750085424298199825076197449550704714527941941586691986199471088274015255405351536540105470982495830534161545728257766578276294046911079505217911343591461282121692827748193691340002820096, 129961155169201930232327736409089811731021162269543068902376074851433434295563300532383938573240831260042727221720640640785996552196187901061298327955209582085358342956719096895657883559363515661581110228303590712242193865068585918497557802713447907333347681014311498813455751578879689801212379043297903766478165285006915870490140457164328255443127466309301301101741260111944446408642524559657400292283521093667405629135667214655227107677609132969864641685098159113772844655755382528536663524328848890223747673960789047651782885376, 108305780931139011999778507568140218643704807353451615112461799092829904522651427895218724918852569441711545288266588920281594671543020825931311559772233958342332331770721332850288401374244133379867744263202580052513539798956309645605615242009288934098463341409935530260043742499054259429169956791660679535482864871484500587822308285890362571276242919417418230544922570430499226964299181531344243338159347127189618954805115685373715214271701426445051528378484198531545015147807022263218225388594197108144024281376019794242343796736, 129963778634591004793444442878331390792648439253758527532131321447602199766235873147988497172569529988548630903890991372527285798606918071584901855921805339179617275631514797845781032055668206044944433106085292658071107472950186542254556298617806509802504076175673279200501598984668814458577167107305607462499009366901500815678172230469363061987922815680240536938472778405438505184140869073807929746617923321604294454092327645337104403497311801795894462130489174920599925278915040593723946872921203572699575551598781267357577773056, 113914664588749047729652052739590713887616232413071557465441330749126648444847679821214541625157613919922091028966468858946348709424379867657124821503759636037833304507092662494317979395557945865952129777387425982176407585888694358652627781332831113016192050676823032681930499584332233780713636236041658653487096900617147849483856323417748152523707492204094416168898031501743923657681010364599304981283804323062314729506077973516427083570325569650976451655677854571931449109544346187810846785101018139677246845709685972327659995136, 129202189065458379328915915384287269196976585404975598723830443061474610293237530617642975832953401902550029453801056344651516905145686619348663773244409831302211597500741226579376582702098953751295431831630658762231848185425369239848565999364045951833450421263115163112505213459377064333638351717270292616875458040554886618221617424090414556019509056058137252870233634940522686640165058549518422936788814102336401452530321675664211445210712590432474224048693978263642523684935989650487884094875542961175213650189294914746965819391, 116770687439797045005880433652344114761549820974987878802826186922670620010906940029755767389491531065473079614645943165823140993818354973493922467620359706163232143561215262578733028453815199578785170235588757334185175961354862680222542607128322413948276438387677555239019297692133157353193435897339936199444015521940134349194022412411862889256302588266047793096367058563004310462280615712682106809335636722923738911031129001624280557204503080915472011442447248024296773491692329269315023772542525583775674804941776427096165318656, 129916194778220378647973010612475619415459982545454679058176657104860603184752345669778282274036881188937776600220924921370714976244180395807863184773559848833561307264271876600480344966663267179503691946180991600234040279291911320241044705812918777066471518190828793751777412986327295226758301632594862003734836853481436726909272534524306057178082773030479134852067996292853698834993061185391990101259930027253653112413630188350479620803319567009310465244653835330317700130818938080385995155507679357291275649695478256506557693951, 116962675435989960328576166067127563876410001015885695135404806990058530090142534095764115204834725860354756536887730506939842432369162916858119818392160839202517080491946326569131800792106241804240986738203601853746933641066579675844284483843907017738746373576850572693068686013148317915812864742793609627632761483025077225469123767319535141534212372851181008626711593087101946469604610746519298409300472430824269335149278317878958773567464868592361328553367703897354787531595538772804162582746170530959312623342699160150187442176, 129962208686281463098296309940421620373427601551383222837046775051934690736021689954481703272388179489518682060119093772493746228059537044596732304511475388304726273588051029283782826716560329430117295481749591360006346630869041684750129064580291781687008615310893661238620237979083442997629187459995449519089065826998025052134860833984271369830951482314104416621897075530522898021922168076254158679531349786330122860696130616177756794047013075238755930767014936323684774885004125660346530726962298906001819744753595649704761229311, 116968971749141295195793522631231099293112504911674007635541818499280793291693341438033441914881788006510057013964964007015573338111745138063944998550633130030614130931622570080556770636216209050744450906081725506850347798398476938370064917904135531773254905608065325009253064795119891527772793062360188858848125586097941272126232680282812858140564603688243081789273272113705601714755710949699732659648280849869302763905770837395558140345562176657182451415012180553034096462303534276278764801375137682677452871321725174683686404096, 129963782765514907834966333821966567810403967741912498014899923009635950018425233523844438431985398726622224269421304211538519775905975146910894421291432842561281633192928449853856715814343143660135289208418612527503694795598002059004328162122906943168502452407710729470847746422556917792048060298400071736701572276134725521943025041236127913156887434841101610015913287778361823802040651976981805235477819634137581956296062676176644466377824031910854611000987907428101267678351730980059525901928422262781838828040387957779398131711, 125909886197238618375548103806564377758609275897959010446047431537894845648476339413395239862029397166306011322420425523423020899835737362032218177020166127672433818487823697349575040015188072773385261554704825984233804772783446351081406883033462458943680964562015962989401483435088358562408511522265123523811505089924342197877201726012785092069474471683491368879646594704969700655689825686978631821615940626622066528327179898670288450037733386886118593524857671898525839261247543771859639039071512636282261695649431624394291019776, 129955856597963266254985686127472845830408502631372885143667398500318402555543430305751601383726889151728052013466484604493597132691087136851467543874254724606686665442344142886424571660177233294510703747883219002596701646307889008168066914043381703608079251735396482918358973919466538437821324966413266027968115628994978796715363287918880689855948894830399089789742819743016126817436559348269367005993245554925330367998862772081173378171974154020325610944137107941342893241179291012577863713105358006489927479167537158947965239296, 126140420524494152591309280237485756295497548897358583317962365898993304491199518859990157187102568450024487161910241181574773434183382794348168514292955093103724962897868745136625857671238000816863517652099022760466773968563816662157223468373028219466775915789815703125502909659126448995286714333097688564745141264388324006176301411697010315461157069336724414039564952343930542916152566652195436634977500837382999158732141514528074563938079324056133682864989266463073706171094333022503589625557861632276976040099520978002039013376, 129963324174961731812243541439280917366348028678799672383201202153681941343325189209868452872348210963472158556116625138581577288709606296688583677111182431685845424286809311773075008092315409727101867688672466505697796481816366057223076564186773551495991332816834627723149761009199756338433436828434961930577454389132528189916953256602293031395044791045924541929998075865822119751226920307751922370867940811141397909994550900305342653878283512756645304237287070243220115125420898845383587508277273506389395048176487931592442904576, 126147827949506050035410441511680354237969341206327899076196743955970805947104370477259003946956868150054918099570746325132478449384555885148655028031535713961413029309350538227201947754296027181239057415015661754184920917434316833075191063673160511335923120322978046666469440583844579382465710571380776106669430025078684091579877443291453371211162166877019457755835693602740345222776157078145031740270208420005381845547712358532221941027162848287100987579158071714422510910709109180634354337317310084089160636314810887718028967936, 129963787142334613972029760610734802277555106456147944302956983563627962371374688504231667982138192646700570304835563934144376727097453529408084460311031555912809767919881182763997776951150164839247785820302972332580411855006723523085088500489484935142846497411704104730595117309926674357633241748123075837481036180651732620978650345222984235577327876869688764770305225881454898469872913985710408071869511495371507747535404635816682315898108253262597802618735712751967112109861723510440420190112915563075369783227016344484588814336, 129709984301354037222450076587236133640864356629997131012129091490195247862397136097588877059203285101149274354010612662634167514404989488272560833355493912685007198924372710871606260087494951167494579805299488973106297000001808575589222209114691608211471934800908453619976606031329139568884693339537405327588540094798364908872038480355981516364629549128719951999591135140743584368478878371681446648317787971745826984357353631035730521104726093140238292002510730688331000259044618193764759996959394473485456212229936775799427301376, 129963788961911843776388221230472291113398206648556526360765546779409962429701647232946265205664890744286107096115596541118173563980468485060188415694393699761311737077958596143613416998880026517512106108223664483069233919711084545753471355689474288916400798444310030425037062271748220230435207398618092100550352992972023895619037387371328068382741124288224262879275281482600477298328216572222281350050602001557245925777698324591808345938421231513872496082494856537003321865501545185524705184949384505395404834784345930323151814656, 129717854810994583289682364857248500761835013572507153239662240926184762116315861999850970707443825354433036204469912540958933822932285641368070026096006969911515636343762976788093301987047712524639870602583425317172392871164937481590696380134731372362945610966599413162883798006366280512445948553117805637108822056196420286392927556262927305647994976804506214312129686724367890036055615436354793471511749255309445716927505155901456293685905708867009252305670251834655369405150163243950374328292092034349040324746253440653644005376, 129963788844656077313043313406108406846106419792364091811222556810343970659737272242316233427068631874261187932035740601913911709042192655484666519892310387619455709703121994308625234041220046636888273205486872959603900370608813276531976716272278200280929491406650891430541757522156127693252753343008893239857941583783533034563421431679516539031663879976497267123314621173418752656021063611457015333150918984846119717563971379241569612466149880524021338874952783150774754443451600958526688247211777453029980053533847588077070974976, 129955856601760485506633826413619710530092725063585770183893274057532359194263294768023768491476289168058244078129856955347364181168800958449364359300305053641522476812723806025486058935897824880866591481754609554704891001413645524825063401232169429764747110342840845657112901972655625290228295786313012087160003297255831460321299138200129383681817737132810811455436007466670468284565507386004379832329244222987977034042203351968232368573108041380436886909742032641024325705776129430315694672787749013385028065786154582799764422656, 129963788958144174869110883592466647150676507348111834978440261693458371212294777824855204456730661156098562440515752379765214041171841930556438657197728976399898772488671381744933731180558038756730972364499133001405466271648952593428435930657797751290135024339647343877204866869638091248960720782667947733349735277325653062135739504109952025928619613516951167280181914192883009601764273586506789150569679484144588572849922927256748927185602843916928486904162559210830886936914031855611042284374384969888174225952986572183176216576, 86639881853299090929884003114683684165509533876251852249286129377725046350409941276444565452834385905707048222126575762579125446974457024077422084088562542874355179202040691861774779917368737560401291782905675929499750615433897325723503022116896461307427204518930929541380221996307360087960807032801417720771654235098392735928694270922793421452182778610854446136051618906661595406244909508062847029061074344098262895787353853750122043113390388021620736872152184564826769149289159462301606700498008423757128251322869604415975718911, 77976686904372904692347097107957626498346307829875489243437508409240407329178667357773907197389298602834943130897887836833912803106675636618796079940535867804409022479725802623430726896721724274333729037693210605730355293343914516209281482716949430266637264088763684521824752262353624655887077571007444123203830611251727345359917065763578283418896475179168521814260407850531902037888597186533482218712244308885291584482963670888739054159017407694529664965125470035836345435355957062905488258709849159141436384935557533552812752896, 68797826327188443715666751438740137086338332820986151514725522398558382320818183338161115615161424539211736009877845796111150740642386507036896011440034570522081989375045101566644488641834884964726625916874914553319065114899353157423394998581346458729625004369857587604861005586259180235608978612263852774603062267753977426870646998768081447927858469961804991093306048258404083862035889049359580301698624877515286711601680190112037403957132514712867937183231773550582086555440389628169004434583183457436197664755843433813279506431, 65227797763378447120381275297798385993921347118590749842994452181628417863244108077484583409744028107273000277778502912515160385149917624740898953794284482865333440557391851461125677319013317823685325344123250363308104645566642755461001466336982332564519519731289434408500007951508025770009229035641005841786764833504440818472825799340075210036689656927509732184002659844812684862608281065403211309175676552736610870193320649317915754730348026871536136200502523031541585727409458116766716386509539617221707706017569637285182308351, 64989795859124447347362243555068935921093548071764389731545714167166420232739169726772814596049535011810417895638546720275427694783753032587832483284567810354883537302881634787424423230825213347615905305939806083974040614277795395330175230854024724153512487422051549467607794637736717436518914362786744898243789898902909616972136144972437645105911163058751234883829046083045849668355179140703851130939421085759610697792670905235960365123692730965201353567220966165116496933321061033317042004851275121327525792558529511032956649471, 64981925466739667743474863109420453067414677985446802053555554700242897748784818815140752726405253628551575209259102781154923241194732709067845186346138065270231127258327970705925564288932431871094447411392661263373278292216937758550195699251181048637510118294019728919195907412291669030140113204815543449415919346693345100506863024757303385173622979694691968327251154808603268643085595036795770324645142818907118173436246325720473326014784466228281550471603518405020695209265460210129444611256184612829366461292711188424820785151, 181950891019472945618707447339092871281171997816063708721519028003026291596209373398754452983051860706844256618130951387528039969106076783822191044145290735973281586762010726219082458194087281629871548671364262663241428826360972998546632025279832538963965896176942627425589561665861110681344951853381387988909134602200098814597441475596303343174417853756301599483538340516936495427291772913473711406943414098980904734264398669232204270439107980632702520270027247578825257754828497956676660790136546652478626645458030369407665963007, 193168617017815222643383143701136531086627333491685828032489438873960815509299051986370680047781706607655059201305545888786462886419165570176877697665887990967834063708218866037689099912426441539057852223437686118358279902970637377331003901262670328030500708421281909954848180054550494682723285348789331446842330402650806123688964139100136159737057327465968152587727191726093113974706987422077392797920313307623073383346634423285446967752474107283750073998053079584206712653122117516786511617516221390948176464834187042234514276352, 194834630347593221054516365900242681596421926819470348812630604975194798922833620441353061743643158275893135876285239234464591718982317715248342991233904698540983386489790382753597878529743172871543792490721796073696728121992568898246787549643373586907549934585947048113149978950767700100003168484546660016180880966146005548452401300632587183751162190033849085608135652687300273731867090343731665141337508072543791212522789577105691735005374156710044819502745132378080836651767466803585295456560750619393392751675418944450689236992, 194945668984613789157500786722388227851291225611205259711651558753003941534737025434174092778856365863823513771086124244856136251526505467822082543108941683905664146989989053678142743840996217993017519435942911570659255326706780622027782281033345974478955447758671572852115570439022198375173204854206585944290643783203665650310409046180124868543071578163019100174265074560390687930069606216795200434798498210373832731727422564720123949379776839771375268968337291270294433094040360844398437225751221736489587763679367711869141778432, 160284971283201514917369946557242976646033597899997111575324179684907542813644722911337866932797348250070276955144237589165230046729970150193368397722738671725435411625335937680938029939417304235307550950455939105734302820971914296092683469594594578921068977266915578551547916332047078624220034944997638223952860511505464206863695162692535464345132224654260385964397916130198596238933260807424173459103069507847314920862248257725346844274349423435299391702496888002281134740881727687637091318856951346472903813933537280874269114367, 164624501121605797971448234001570145578364284157426885880871490830425830843090328034322583292754100887028722731141811441287210918535970375357865507384544582996677849926834723372203451424093953144949046185865902480480427328659195097352208415401382882617184973065217311382719976078221340547320001835488401916188346005309318493083003014007316568896510686515077265657850519329136900592542201817584818572966503501985430477571954667425832311473307311973740839841444009016045869246848841086840594992201043418052174974058447597826329280512, 190106352704104209810688850110397552854961440482994835050552727444036287215126151670768194913059748055594638466749161229670683388501275410913337384225674566822183362128120481266364072047896564028188350396384772274063672419021385078540573592668771809082056106278675369874769048516240869005745890000038796426238844430011928377006451866413713000524362758655076600048135545841920069469371641752197187033161173564599024807152832599283638810151079455288438315495819959661256095776786085712783845974356753232598899427292588818526044684287, 194945671901232778555722158260874966052324331131919294499931072348471025127348873109371707836177623543122788341318427974558919790439767660136601473468221650740641440814679729361946589083193802221236346930933164435081740532451280186584617187907653925164695872309315982821038599366627927563658138142671285464571866944929286460462158492576162508623668089149296914386685806501836374831476929361545278752525789261211730599918535485364768764226206707595920787420457276089598990743272124648547625596122174153764020193138814029179106885632, 180935424490868326355411039544179508725943169491289138538938889712445822080923884578350067152769875584529486428378231125572497757326367629540158187545312244694481400659054233466766679131712517941582649635906921702124914513980019257340091550179261422853365393268682796281078949778980857196121878128803218790847765660933061780075448555266054540243637542930264968876582210210639823395538609261030882861660998702301027585393870831823203961831338150402170323910598169495724045925468512068079751050565626129346573702504525521155094740992, 191129751596657406595387793008310360693179972824953046450231014013708316604569857418367244565279734770467463739150993428250802031570365913404091112645792033255608619866691427275868696448974120939478651792182558715652719004805534357332518509415435510500978155895848724342553308341955555101623050812124979337509902945697848733086711542591800178665455858973665130204492700109064313603144481050647613323957033530350909607145682150008905920640992873614364248051920944064079516634744065391413144614263212354183865365637744469147199209472, 193668603832948999539286684412070316580072114824792213497707097590450698827334162678609334074311369488579968629532382644154296071127983674457815149579022768682795610240542372904873507667536876876364994748646390309392579760915806105761027613767943595745643199417488443131747724887142941234790186712794549989609713024874266711930060499772580160808021496692451358054564306292105618597442192508986369802134581102046047694773959098069620879728209836607411470889112975001744463302306599682649466060251814461484028679513632001167428943872, 131233122122682393027694132298184604675915503620408835917941014878266732034465005785542300672924957361250893537838260963313005091539648561459803014909059616696523393097200436454199041555547783040660606897618770219687087663709089004427627480643743778319852469331025651405285083352411648111266469022255104655475620968931691207721083171987353894609909624792606090095221838926556055432455085267295546836738938606045289142587948612972177757695726414449155344250124005482762164562519584543358412521614635983886415299980085584866289123327, 193676350282124919861124048260628517548482378437015161538254655637066641622270045160118149552626491775848106148447788067139435873726291964091430890198223638025589868454970224598942439807963474339595990238703071366527642485922020389017264404352233683218401481001107238528982809057856771060273567758230935484665585547883091492225615004712498138631733286376731561527026596532779441399020377357713445195330634403787456255846254312179001398051930320959884887293816891535564839425210984231119273789443358780638663488011899293834309271552, 190582356512612209356726913595856453000617038576647555273450203472960282476136028372191732540448734246519803231029073614150148769233604595219470325245107911843083168637140914613766580224272772980327190472751660832731800481599079798802226063634687025904070170897151123634283848200874356267825856610255176017478430305296295116131555271774952090275746854761664976612191235762126030609956026778087096140763701119140436372821780071997878391448269936271646514458970425682263819870519533875746575208525034424290403153348593611300340236287, 193668417918168954753628812495593767081252043636889471906681359740159490392783579469378209140984697576254389213532794083139657561019638799109173254145738261452609085124082659156658144104911030160200899380825911118444004785757918710348869697166863300777479413166498282050992804381665333215293905152381975816500872270137906468832039129703167457224670271034066123477625904592943588656869261599063314716257117948044889500839029621410574779761334625272877187519257172918032034904064958308786648854965708757657917279723204246174456348672, 194943049650156005223998671858817130991660107898085819979140061336684517671582061957970752028647328480426865306711968399501282863832104189398008344744319831611425283571880116921190729467716116181238741158031244261874034468233901656103545914173365602508397949955042659767862600266027275343399848190344229157008787969072959138067325480603346977183180859640300824273806546477785900375357269717917167335881756843051391877294589751376357104550112604851130638816832607776960850527652903955701863979439029202297792807533514734684688351232, 194945673036113754116397860124457369098025206689396726172108121179615030652923928934761418132797916361496533426118545753071943111736260410854322846522407538545072068670173603725031560476573723419663338521055764853097399542852673355549209331762849435256751201639280507287669692841447563120737812539261830399489803880350486736185339216880517377593225424553835915955358736696478944288909029112043016926713394254194805246604246647648026961938234459103536468377010374772840406154304808078765718485478988003553562730455121947390013079552, 181887432107884325447487166515097309017254365678594578984733841770293812602943637981197142407547847966379815956938055894531428518791025998152424069584178934736281013677095100161571695484464935845860329788640698819461170639135408697863396492111091856497393522505634303800108549148247831720281811349235977973326937411501711096151230606364614063099168688525804019915156309819515970957870709546811588040607077542304493754686717472957180553491631223251628828219330365222922993478230912924980423828978018961675727989839574081611677827072, 194699780160467403190673269149252111785596958527348448121962084230638281062143932679043776770697131202406199471250336311846792387062834795700088170291542120912357168684344677381387507771795688080519952364934222905663679474138244759294912041659799636666083640534416877538914305976706709567222800388747826270326200379947385341484532742019806416556624672007960389113796088522655712602572089034603982316479981855129585448554041690803027569867777361455696049034650194583120017462774996902815432662336856194398355324376018265675296407552, 194858458425235627749666949861987109028527717402338396062429339454184679951066701757808907365011608372288231026899173137840760764535185905765945922599869041876556355582710361483200308472955860326575348799713212380272420771395136743571693860681831391993875205754519359963238957011210504759322846381607788910557512635010947012828639522658903894442512323289783204041239700557709965748217629748815039806581343480166990303315696470238839532117092092968779673934953463076830227998290028073069856184052325408553522070223770600433225039872, 130043112601412394162598973584537354311776508386277035360697324805956743881940314031983456604452491883937981627138480002114341639708825600694470662360476254144273876824649353085692771114607260660313506706701548823016767507264852203773496303228955736264817307784836267006498084140827929956066552496714155677376656280720858522082749415816141960347188858331313533638869067885554856815879367371531183600924271395665982879080740931866172571740016846006068797708582418709895764657607683419522357916738387947132702739194858475424409714687, 194866359803394918726219206974275767912621373671146962095498345709376629774794736913676993621098957253161018059147569028338099325557114924856763242746807000577839384727521307967448710248903996719943090429620292763197962642366257189671395581767021725273436642547296622927769808269440489215473484283771884462764550236093924177863948760883710072894454052838024117983379367573780640015596095253477808431145301614166762519353461993285006584007639889402971433835358478308431239330122885354955328394319606817392376048797126403276188680192, 193676040424150790965601561071132296532874962340901877138736611602099036209357491047854331407378245981603145269515925084739836475461778688403490966910403057890256614898930922833488050172570745522928809461465557947335578767231301922247344277811155394472194649457094886361944545087918363506818515835724632734346233402820834898851130995327399617363991704095524543895042366965372289918139014382436748084700199193047409063500659148520216405281592039083833989767256473199084872968410218296663483786745566230485902247453458516572469460992, 194866359803387531140126506312240462728380742888204913681023198091561038419466488150131717031395164646125356206881686980962897444139843108083226478514460599159483673032248195782353259884554345763549401932083577995586857215605351048588405316227743928140836121421601205895323078474534390923352946074721001825266931616797010905451794148982758387986178863935156110830994966847754994616015747886735777068329622761584199687825543944975900749730612014202429384658304747567953844404474293027224991587218188176561405424771455114568974467072, 194937782064721402963692300891981561858424757574174808233410822245100278692648871029755545584391624297868781853390292504086525077428999387853154640801258793422807071938854894055088761859983792556589372403117667184997743505427092119425738277142757245077090672843654762479806519290478017900713115061602087213869175314548916542985222396387443981487403165876718886413969702284422547796825190959303342494716237322106585620954691434884982959474432657362030831667931751449545106256863393986265107043995120690292537237835058391927522066432, 194945673113033300513597153236054947411472918682004817687345117875552222330650054968181270128686540816807739218482423023673932428370416656919112033713139106464742239853817674938860754085139481390747974873329925219927102977407414311643854126723273179893377162379962649123020317403742980679781645177051836608722752450664284010438885354762674277057559697280252138350444158836738145129885353956478523044859738110378503809429996068498191744571203248713244094749409873010635036826315122377326710159724499824809718978476453315284851228672, 151627043919702543354046710855317182927865091394589711900729650190191551416018391157337138531904172522720593464971343511459573307848021747506059333285426633425751754840773159123600494162152963617495668462620336091230093034927834882173279301685978108178985792822440821848736611248816399657076085726691650329437126812282305143412291602379618508704564243511171921472722550917917692750652428158420501639456187319592181063342010803580837853615629557793070639506894951036385309143273375514364237705254934529498370202645394211620475895807, 173282428485104769534771469703495939296532790662834285555466020325141822240716659788323311693647276614378406221314705518992867657417918778045174571821856621296361506711397501929540987201358293762760928673701505494984637114703274511271612583309999353359268157509692068085531281161452019514463951053794389810704079704532477556534406574320233524537078667658165730149525884541417804080823034466588490392613385690240564335092192121570341302132027177615969592037045945981941694844457193260113448605803060235026708585346590667080122499072, 189598619439809287765133346874976176761587657103549598373737805916561643812811656024111278587622548101472915224138683146068114164028692650545857720158031722601138980771915347075301632881058833140437589376192816561116520689591814349020293620657764048159356375950240867304393065632666891898073098684902231266000730633977176711021109811695826176488258406739803378380478820342309724861931868035390410885289079264083530530781924650768192931842765838734040932432154693529513010719514966538519698406712970099157333507516796221873268457472, 194945675790058097753350653645523950320368471826204674217637090475760469917498003342968527912605967115521821101628166280829297842324117249889293380613928273187277832580933963607018382739457247858861450257586834920978387473443946272660397063740064526079016438376841862779602637936768899814971382527290884824946831160563447540664491087770879362064463437131000666669913449090430624033353360221212049842828843995662261090840019379557628517354779864695314812023283922517023397608944405438008884818747221336650377260392688109098979295232, 172779962806237062163429636772874827152153726824358012209905190271435826462007106306336325222761988235779104579760021283429854337931169002449011847464928413845579625292944478419485065277903235543265847910886412091302670921319607177346149982790322152735275183166950053831899462928601098871720939982145810353518055833121148055492013404824726226246455591413852266222447724654120474634622070656308294199184262967603550550460388597477266851185278786629476635067236721098476707268806428842947780176421249998172447755893006046944708001792, 194176275125657960909048931004034814691413171924545251391988587452310530773460046019067818678343471412295493919075546588127187673648389959815950946067917178578800194919867381364959609344515643148454745810434901059634645258720320511226911879117869055478222188787954975707652130730616554782316613494290913763004382778593107258695855757930913529945106652505619915694184333229381734545871198096959824461427104279874108430645179088808762351274705811069034502173396100712901849403851296381221310317627022019738720437441320936342690988032, 194945590485483283961322921383996640808867747466089955056491811957331032943773365817462792784111844615543117325373012066701342501979484152496114248999208097090641126830162871480134031490269354635481377851577793204837892462058362726736370774388129633739969695385241527871513180501292211286342860640678674095768491879873652442500323697886915414210134151663103753914468691087430599257414143936863739376491861746535427722526674606770667884559970783807278599852017808403951181335494201010427218083455240584634046208181429346071916576767, 194945683079714349209172713010702668657349755194825367082698084303636791934995939063371758591738203912640573347143121477034575046785687636650179063031449427175658873152743933432092702571440563592624263625663486573591611237013223066806976352870718336847634091575426127395547382759822060003325934231426678805292259902948923682235863569368173599966409039047524768765204438753120296971150390791483760277346316337779926772365129102496169927220215114641753694214016056470375783774361276562282135797717314395016862866071510144645247008767, 130725388858387470982138629062763228582541720240963599241126093350792088632150510138885384347487757407129170295227782879710435867067065801092323350841416772475479011740995302263136602388710052152909845877426814506739935934279518274907347508632736017397152739002591148834909100468837671003593677707118539495237507172896939541735741117269467070573805272877332868427565113426945710825015311550488770688866844305529794866217040664456731879387412797894757961186458739351019079505248465369094264953970852850444849380204292988213512896512, 194184083546419841906679551496049893641856161816460398215069577164541285024584540806775065878063691729969829391058266150742005098198874724458910554265866482246634249811175358790004878974801205227346751258895027079474794215351591118537544376363241444141101211329541741099358791941430748167946359073367500644903699343917843158210957059430384962667837638292004783194683322032389786006460151074520221343202728704302950532217162260694447276360243937514282270357482157667307924482482103405383421357087141914080229407787691890487085498367, 190550627056825286857209473845893977052898853290855038819532757974409634334831409426958353842400520483323244752698507915027044925493351019158123602196898412642938593789956213770106649233811251044715269528926593678452776814747203789543598562589594481803384505187192374823422665001933866422233031905334990448479902384545826027096891862794385699343789552335342429419052919951185872424263968321171116064235158104086996700074771291902169523503058911583499436740886889256711958272277367395420371185125362931486487794851844782329851543552, 194176151182471264385277016393050448358866457799276756997971428885449725150426323879580402056125690137411774308409154214117428666909493376250189682445727507092009178175560905532816033636098412004345348898554581599002261941948395580952139934717148858832779664620628193592680703589607288838028076020433375112299066135025918015981104647125440912936513153446146322132252545489719443667614217708746454994717134831583685479577699115690908551585402975604579775412724418688822538557929136892261349703106208038352727662540296201579907776512, 194944103167242925676059946052184244818307177962868022328285909155001365467368700143613793317498469316938481997376303578584234421112725149706979085532932039249148925898485161494411122989262580906168614909013959677249292660795263563439107441579487273994659405377320239225473816461137126831937194816092657545636710499977767657083746097446527576322336398393017211845773915316458570891063685469639932304114860747240353128562569414674631933565248594348950600246612779042443999381810805949589215366527810904698843921473206003236121608192, 194945677151915268426161495881822833975209522495177592224249549073133276548188070333436180268550318497570315203388307615044925827879908550750559028278951338552594586007526612842720348411513153296973840165733955422597178285925618075417907636366299138189482833572799292139559950106552462483466991803199538746848355483068887871532307956936105204827932239616447468552320965324001707382271879921809335651853969987241950666862872774297538354609213166504453635099702609885480305788981970732628321295056743364506135962725970993960884109312, 173255966614745061709467700258333727297809324918010732432802666300359821723016983007759862850150974426704269344039933667909319718663498186755144788484361758866479431801964911766887573454279444495404687987253300649970798983897301897607802453756237369557289247785425807591414262613234586133800906592362189944757641708405514794617116810185965315997839687520440642786503414574326435775206455682198203306786790522144962116129336070191506432482469267612684834030387187119484431362539877005910509410589531189863951481949010839719003553792, 194945683420178641877375423569777389571060017862068596584351198952979993592668455810988671680724291758152696872583156810588482043174635461865495474947705193516988061509392095741018193989454539952152361102700266698996308940133641017496353996027276989875250690374415484735536710802267950670449836550403842285767640983575283764952817786659480060657276239668886469235806317811513067808380020716633081729602597835674849166370842451181147386533823440094038407393814439500726517927913588715748967378506654257115714434045058503375824355327, 130011383145625471663081533834574878364058323100484518906779879307406095740635695086750077906404278120741423148807914302991237795968572024633123939312266754944129301977464652242032840124145738724701585762876481668737743840412976194514868802183863192164131642074877518195636900941887440110473727791793970108378128359970389433048086006835575569415231555904990986445730752074614698630187308914615203524395728380612543206333732151770463703794805821317921719990498882284343903059365516939196153893338716454328787380698109646453921021952, 194898089259181841225736646724238243860339558956939478549415791207927277916099355858910372319147171016357576537478134727461203169297368500918109965795016499777983959574706008811108641239365518655555011373445359917476986309218133198930023082812114269374122308257255371738630991468380979061066308988692070031763078156844393266898612169864276463826411355264346665176517683384720798201288153710393788507673844629220202192100470773380715451952850914091118511553442014733983100928365051835281532417719278310196291407293875232246677372927, 164620287053258116163203137228101690271776003898298076484288099557158439659943775291750418137349537540982255968484470724955404689413486534121982544230095752445783280620414545079321877337908094245229551181935040818979394558413747468009962305776896196672139151376106993552275111297781934593170615332494688360196059251306954644151290943948930094957259973826020628087464691159903483410842753722079991809013861404002419870832685030109246944212573214449067286666090308140995507973436218428102304196986080090787475675280764219428660314112, 194945677243462235286908099823324677085106184713041544400278829043941351775846748186503679877948304883491988482198638688546640350712262008418141395515557714816573913831932810545541263432387804927561701640703355659415626707074518375833278199096761205375140623190407158219435568582922498441176478361737164269784842102674014247113362868637573539265315096668478762052119135815942930665154958818490548849709280500671654181043131290407429904709580952989439693088661665194812848097650584470764569365905439133062931509166782800859058143232, 173286642553452451343016566476964394603121070921963094952049411598409213423863212530895476849051839960424872983972046235324673886540402619281057534976305451847256076017817680222422561287544152662480423677632367156485669884948722140613858692934486039304313979198802385915976145941891425468613337556788103366696366458534841405466118644378619998476329380347222367719911712710651221262522482562093317156566027788223574941831461758886926669392761275140643145212399646856992056117869815918851739401018023562291407884124274045477791465472, 173287691939608081167463249064661026227771981715649278403951510236876719612132241577137300288783319451827234456840186528021189585104694687490498946162943754684959649087735960602471820686066028815825752828745047934817235328101362390116658091296229480291976537263347098070794484904207075331559252782391184845104704091292641718671561450807879605047951730573526708073089738523891885438569105209929818878361244350570922620908262820723604996217668691199284208892060469995863941058474502053059495438966806598747931233552907767315947323392, 129963795158330942476088210625083929969114337904026699950056613402630748906962807232683921748455760583056975479607535012823432996306777273530092702794393761216408976048808078988656469276465862244069988500638860741468089324106885455751585345873875026062100707857995582476566567505657817545183969125988760375411392937317100638014333500123753713436426894094368511281885460589106573663139718123025388390177838773728614362451299663944298858220301356416377574234164810186560335511832724039522623146917973548838224202353199945181080584192, 194945677246476370412729969933729192255283544153397297506139057112702624749772243712976528477095688554042024206678514017629007968959163252021141202312889493505704285503362582064485012087045395136186608635682980844746640825524223937693306539122102435476153242474137307457701324904610601626356067654497279764729813579497682061932364676576098319805216017074969140340362974870228923168335744501983603641891734236104131035982903261206880297527355378992662657309776086831766668475897844734955063164140021215686854585638784933519517810687, 193597026642639144647098697230634064718585338265178749367273172846151042880687875888171511333246475850267555321956668700893671560832478482004222171996833886479339152098825692027053986420935542109581966635298616561802319751890065013163219987891307830135186013911971844073550060249585600158638057113643386223269065573873895309991284967328026433614846846807823621346812765331841002488733704979269957734995259405319772572506788257584172154447469013573714964101690363881454980195462438896268576273968358615655350091754396514762560110592, 194136489362728376778264340878053221943917937713358550912480687489991925779635239243607082946435682174621498895163594530994546510462586635206585323345032631318883819997488639246871806942584445889338337096852354196639600574932417893025117726486685932291171931076060504426099142656468045626965052686614971088065787359512375946175013893730866280258647031646226367194577722039557015685170719545869078089983819303912008223992466531960214794216748388593564629713241146077797345447568783960069481145508529389154075833068237299138500231167, 194945218655923194390007177551043541811227605090284471874440336256748616074672199399000542917458500790891958493373834944672065481762794401798830458132639082630268076597243443983703304365017661203153187115936834822940742511742587935912054941185969043803642122883261205710003339491253440172741444184532169957125099062112270794865838515280483504822618733542952210451386423498582574966517537442052271682244029586969841512258077293461040576051863171464289382936968254500014392286213290413705234482268873883711721571526996758172933292032, 194945681509822754165911227860209796786345856877769097455928708019211419260820690637915340176994038406354319438144526057133966350855535992993632632491762420913500780835312151908508476813213726108243783083628510143244002837414618367043588194181716470706492796796525064335679046034310591220474358082662994644051527768300136132487921916994962904252915926153330288949104501517849338892891369014503084890238108998703634053019065143691138652731425915517189458688435564710628434813934260601424018387550837276102978208659811160918276964352, 194945683442880693940244558004270220742518413842983374266479828500292228516376906185623631840478973178741568885638688394583863638450928406943971960948196752124090101083665840539337163635931928949957114033024747567923285376398212565525439998227947578356652109636432017383202557077711660117108994928359433724161070210103120360098278798268181777911340492406932058163593198774719078925882767631921295891480676612634446202692928047879835827612101196789141357027485005962541098559871430689806025909794606982375689445054629182347937841152, 194945683442873306354151857342234915558277783060041325852004680882476637161048657422078355250775180571705907033372806347208661757033656590170435196715850350705734389388392728354241713271582277993563425535488032800312179949637306424442449732688669781224051588510736608411890640753343681602047615375444599588600990141249860478934555335563795146235601961910125081176623283377553568522577585239044931760892754029611144500325166502114947934096346463011836152197683026323493679963278371280595472629297890835122444982013329823595262640127, 194945683439090862274689118380158661227074822193712537640729100560893863232985290486896741322433365769447038673241198091105298471390486402119611909754492824507610001408559289585371126724560988319994914796690071783426201448053362189951433776578437649332584772154683087799164985761879578499027651720663390489343932602861042603032829130587478683652732995160590803593414719720758510965592793632667935327610150685447091571453992041427584937931894912433045775422829289999444233334471291377334164574197053645812403143297846723123622182912, 129971721325882584056068858319577651949109803014566312821289137911948296369844610450776758796714270157951147735562354619868355639521665283589519580211571879171003943799392385956088613430631772609694573961174254266375082473396998506587846593953400265622523908530309829029055340008748196899410704457975566084144849584456847363241995253441000936737365434105071031508055928624452270647743810751737826619662412852940865950748499568039769946426151234306906574291015609673318709949005164007004285335741037805130135551226050744012513476607, 194937751078924728832749322239235470275288079042857684634906532603385077286890440494883691428837178979147851950723694410584085325744275241961714324895711375551109317752778275097052867932879484770562023175147587319839647676234110886857045291042577195915730041801823060905212552401520222272129332322510474055996356932357935336704702923258851096504277477064266620114192506834883226183731651873271165412407160156891879447685703357111409209321505501102133657252925287345008294038725404767473400975316956959394943236765934134688084918272, 193673871418390989385685756040941190897548095931645273657911484299850529161595602370369817108270866278173713935119940586944255738948360292776205617754430208289769533568840707956070925639618851457408052001096682153879976150483521783521825516337829750309550997654571757452250535657598296969597458050587574570246944298695222579424318195889434841412074379358901303066785551211494616575554618634342226006115779475573416782641775462870100859080917659297053327215067562069637602498744701979816559802797141614320254873237759632631809441792, 194182596228179483621416576164237497651295592313238465486863674362211617548179875132926066411450316431365194063061557662624897017332115721669775390799590424405142048879497648804281970473794431498033988316331193551886194414088491955240281043554599084395790921321620452453319427901275663713540693248781484096252514594405172307834833830867711324936983551176872976226561393567349184137263267738912439052656131346064194750073458855131772016996817576027567647581267464990706918829538141810198271262805799188353018701958255169860049829887, 194937751078924728832749322239235470275288079042857684634906532603385077286890440494883691428837178979147851950723694410584085325744275241961714324895711375551109317752778275097052867932879484770562023175147587319839647676234110886857045291042577195915730041801823060905212552401520222272129332322510474054515760301974721401664248546597071163283522837327426758311131167375776582032727176482569716317369334330753773970262389165236871300345553812727969689643818292198137170401971682580899510687096958383812254002518045985528455626752, 194945681619750035225297078945550938286931907055449504846125261115210786545162292191630994969428031097002681154469391000137961839860169583220684409806215526046490806499221466128809898336019957246328626429944252196492753039697997681938739418635337803802247147144330507143018394237053177974082908759796618577338722805398609378827987853576454900414008317448861732402703337615338477244190611588955671428657009938005731115528395843435800037850257922693555308016114251068559670421382505839987561745594140023374634589817668718325558935552, 173287386212572630485648054142870592598401355673574061316152362999574047162065545367819976582358527609727190647970400479383227926973782120675625116709443480768002176483656535215284015538047539527136805148914283920279969785580271722262490359338807219176969124202763030238995827961968967695816170469081111641021958833291176830654180261051989683873389968043408657529762899893399650578054097616667649485964148853027886230614413322712036288714396718429560550836440114713354867584094529622824752345650594837710173538512277521282663186432, 193676340560061621867052809799006056878372026701301712243989610318843029646897219576126099361555632844850524247673442301463490744015417989709701122333957081908998889039334638986262955667304860245533231922068895151786025133440355173827814714771207180932600065832292538632572712632504340431990456796681937083728175008797688791719783516725706005029744916422472180818957490061293818394329300208546517469572997567661130028542544576696852015230497428211399825786750275469531317261075271614330941933241018418422298140325300002788707663872, 194184077713181863110236808419076417239789950775032328638510549973607117839360845456379835763421176371371280250593658691336438020372350339829872693547306548576679662161794007422397188490406036770909096268914521350629823803862591989423874562614625542769620362228252921161512734086219289790976492496438101604341253020466601537907458166638309682506644616319449154769841858149498412203645504785020064707748146602627154795834936419405157646667384201865191233453242188028698809184018671578056348723509848734750221127354966679361356300287, 129963790781511236339024783836315695501963199189791253661999552848638736554013352252296692198302966662978629444193275290217576045115298891032902663774795047864880841321855346078515408139658841064957491888754500936391372264698163991670825007507297034087756662854002207216819196618288060979598787676265756274631929032800093538978708196136897391015986452065781356527493522486013498995307456114296785553786146912494688571211957704304261008700017135064634382616417004862694491080322731509141728858733480248544693247166571558475889901567, 194945681623296076549793396722497426722434682867632743794196117666694637102721698693363758027248482474120370242092773740234864920150641634518331241332488206857232420230315314974626073223852416315299105247567340649823357884932945401774066877488680427450497287478130682717448695791980358191941249104220283865509277484014689160967989980562954642225656459103556295094754912973321997836168006510712206478283426097338056827222245220846918147047639600344405848927523892155632512907407837265335957452324514515980385540825413320224708493312, 194863726010677617596066021490857983346003698509191456222633726163584510285328141449569390398971105161881976332486731080630720432355562524084336390775276481483530278911008696534397726445037834907618406052163504224759817160962852421332491763251717546557783003991602674283741767781665860494130117719400813491194743908831902880322897218775758575046565205956233149053460945477098963726330055874170896010562541853694359391183512835039319511469799915658421530260908050144723367194728130370236949926597652561389748263947898231897605537792, 194896508983551460547644735434187573120368953859766175025697019480452006222419398580445810385870459761590151501481631958836775833376437060454653854612098188321398496084798441951278050957045821568160200746971286794414099020376090337926680791702931762144730125123839002552214167175716201828260289050069427448821194360487180488373981244599505565117678047135272083818566630126711792427728530082809641055324188772936760315198501278433303208430146929844388569408771757835758377647128198844450505337086105756594714736384338329419527487487, 194937286291974616868604642448044096528237901073100830657342187977657056200513982471805879095520499198333903410724723008047489050473413053590109586312500107475643004961628990726514459026314867980151784755596389342468210238339392398326650499539876458495320576174347658203325251138971758380127561752327343884542861698135225695962164415828036126295826504085127037361853961758998224485625880218099357338186673140337925954479241740950405608285416093970742497798610505904353963661891036240758393010424847384806244215910187986797746716672, 194945683321849870983529611879865387328264296903404199920136405827459054173677413023357262723244692113493443213693106246651440379286754206091163542417102315202465397424268912120573844495600310352158458889026709795183078752472903202895919668239797154962314507368414782869563140602099682546086274083155956899204968541116904806029008807096330970005116311702251824587459509447428361393340174032092495249336766417522072728576097000772492452593463195101800716960816491449430415310903722437100491160458182561774475330326430897535086231552, 173287696070539371795077840670331508429768140986745297301195259416726061219649850716538518137902980796936489674636381414407625443821023579590028275764917659484979718344422724795642954809090617387410297428615082571860928077510084047949420220340607710790575434621079965373587362137001276957150684182536531753843692359056520151616509658536136520232856361421747668009362728734781156659355113225202315233778905211185370591432090438061715447207707125105069399185946802309357439115246703229550205541246968747031964155045047009837288783872, 194945683442873306354151857342234915558277783060041325852004680882476637161048657422078355250775180571705907033372806347208661757033656590170435196715850350705734389388392728354241713271582277993563425535488032800312179949637306424442449732688669781224051588510736608411890640753801904064743214754715300130059190926718194370648831399373078408251824346258931670464936400102607599597035348215874906047211661255401733721211478475786297749357352223502765201435875209719506027664554137886828313895551177766953710464357197214205400317952, 129963788961934006534666323216578206666120098997382671604190989632856736495686393523582094974776268565393092652913242683243779208232283935380798708391432904016378872163777932698899768091928979386693171600833808785902550199993802969002442152307307680314202361821396281522377251656466515106796822025770740011562612220479802264338321153988553558210573204647245858418523466884867920166852153527784912275605056406308950392969664015529134978659704156813359689152657861077658281324682909834057443863897011306224658195609241972637326901247, 194945683442873306354151857342234915558277783060041325852004680882476637161048657422078355250775180571705907033372806347208661757033656590170435196715850350705734389388392728354241713271582277993563425535488032800312179949637306424442449732688669781224051588510736608411890640753801904064743214754715300128578594296334980435608377022711298475031069706522091793203724968574467576664623309097224079756464516603523795005464538909622044177087952578595680542391283035940668722663047658940420242447160983458300420592382742906063271493632, 194866349513891132951810117580862105719660584156694796965144775975581015036634383416990088281717951912976563615973164373405642535197994575116172788355447500559033091384138785173226740411555422026666836317924816339448515784683895389999649820258397467941607562713499660798044165106678240808650536123927613594368171229297921339496526910744740504807687015181495236490973796004973732282188968229062011618293862281548898968706896676661228102330193120900678517028627890526831490243429978720298821370375218415010942968120003786849011105792, 194898083085479569761091193088190046544563085248268179471203649367649909073203143760898229115518567812246903871573491934501729095081896291073755693160200799766700183568676495134575459336956373839589258906428074063227318194608716119126975625906939714975024860356977194460795605570723630016972540092785507510725250752766791563878159059780894722974351132670429336281074340443436653561243877495744310419962981029649484061712531583406448362946382852989742761469403662065023251476349307854487628203352645268767431558887601662390370828287, 194937749263129943107853600581574235770647939716777890788373549709185851156626848701350708133652295683821183519575270059713651774504430474360433656473706757900731736574534300486307814432170912765866213626024856186236804113113694098679678391952819974033642557125270655823496262431621001965042929706067367432161701813511581894639863773234327055077200941007232111615532700087446713054306864751315436563080435568782844703453956536530742418437250189013493730757619889501196573611661950655475193853444417829562925634293500731789171228672, 194945683439105637446874519704229271595556083759596634469679395796525045943641788013987294501840950983518362377772962185855702234225030035666685438219185627344321424799105513955562027453260290232782291791763501318648412301575174472117414307656993243597785814406073921864058445351691775083268728138765155759897379950305395667084624762788142499356193556013978820343420169756610086035647326992857761266236449434233198936789823946122731186065734546091651874168358564835658982732953666664098508098195789614139900111576929239781167071232, 129963789079189772998011231040942090933411885853575106153733979601922728265650768514212126753372527435418011816993098622448041063170559764956320604193516216158234899538614534533887951049588959267317004503570600309367883749096074238223936791724503768949673668859055420516872556406058607643979276081379938872255023629668293125393937109680365087561650448958972854174484127194049644809159306488550178292504739423020076601183390960879373712131975507803210846360199934463886848746732854061055460801634618358590082976859740314883407740927, 194945683325617539890806949517871031290985996203848891302461690913410645391084282431448323472178921701680987869292950408004399902095380760594913300913767038563878362013556126519253530313922298112939592632751241276846846400535035155220955093271473692588580281473077469417395336004209811527560760699106101267886182887146489574552761067019486945679992462210364797447764308265285852022316156136458813739564833586812668797250811964271805443615681227605829385183740962554440155240997714713422225509423376405934995811132244563817190653952, 173287696068027592523559615578327745787953674786448836379645069359425000408045271111144477638613494404811459904236485306838985761948605876587528436767141177244037741951564581863189830930209292213556208266132061584085082978801996079732729936986156685706398251884638174341699231868927857636167693105236435509536812758753260078800037759390429013562439849690759746249268822800239342638384852949613141488422484250575593698610836324501672791409095100141153034673133051736204544790749263585987768372940084687068062448349993370731656773632, 194945683442119772572696389814633786765733443199952387575539623865286318917567283540460143100988334654068398102252837514938069852471931279269685245016517406033451796470535285474505776107917880441407198786743126503979426420024880033977442647682334473698798433689804071102324201673379878268448317431525271256322948057512277416944080947388447213116849116157309075892875440339036101471240151795001642349166047821543614507476535483086435151152908617001959497434065160251450108112707405874697073344820566005417113060023385680583755563007, 194945683442651678771370837481175760031058859571779873417750252348008896501201194515720057559661402360636051465396344925952605314515502086964332269745458308155063038530199362801378202341092749301752770609386589771979017146810122191952741766510335867246035954739874097438488746906618955301127068483188821049548531259304689384265081266436422174388596337405513260296683176642733629560036761033265122606610010245443463364230612889698102867532515868649587074124360379701569130220485477035854975253316358415398940934559128149822445453312, 129963788965701675441943660854583850628841798297827362986516274718808327713093262931673155723710498153580637308513086844596738731040910489884548466888097627377791836753065147097579453910250967147474305344558340267566317848055934921327477577338984217940468135926058968070209447058576644088271308641720884378763229936126173097821619037249929600664694715418518954017616834174585387863416096513500404475085978923721607745897439412864194397412522544410303698330990158403830716253270423163971106764472010841731888804440601330777302499327, 194945683439105637446874519704229271595556083759596634469679395796525045943641788013987294501840950983518362377772962185855702234225030035666685438219185627344321424799105513955562027453260290232782291791763501318648412301575174472117414307656993243597785814406073921864058445351691775083268728138765155761377976580688609602125079139449922432576948195750818697604631601284750108968059366111508587556983594086111137652536763512286984758335134190998736533212950738614496287734460145610506579546585983922793189983551383547923295895552, 147290178859790072802786485561047974592566866481606421823125805378733810215813065742696049780518339474655133761503559558421805436676482618684819098803659454865449041456044267268135599315397831437025141340027096817246893557554221658572380363876840640962082503244578472016576742551747137802640964730087402128777271203616693401493117732268927587574564331708959394474587195371533793567339756145892489646804739800928572416066125171866843621264863362822577773046159597370110190103071884379627140322358701140236483186596376723061576040447, 192399084757416874467554653082969716479336323622392283385693760685841699176340842825645365147984112476878757402474834779382830737003638264643400565511938348063286708343023599308811145459117401028036619835272592300853914608662179604382189236060788304205529045094021219774131234730259835544273505122185667936929041307903626860829115443899213259978708319298536159650815164851886170303009381267939563347868142932463100590359949592920612016037656593899903499684468590739510879602171422424980482611454650432260249150421036102533248974847, 194779103799956872197744970510264217207614314090655884500181140830461675481390226332763053284929043431504581223874396701780157640665284186174065270609105073167785740888125766045823686340998445788730820217107035094194554921550653205690451590890364388315599368186399988571705233153427271854673338173267565891646374053942330783588602887156007563607156365871538862103765782224476370685861271356131569104576424046862470168261101452608728479308731513298148754125656254485684980525290452812546716054652046235721026548374082789619466764287, 151619142541539558584448103412010871451651119734310121660423070126091805914626231619696413980964927338329975506590006597274633806117456820028473631022315474015290869848325656546804367204030001745931082583944898324498998450576261365532082447831148876333124095466815850367982395093133366054865178720002113459221578216742352066429495092747151270246981662686288216913343191926738942448592341542718448914930680835799119445236180483375113319641468173909677332248462164274934213007498428235942732962615258361075860167685261676327638925312, 173287696070546759381170541332366813614008771769687345715670407034541652574978099480083794727606773403972151526902263461782827325238295396363565039997264060903335430039695836980738405173440268343803985926151797339472033504270990189032410485879885507923175955746775382406034091931907375249271222391587414391341310978353433424028664270437088205141131550324615675161747129460806802058935460591944346596594584063767933422960008486370821281484735000305611448363000533049834834040895295557280542348348387387862934779070718298544502996992, 177619293545017240086031694997765147631831015575817575633069865136599563440921985202964400445033109662443865924782489472030635528589457906866414806303623799856664220096126393785005882048113425943231455796294744768967836592076887734872511521119136820576171447087554417917691149858521281368899072050398638011363935313198089298453580444430924445667078579460378257147661240087801703264135706479116502385264833208904172982368077753284335534482793372586462458497781299648216813884658684394850545988699293624288595601395608155639022354432, 191891351493121952421999149847548340385962540242947046708878839158367055774026347178988448822546912522757034159864356695780261512531055504275920901444295503842242326986818465117748706292279670140285858815080636587906762879232608874861909264049780543282829314765586717203755251846685858436600713807049102776690927511868875194843773389181326435942603967383262937983158439352275825695569607551132787199996048631947606313989041644405166137729342977345506116620803324607767794544900303250716335043810867298818683230645243505880472748032, 194747374344169949698227530760301741259896128804863368046263695331911027340085607387529674586880829668308022745543831002657053796925030610112718547560895573967641166040941065202163755350536923853118899273281967939915531254698777196431824089845271844214913702476441239760844049954486782009080513468347380322647846133191861694553939478175441172675199063445216314910627466413536212500169212899215589028047881031809030495514092672513019611363520488610001676407572718060133118927048286332220512031252374742917111189877333960648978071552, 142958575188926349949549794818161569863870699160303187767098297315809682616256890692486255584264407502037367463061982242281944385959462678419443720210512059421268003362220120266659146438362616458417698818847454815991104059015694696524631267840660881127488926430047836005818920202856858613627130513310307831877161584023496327313602471659735789927455327786402601505724008537026626473634156638513489047776149341056324461092185762035147689387310092523576229657325198060272212316161574288069476898426672469018259455377548515592091205632, 132510387647390438421263527475843405745061558435031714070501909829491674480394208120015085077567336660220242283811214251069610228262302260907833339595344906658826553209147061744330335904393856352219977301049249285360815540968929789062702648935189157332724905238111670160136657680008583627266531658300372203212165208911155839117582732800638773262934591870801491971433270607449326528466081357069428684201430077369644808074253332230567139710000141509136731859472306278816124385559146349497203699603344332264829637570948776167349420032, 133018120911685360466819030711264781838435341814476950747316831356966317882708703766672001403004536614341965526421692334672179452734885021275313003662987750879870934565352195935392775071231587239970738321241204998307967270398500518582982620946196918255424635566546172730512640563582560734939322973436937363450279004945907505102924787518525597299038943786074713639089996107059671135905855073876204832073524377885139084445161280746013018018313758063534114923137572410559209442830265523761351267247127465706395557346741372820125646847, 194707712524427062091214855245304514844947608718945161960772953936453227969294522751556355477190821705517747332298271319534171640478123869069114188460200698194515807862868798916219528657022957738111887471579740537552869887682799508504801881614808917673305968931873550594262489021347538798017490134528976298414567357678319624747848724780866539997332941645296359972952642963373784517725714736338212123314565504137353239928860088782325853994865901598986530708089445449107925816687933400028643473654696093718459360405275058207570526207, 133779718988561595109932875937712314919013862865649296326443371859119669960845861653260693552189327358492506377456199924165039274686651931334733690729609475490469104984492152120013969320282798327923092309913518568656530939979854801819505122071635901564820711715135114348602544414132170758934213004289720584055857145042753507859957708651095276856857764597626225539161587047991882965613710510068189967154221770920245379450244240898483888705709420893657693493179306898883797867755999383713887362484500067606551690384462802557748641792, 130130368604850440691073210048548905016783567966768112956014529684871698175344824612897396940622405705594418462411652328672283324600656339377168634498178181554327520664044895007317795022512811591525776919214806492020175228080456187754440294105613073222654582145732901362562659256841147316866698607218474248494832462872451916358095289543844469634486545297798789518482653234859126145614191268877422927493148962970275230173101472542450676438925222110891477418284642532642023462440115961930970256405948528804052239617902089081131630592, 130162098060637363190590649798511380964501753252560629409931975183422346316649443558130775638670619468790976940742218027795387168340909915438515357546387680754472095511229595850977726012974333527137697863039873646299198894932332197013067795150705617323340247855691650173423842455781637162459523312138659817493360383622921005392758698524410860566443847724121336711620969045799284331306249725793403004021691978023714902920110252638159544384136246799038555136368178958193885060682282442257174279805620021607967598114650918051620323327, 130201759880380250797603325313508607379450273338478835495422716578880145687440528194104094748360627431581252353987777710918269324787816656482119716647082556527597453689301862136921952706488299642144709664742101048661860261948309884940090003381168543864947981400259339340005403388920880373522546645957063841726639159136463075198849451918985493244309969524041291649295792495961712313749747888670779908755007505695392158505342836368853301752790833810053700835851451569219078171042635374449042837403298670806619427586709820493027868672, 130209692244328828319005860416508052662439977355662476712520864857971705561598745121298758570298629024139307436636889647542845756077198004690840588467221531682222525324916315394110798045191092865146112025082546529134392535351505422525494445027261129173269528109172886846683491741202562166136429078161889914308876523113508174102523551371432871771102198981866464738828254235546062794641405112623694252812363952327307716284178388879488269519237911303600585974209200164879506795364889547395884309247325169712096783203518591868214444032, 130209692127073061855660952592144168395148190499470042162977874888905713791634370130668726791702370154114388272557033708338583901138922175115318692665138219540366497950079713559122615087531112984522279122345755005669058986249234153303999805610065040537798221071513747852188186991610469628953975022552691053616465113925017313046907595679621342420024954670139468982867593926364338152334252151858428235912680935616181508070451443529249536046966560313749428766667126778650939373314945320397867371509718117346672001953020249622133604352, 173290329863267754304370077146802250772746762323113875795772600389241567742108819325964036244586521798769024179696042433177807159148483705522760274084967780706822391703845004506337114159481255634325514552376943261715731699054848027912809437164828585205129854865317039566285497317135053116674858060483926680919628300072430633517203083952700762994661248483049434708905243532596554382883121082290543117138892174033625953198022441776065836106188561499362899295478732743392790980232140538534953348442736403449218620306723202372959469567, 194699780160478484569812320142305069561957904701761520743674805657361668095136305824361691655252820112959692249649159382909595209188742520860393316640061723039890736227254345659030683318320164515110485111239295057080337614279603970919397439968716332364984422222960003087584400669065857005403607702324150225832329993701274525844174625328419161470540712187471186883420181223789434036834057512385297779257209057505437682150024536271690886228418824105439645569731696853447497192365679227081802001810669594812982004788466286832383950847, 129971690336307159638709491035772958626890479008391425218746841757558116713686937362495929007669906340489180398897089293950153542902406858034024359460840135810359657481118884321729858138681000628295558243174570768136560856000526110069632784512626983135996721695272315357959083025321124851171627789357484603565283872865606139118536013742419264386202194341834871839561273184061759903824360202208841875095185967937650190955753247462473461159764227800321794162595345972281983072688979134032547027014061138310684260913119107476013187072, 181950897215880962939268385740651552360527182897120809689097373199523691040478160253174194641287041635061632223224066788170496579306477847131790184896771195300845258189950540786482334925148640921838898317474386770223626090615414696920260617155316580410765023902085053928448972207411560557912906267175732308264044932791286372633095705040116243314187583382935050116524426922308870357841305986495502984293423668776420937342017163116031466360346642885464001886615698958054791671568994486408209412631322295506819332614436363108507189247, 191129753416245717778885304621100807305384019191774701129752298656213703695889189292399756673362121778606493308829849106287401690579288594216500214377673779231644156567678508933127512043228459052333504826408323017558199209651254591625386762924341559973433238616997775585665347996136248412605823776196319556085349371772029192086740468048756756384785146571711426083086848411343613865861752114940802064915351238912500018983958684252695267041947314515382538050761590119443206119974569390763798948573494696918527097607522076142849753087, 194699780277734251033157227966668953829249691557953955293217795626427659865100680814991723433849078982984611413729015322113857064127018350435915212442145035181746763602090947494018866275980144395734318013976086580545671163381875240140892079385912421000455729260619142082079705418657949542586061757933349086524741402889765386899790581020230690821617956499198182639380841532971158679141210473150563796156892074216563890363751481621929619700690175095290802777273770239676064614415623454079818939548276647178406786038964629078464790527, 194937782068500153250108689523040163597507403049032572237448828757775256943048113583164521217881542796609819287388959736502287422363533667517209545646443118911753604071051776731411623224830256751961038893147270818078169293630583283375259100483350478402257228636860574576308809384947294320368408991128555536575922643949176560828162162957432768855440716827502779782687162275273736927651102422800150156974387041895095207478449677688705694587892507608718437381345551046045020915041589640445139284043933626214394527078865771224585207807, 194945652457106182567579681337630044712103627660492395911400981712023801176603221941387607454035905681127624539769736443207029531018019711373141937739688538507459481983408558136587620801876574033110830297664812005598505827487949756205717808745600920593093041971686583028218406515923066307091916219573288662697045866758481059450495516602578241419691349240778152970547593558865128822094775063211423301010515588959078145311116014400469998583340922098950634763549199209640907980918994809452704437590211198790696569100876714535657930752, 259165978027381304484443187607812518086735738227945197706308711267607959755931550995907155923173981557389629328315475956832493291252062829569157335287323133191056902121609491000633175247503456703398070686159395396717740245277812997226522753362436936448752001395968319086212370423484432002254366429464708672931940647280799698200296694770355369316166220525872313519133009124256885372755243599522019749616643306269499611904002845724683107509775284596090316666270337070973325280028217160278958619298740866985245165386088866227205177343, 258142827021201500747288073931868442913610634136523975094664741831657541612555289527282939515389557392284243277246428506271892661660765494209926134111585009731213677871651496655415702263260362080326563114122247876393460293037513578984121725417213628320715000113448496603831710995802908835935352611192120638692187203148416001694546074922185792384908516707888037478968168702733523100404667506438821388757449582496645654073999382238474183996760284118893963367772328172384784611971501174548265895425934960732739564713019062891009015808, 259927361023258050015314642884774898921200609752306260153713787493536902052086653867107466207004353168079197651963829498782071688293775674040599766398475076548272762396290527858618752054554374967423300366961842061448455175212659675150577206986604929402177961284341331804530145313332971416117062511393714078075801120777219744958319731245335162136209141102534062171628099491516337403717695924945510716706930251166111509601007645992427405529209174690503034915788861668697835893106237838294427290508605026318005653153020322751266684928, 259927577076463868926964156680422297234325294452688888214861756301583673031605991440895053091465858194639928369427418122892947626174917137066750999140371513413314170482313005746522317910620529200756700506495126588540465650107333801981990223445978569986728219061438730693943283916569285089077567556472391733631259841286185971007912764701604262234183878332849763490011510712337659502932206750630697657273104382917238529639456779425368916479314236701062401387018733165732766254697840361290789467123387765992564261953393354274586492928, 196722749867953552823198672969439215582650124977222968914945365744439232878783009148421860222880032356863740422237712947756466271899963060484602988462851914698701850154385927226080677723787067317250064340148523785099396276586693894802866360732502625815404031977277557966273290837771608323124758787793916721327117417526933116247073672939686280152914165937237029358970930825109482223063567727933397640563174304176221094774409086895968019144713975207098203854675996837785692132154565012586711955753372326481918080756194812206203797503, 259927577923834768931915493453997540003157359471526125343243814985543311892395667611210445295885470399125706970630016153299149950086844695280681977737307001650157041698826860564870009544284529469614744962752401117555125979563528303131428109687865273531702378577163178337609405764401023196600890743066437010164250233121803078700033085418063661376835998142116378203370121956675705878609426330970182178944287001975408388618818238296851000286244680526517177933976619185638876239192856313843501848219567826285028562292405861893713952768, 259927571727437832990493606045491816700163120564882096997378191215769299481119253902108618522205978381461824143935723823719496162012351357131387983334346144450126937813796714275113308359747646612237928062947349161989586855450445816382284916121297927783804032540563885444554903386664285460664075010594487792758054882860638601921704311916068726453544599308836670664812661962096022534630837026985402048305648838070680115669743846237116128676886726074470703618564266235432069273443958489850600426351620168591870343237181909259637489663, 259165978027381304484443187607812518086735738227945197706308711267607959755931550995907155923173981557389629328315475956832493291252062829569157335287323133191056902121609491000633175247503456703398070686159395396717740245277812997226522753362436936448752001395968311025077556952488089762499634440989338066466959435789785757976434809284653477809071674523996080221430160611511923362491992166445471761254261676667214420510813996876350342550142155028963296093775750529453120758396588438631450576008818905242812988066767928785536811008, 258150511498776685221146779812899155531506909903170627523728572977027490240646062175502770092891996435074859138562755694876951079472353675287124478687344641912256716018652998248317396185128693015109171650702054435601225932896859256019982278261865820338151498487708487941701758536604178517031292704886539474870571706013762663678303774440106566385385909699835682912176878817960213341002079947079191204334227909589622463033475008315682798902005454365558120306841258987872113450668231271682048879727820343853192222432584017974633955328, 258658244763086382438887684372391141993361954848499961029493789740133316353617055349250239597736781603267906085704997873229924066779480069201677671219680288970012520765404356809570736080665725815647309665967439683770588515848242267706242781351429175526052271067533816515836387539910454894581575114328143512693826851246048032214954640052468545280061868610599091851476283624646540765315469882715243601744549005754005335533094897209237229201461668041692933602605070939230240222757097986014811051654957733543679245610296269574428950528, 259927577923790443415359289481785708897713574773873834856392929278649763760426175029938785757662714756911735857034723869047938661583213794639461392343228593140022771527188187454297307358186623731252613977532112511888493418998091456633486516452198490736099251822990684204063840466418998146327992856507212341985300296598449913361421008125717568127507326722115518755735442502499904955930723304354747765505245655376628729502145943598894604141916299613937645996580298921940871720624249250812711779008672372735349493911149466691624239103, 258658244763078994852794983710355836809121324065557912615018642122317724998288806585704963008032988996232244233439115825854722185362208252428140906987333887551656809070131244624475285716316074859253621168430724916159483089087336126623252515812151378393451749941838399483389657744546134139765463572937938770668765570901774210827369291862380022097228792111915881566803519714736068351747036056762331482794244793128418441772144502596016570726073804697260708200308504758662617104532409855156749727868319624548002605249675973380085383168, 258150263612403292173602950590930422866413481652633638735694255843305878994578617896527936848456433885307419917229970946857433065994560508155601951442965298938674682530040046584030244768294230726890377826941415514336459299353009395470438389460425427047266450153054939834028531196578331107963681734122203383428707581094984188615616570477005248940878724110961223319446229376000194421101489379889199671323067673498007022800699432689069709550142486595316482245915826369725194278075119788562283621919686729734613132652845578296049532928, 259816524828554683632280002012005306041301503230955148303869739078261473654180630630485151788753448103312935813542449040555079912035505820358589772255361349485406038800224514964226174802445424347595111917986164390939674151918790776935765926642569079215200724652373626100003557432821383934311175840643868042728525639125832315575711333286893513016862214589525528650068986964624637979288397780119696656731196193283174690542279178012441514954715364258459158355300295968628471592532565875291947471912513054637913666254897615998872977408, 229606395602567260549211870113332770023243860568911685372110624933492505574437338223454673337864390714448522668399021247377699111589158480468112288406001233941100502237268855582831747696796204621000365613130270797723373358585416976041186792400578374924835763131643889369573554560275024381628009191585609944216587308672275033072342649347286975544839268748944795982300206421003999958837294342586616979380418103951979557258795252456068142622838659055548886150232188419711270044394954841736132254412642370957190731656844573566448959488, 194945683442873306354151857342234915558277783060041325852004680882476637161048657422078355250775180571705907033372806347208661757033656590170435196715850350705734389388392728354241713271582277993563425535488032800312179949637306424442449732688669781224051588510736600350755827282347339362292883386969228982136008929758846538710693450078093254728507415908248847878920434864808606512314333805968383772530372400008859308931977653266615169136713333444709131625188439781973475441646742558947964586007968873380012804694008886153594273792, 259927577923834768931915493453997540003157359471526125343243814985543311892395667611210445295885470399125706970630016153299149950086844695280681977737307001650157041698826860564870009544284529469614744962752401117555125979563528303131428109687865273531702378577163186398744219235855587899051222110812508156606835599697936975597716658051268881679398288755959323528174655666334676030918401622225878162878431205490344085151379494652280008237483925677488588700071215344334123460593772695315779709372582411205436349981139881803391172608, 259919645559886191410512958350998094720167655454342484126145666706451752018237450684015781473947468806567651887980904216674573518797463347071961105917168026495531970063212407307681164205581736246613342602411955637082593706160332765546023668041772688223380831868249638892066130883573906106437339678607682084024598235720891876694042558598821503152606059298134150438642193926750325550026744398272963818821074758858428527372543942141645040471036848183941703561713466748673694836271518522368938237528555912299958994364331110428204597248, 194945683442828980837595653370023084452833998362389035365153795175583089029079164840806695712552424929491935919777514062957450468530025689529214611321771942195600119216754055243669011085484372255201294550267744194645547389071869577944508139453002998428448461756564106217210261984365314312019985500410004313957058993235493373372081372785747161479178744488247988431285755410632805589635630779352949359091331053410079649815305358568658772992384952532129599687792119518275470923078135495917174516797073419830333736312752490951504560127, 229608502636741101453334418500066997676538000698476090070402320570126201166010614594740755915566672387471756049727691605543602226150400401086053769983225649216547786890478944729272534739889134070860113115095701628473889743708140790712309847212821717897358673976199048284795986950494727358702702443082466721472432370481976233279608652225698296597465454731141218944291438589738032368529915889034404806656803072159055269947805381462492441084216326489408478382749851822465978196669177611974802404376456212306789697396095428686138834943, 246934365775311255093107527213305037673477839464632873460011876816377919777754966984732892811652015871393972660264695129972363593518471018495143984650332753702007109644494982409805407585444832641161451976357797807214508615516811347773945608381875230975755714555853037289293525360157545952164081824911209726143016832714351179406661589000479186460315487599506258754516705325449698876609756632221195076578112134194396381044803536140882627545003522395906086937077471506590590982531778171027203407994813751893919960727820400286660296703, 256112110864347353554515089050205203357890803717933247484780064208035271762445862724218849252592926167631356648430713215621830057376261703679839705280067909724826234110081478304171890697751460514129554712896681981933939669799290492062183711738997826251022777818888194057892294239374754064316682466878838456480979815870009927434839552425929321659007405333253848571177800885975823411954321776160813559699102964652975061381744139401666134295225229507306017938994253522428531729808643581884532359302297263193411252020384687377201758208, 324909472404796231509679129565760164448036935883010924834482949088609986623742677800342535340995760226545506907887225959389638143140032800390928758758763652594579694009260992775498305816986780945666064390016769434798072009489750181820406486687060765839353168643589756324462984246454707030908898099163645036711894906101545683648918344096254134804409940639144031266608377521281476412989197780838837596893475283874345080359681917778471086993875721933994903615033587592635210428370466279960054479012159695936082140319574194337133625344, 324909379447406209116850193607521889698626900289059554038970080163464382406467386195726972874332424270382717199887431678882318888085860362716607811042121398979486431451031135901390624035673857587584016706106529839323784521910806484114327528386520618355271275518094683845220337465399578954958875352873090151824974486599565522479002968566856227506791316130838814563368065271164797990004328986867336189319690950468525881900355776831139546859033477970894692469594167211281982930586428520218292607878438490444077723378223297552155934719, 324909472041637274364699985234227917547108908017794966065176352509770141397689959441635938681958783567480173221657541089215551432892063846870672625074362729064504177773612197853349295116845066544726902480192223208077503296865666824184933106869109321462935671708279283369254539723929427671941948943621094861348742509674836762214542840048114413263066203515259829414103812936854495703740575841487357090174145541713024931738810272556641589519277808805369786831592415277706585369453504072073210322140512300826894381268304096125486366719, 324909472404692805304381320297265891868668104921822247031830882439191707649147195110708663085142663728046240976164877296136811803298227365561414059505914032737599730275437422184162000716091667556154425424502762688242596034837064206658542769137171605982945872883853925931343580589223895643671694540197359281877365688651138456981760608015912979078975106595071473035317603338400612312359525913993937254425386654687639047327422372338945133471491285401564850450891231720037492283972810185687515953393366324163337479261612092819446431744, 323124721502162963325051710043631067358490210548008774585903875934724216343902299716415029560499847219704043214503638312362380854713953599320172915133041660675636330182085628866043998535962613556377882541386616193636406322963735457673100102416409120628365790179875074590685289477856592670243359967289328666720428506511372541683885710262156199033237098941755567803417855794600622466699760031440619795171364184463194733760839967268710015146291631200702009676560507576050185409517614929443803157637533913637755322311416038631128694784, 259927484966444746539086557495759265253747323877574754547730946060397707675120376006594882829222134442962917262630221872791830695032672257606361030020664748035063779140597003690762327762971606111532697278842161522080838491984584605425349151387325126047620485451668105858366758983345895120650867996775882123796733183236608982489663333226885820858462733896971284238918378179297698623709236461865537782905776348501976802213515191800903715709502130889086646160805987807616582133040314765322755345666839537539061965779826321812036255743, 259927577560675811786936349122465293102229331606310166573937218406703466666342949252503848636848493740060373284400331283125063239838875741760425844052906078120081525463178065642720998844142815068675583052927854890834557266939444945495954729869913829155284881641852705382400961241875743837633941587523886833320501206311880222225203204708144006614737621281392299089654125844987396337445483316485558683760230939746475852051969687526405758369746461723561740522804235874041184571907390317177673059928913347921878623669907120385366687743, 323132405979738147798910415924661779976386486314655427014967707080094164971993072364634860138002286262494659075819965500967439272525541780397371259708801292856679368329087130458945692457830944491160491077966422752844171962823081134708960655261061312645802288554135065928555337018657862351339300060983747502898813009376719203667643409780076973033714491933703213236626565909827312707297172472080989610748142511556171542720315593345918630051536801447366166615629438391537514248214345026577586141939419296758207980030980993714753634304, 259927577923731342726617684185503267423788528510337447540591748336125032917800184921576573040032373900626441038907667490046323610245039260451167278484457381793177077965003289973533704443389416080103105997238394370999650004910842327969564392137976113675295082817427347944490002107170211809363687184100151253849124385288181916992420972675942572430646524361203942710867916246533512946064433388992138848011472052721089967640581787308709302321959938319756804142103052316372091486426696430791978691181767371258321721663215117079326752768, 323132529922924844322682330535646146308933200439923921408984865646954970595026794504122276760220067537378378686486357874977198279264438363963132523330990964343470385073393606291089268166248175635269887989846742213476555279595006064983732599661781509291244812721461839982391950688670786055873105546365915548619745071836108441198987011761627631755968084728140435303916844597608673927288713009001016676946988608892036835332823139154394940231829757645949777860646564530456260488148421953605914197097653807979264292657786992775523205119, 324909472404818394267957231551866080000758828231837070077908391942056760689727424090978365110107138047652492464684872101515243787391848250711539051455802856849646829095080329330784656910035733814847129882626913737631388289772468605069377283304894157237154732020676023544072800574082131312171175461808435243570518127528019716244478009303449931678875881699531271977888493397389517249961727469179146467245670735791145716508723932523887224501437748884085559472848206444018797547090671268995318143103829833114075435664395563064063164415, 389891366885713368570886561705310957787472727596843433838871197484783113223120195408202965847883294411751335731549143481228915047689590004859954954386141895028868076148056451875553899903591126683355252832060849146374385478850535214011443270450589475351400831955843840177770997430526365814944007568701628398041782903324362993340100278805658381424164491189850579404634816686234103688520908354358344578333074859309726888875827113659366266440978993777553738614156657729271673315716476760603786303431870278545381009107943418171863597055, 389891366885757694087442765677522788892916512294495724325722083191676661355089687989474625386106050053965306845144435765480126336193220905501175539780220303539002346319695124986126602089689032421717383817281137752041018039415972060509384863686256258147003958710016334311316562728508390865216905455260853064740136209464502223638257979436224541452738522873011561591058064613148575779284290305840636003307389885840894160046522502808706918143407069015802949923821766996300611225916580034855591741223758648841097897917971170077253304320, 324909472404751905993122925593548333342593151185358634347632063381716438491773185219070875802773004584331535794291933675138426854636401899749708173364685244084445423837622319664925603630888875207303933404796480829131439448924313335322464893451393983043750041889417262190917418948472681980636000212604420370013541599961406453350760643465687974775835908955983049080185129594367004322225815829356546171919160257343177809188986528629130435291447646695745692305368478325606272518170363005708249041220271325640365251509546442431743918079]
def dec (l : List (List ℕ)) : List (List ℕ) := l.map (fun s => s.map (fun i => ELEM.getD i 0))
def F8 : List (List ℕ) := dec [[0, 1, 2, 3, 4, 5], [6, 0, 1, 2, 3, 4, 5], [6, 0, 1, 2, 3, 4, 7], [6, 0, 1, 2, 3, 4, 8], [0, 1, 2, 3, 4, 9], [6, 0, 1, 2, 3, 4, 9], [6, 0, 1, 2, 3, 4, 10], [0, 1, 2, 3, 4, 11], [6, 0, 1, 2, 3, 4, 11], [0, 1, 2, 3, 4, 12], [6, 0, 1, 2, 3, 4, 12], [6, 0, 1, 2, 3, 4, 13], [6, 0, 1, 2, 3, 4, 14], [6, 0, 1, 2, 3, 4, 15], [6, 0, 1, 2, 3, 4, 16], [6, 1, 2, 3, 4, 17], [6, 0, 1, 2, 3, 4, 17], [6, 0, 1, 2, 3, 4, 18], [6, 1, 2, 3, 4, 19], [6, 0, 1, 2, 3, 4, 19], [6, 0, 1, 2, 3, 4, 20], [6, 0, 1, 2, 3, 4, 21], [6, 0, 1, 2, 3, 4, 22], [6, 0, 1, 2, 3, 23], [6, 0, 1, 2, 3, 4, 23], [6, 0, 1, 2, 3, 4, 24], [6, 0, 2, 3, 4, 25], [6, 0, 1, 2, 3, 4, 25], [6, 0, 1, 2, 3, 4, 26], [6, 0, 1, 2, 3, 4, 27], [6, 0, 1, 2, 3, 4, 28], [6, 0, 1, 2, 3, 29], [6, 0, 1, 2, 3, 4, 29], [6, 0, 1, 2, 3, 4, 30], [6, 0, 1, 2, 4, 31], [6, 0, 1, 2, 3, 4, 31], [6, 0, 1, 2, 3, 4, 32], [6, 0, 1, 2, 3, 33], [6, 0, 1, 2, 3, 4, 33], [6, 0, 1, 2, 3, 4, 34], [6, 0, 1, 2, 3, 35], [6, 0, 1, 2, 3, 4, 35], [0, 1, 2, 3, 4, 36], [6, 0, 1, 2, 3, 4, 36], [6, 1, 2, 3, 4, 37], [6, 0, 1, 2, 3, 4, 37], [6, 0, 2, 3, 4, 38], [6, 0, 1, 2, 3, 4, 38], [6, 0, 1, 3, 4, 39], [6, 0, 1, 2, 3, 4, 39], [6, 0, 1, 2, 4, 40], [6, 0, 1, 2, 3, 4, 40], [6, 0, 1, 2, 3, 41], [6, 0, 1, 2, 3, 4, 41]]
def F7 : List (List ℕ) := dec [[1, 2, 3, 4, 5, 42], [0, 2, 3, 4, 43], [0, 1, 2, 3, 4, 43], [0, 2, 3, 4, 5, 43], [0, 1, 2, 3, 4, 44], [0, 1, 2, 3, 5, 45], [0, 1, 2, 3, 4, 46], [0, 1, 2, 3, 4, 47], [6, 0, 2, 3, 4, 43], [6, 0, 1, 2, 3, 45], [6, 1, 2, 3, 4, 48], [6, 0, 1, 2, 3, 49], [0, 1, 2, 3, 4, 50], [0, 2, 3, 4, 9, 51], [0, 1, 2, 3, 4, 52], [0, 1, 2, 3, 4, 53], [0, 1, 2, 3, 4, 54], [6, 1, 2, 3, 4, 55], [6, 0, 2, 3, 4, 56], [6, 0, 1, 2, 4, 57], [6, 0, 1, 2, 3, 58], [0, 1, 2, 3, 4, 59], [0, 1, 3, 4, 11, 60], [0, 1, 2, 3, 4, 61], [0, 1, 2, 3, 4, 62], [0, 1, 2, 3, 4, 63], [0, 1, 2, 3, 4, 64], [0, 1, 2, 3, 4, 65], [0, 1, 2, 4, 12, 66], [0, 1, 2, 3, 12, 67], [0, 1, 2, 3, 4, 68], [0, 1, 2, 3, 4, 69], [6, 0, 1, 2, 3, 67], [0, 1, 2, 3, 4, 70], [6, 0, 1, 2, 3, 71], [2, 3, 4, 9, 17], [6, 2, 3, 4, 9, 17], [1, 2, 3, 4, 9, 17], [1, 2, 3, 4, 17, 11], [1, 2, 3, 4, 12, 17], [1, 2, 3, 4, 17, 72], [6, 2, 3, 4, 17, 51], [6, 1, 2, 3, 4, 17, 73], [6, 1, 2, 3, 4, 17, 74], [6, 1, 2, 3, 17, 75], [6, 1, 2, 3, 4, 76], [1, 2, 3, 4, 5, 17], [0, 2, 3, 4, 9, 17], [0, 1, 2, 3, 4, 72], [6, 1, 2, 3, 4, 77], [0, 1, 2, 3, 4, 78], [6, 0, 2, 3, 4, 79], [6, 0, 1, 2, 4, 80], [6, 0, 1, 2, 3, 81], [1, 2, 3, 4, 9, 19], [1, 2, 3, 4, 11, 19], [1, 2, 3, 4, 12, 19], [1, 2, 3, 4, 19, 82], [6, 1, 3, 4, 19, 60], [6, 1, 2, 3, 19, 83], [6, 1, 2, 3, 4, 84], [1, 2, 3, 4, 5, 19], [0, 1, 2, 3, 4, 82], [6, 1, 2, 3, 4, 85], [0, 1, 2, 3, 4, 86], [6, 0, 1, 2, 3, 87], [1, 2, 3, 4, 5, 21], [0, 1, 2, 3, 4, 88], [1, 2, 3, 5, 23], [6, 1, 2, 3, 5, 23], [0, 1, 2, 3, 5, 23], [0, 1, 2, 3, 9, 23], [0, 1, 2, 3, 11, 23], [0, 1, 2, 3, 12, 23], [0, 1, 2, 3, 23, 89], [6, 1, 2, 3, 17, 23], [6, 1, 2, 3, 19, 23], [6, 1, 2, 3, 20, 23], [6, 1, 2, 3, 23, 42], [6, 0, 1, 2, 3, 90], [1, 2, 3, 4, 5, 23], [0, 1, 2, 3, 4, 89], [6, 0, 1, 2, 3, 91], [0, 1, 2, 3, 4, 92], [6, 1, 2, 3, 4, 93], [6, 0, 1, 2, 4, 94], [6, 0, 1, 2, 3, 95], [0, 2, 3, 4, 5, 25], [0, 2, 3, 4, 11, 25], [0, 2, 3, 4, 12, 25], [0, 2, 3, 4, 25, 96], [6, 2, 3, 4, 19, 25], [6, 0, 2, 3, 25, 23], [6, 2, 3, 4, 25, 97], [6, 0, 3, 4, 25, 60], [6, 0, 2, 3, 25, 98], [6, 0, 2, 3, 4, 99], [0, 2, 3, 4, 9, 25], [0, 1, 2, 3, 4, 96], [6, 2, 3, 4, 17, 25], [6, 1, 2, 3, 4, 97], [6, 0, 2, 3, 4, 100], [0, 1, 2, 3, 4, 101], [6, 2, 3, 4, 26, 17], [6, 1, 2, 3, 4, 102], [6, 0, 1, 3, 4, 103], [6, 0, 1, 2, 3, 104], [0, 1, 2, 3, 4, 5, 27], [0, 1, 2, 3, 4, 105], [6, 0, 1, 2, 3, 27, 23], [6, 0, 1, 2, 3, 4, 74], [0, 1, 2, 3, 4, 106], [6, 1, 2, 3, 4, 107], [0, 1, 2, 3, 5, 29], [0, 1, 2, 3, 9, 29], [0, 1, 2, 3, 11, 29], [0, 1, 2, 3, 12, 29], [6, 1, 2, 3, 17, 29], [6, 1, 2, 3, 19, 29], [6, 0, 1, 2, 3, 21, 29], [6, 0, 1, 2, 3, 75], [6, 0, 2, 3, 25, 29], [6, 0, 2, 3, 26, 29], [6, 0, 2, 3, 29, 51], [6, 0, 1, 2, 3, 108], [6, 0, 1, 2, 3, 109], [0, 1, 2, 3, 4, 110], [6, 1, 2, 3, 4, 111], [6, 0, 2, 3, 4, 112], [6, 0, 1, 2, 3, 113], [0, 1, 2, 4, 5, 31], [0, 1, 2, 4, 9, 31], [0, 1, 2, 4, 11, 31], [0, 1, 2, 4, 31, 114], [6, 1, 2, 4, 17, 31], [6, 1, 2, 4, 19, 31], [6, 0, 1, 2, 23, 31], [6, 0, 4, 25, 31], [6, 0, 1, 4, 25, 31], [6, 0, 2, 4, 25, 31], [6, 0, 1, 2, 29, 31], [6, 0, 1, 4, 31, 60], [6, 0, 1, 2, 31, 115], [6, 0, 1, 2, 4, 116], [0, 1, 2, 4, 12, 31], [0, 1, 2, 3, 4, 114], [6, 0, 3, 4, 25, 31], [6, 0, 1, 2, 4, 117], [0, 1, 2, 3, 4, 118], [6, 1, 2, 3, 4, 119], [6, 0, 2, 3, 4, 120], [6, 0, 1, 2, 4, 121], [0, 1, 2, 3, 5, 33], [0, 1, 2, 3, 9, 33], [0, 1, 2, 3, 11, 33], [0, 1, 2, 3, 12, 33], [6, 1, 2, 3, 17, 33], [6, 1, 2, 3, 19, 33], [6, 0, 1, 2, 3, 83], [6, 0, 2, 3, 25, 33], [6, 0, 1, 2, 3, 98], [6, 0, 1, 2, 33, 31], [6, 0, 1, 3, 33, 60], [6, 0, 1, 2, 3, 122], [6, 0, 1, 2, 3, 123], [0, 1, 2, 3, 5, 35], [0, 1, 2, 3, 9, 35], [0, 1, 2, 3, 11, 35], [0, 1, 2, 3, 12, 35], [0, 1, 2, 3, 35, 124], [6, 1, 2, 3, 17, 35], [6, 0, 1, 2, 3, 17, 35], [6, 1, 2, 3, 19, 35], [6, 0, 1, 2, 3, 125], [6, 0, 2, 3, 25, 35], [6, 0, 1, 2, 3, 126], [6, 0, 1, 2, 35, 31], [6, 0, 1, 2, 3, 115], [6, 0, 1, 2, 35, 66], [6, 0, 1, 2, 3, 127], [0, 1, 2, 3, 4, 124], [6, 0, 1, 2, 3, 128], [1, 2, 3, 4, 36, 17], [1, 2, 3, 4, 36, 19], [0, 1, 2, 3, 36, 23], [0, 1, 2, 3, 4, 129], [0, 2, 3, 4, 36, 25], [0, 1, 2, 3, 36, 29], [0, 1, 2, 3, 4, 130], [0, 1, 2, 4, 36, 31], [0, 1, 2, 3, 36, 33], [0, 1, 2, 3, 4, 131], [0, 1, 2, 3, 36, 35], [0, 1, 2, 3, 4, 132], [0, 1, 2, 3, 4, 133], [1, 2, 3, 4, 37, 9], [1, 2, 3, 4, 37, 11], [1, 2, 3, 4, 37, 12], [1, 2, 3, 4, 37, 134], [6, 2, 3, 4, 37, 25], [6, 1, 2, 3, 37, 29], [6, 1, 2, 3, 4, 135], [6, 1, 2, 4, 37, 31], [6, 1, 2, 3, 37, 33], [6, 1, 2, 3, 4, 136], [6, 1, 2, 3, 37, 35], [6, 1, 2, 3, 37, 137], [1, 2, 3, 4, 37, 36], [6, 1, 2, 3, 4, 42], [1, 2, 3, 4, 37, 5], [0, 1, 2, 3, 4, 134], [6, 1, 2, 3, 37, 23], [6, 0, 1, 2, 3, 137], [0, 2, 3, 4, 38, 5], [0, 2, 3, 4, 38, 11], [0, 2, 3, 4, 38, 12], [0, 2, 3, 4, 38, 138], [6, 2, 3, 4, 38, 19], [6, 0, 2, 3, 38, 23], [6, 2, 3, 4, 38, 139], [6, 0, 2, 4, 38, 31], [6, 0, 2, 3, 38, 33], [6, 0, 2, 3, 4, 140], [6, 0, 2, 3, 38, 35], [6, 0, 2, 3, 38, 141], [0, 2, 3, 4, 38, 36], [6, 2, 3, 4, 38, 37], [6, 0, 2, 3, 4, 51], [0, 2, 3, 4, 38, 9], [0, 1, 2, 3, 4, 138], [6, 2, 3, 4, 38, 17], [6, 1, 2, 3, 4, 139], [6, 0, 2, 3, 38, 29], [6, 0, 1, 2, 3, 141], [0, 1, 3, 4, 39, 5], [0, 1, 3, 4, 39, 9], [0, 1, 3, 4, 39, 12], [0, 1, 3, 4, 39, 142], [6, 1, 3, 4, 39, 17], [6, 0, 1, 3, 39, 23], [6, 1, 3, 4, 39, 143], [6, 0, 1, 3, 39, 29], [6, 0, 3, 4, 39, 144], [6, 0, 1, 3, 39, 35], [6, 0, 1, 4, 39, 145], [6, 0, 1, 3, 39, 146], [0, 1, 3, 4, 39, 36], [6, 1, 3, 4, 39, 37], [6, 0, 3, 4, 39, 38], [6, 0, 1, 3, 4, 60], [0, 1, 3, 4, 39, 11], [0, 1, 2, 3, 4, 142], [6, 1, 3, 4, 39, 19], [6, 1, 2, 3, 4, 143], [6, 0, 3, 4, 39, 25], [6, 0, 2, 3, 4, 144], [6, 0, 1, 4, 39, 31], [6, 0, 1, 3, 39, 33], [6, 0, 1, 2, 4, 145], [6, 0, 1, 2, 3, 146], [0, 1, 2, 4, 40, 5], [0, 1, 2, 4, 40, 9], [0, 1, 2, 4, 40, 11], [0, 1, 2, 4, 40, 147], [6, 1, 2, 4, 40, 17], [6, 1, 2, 4, 40, 19], [6, 0, 1, 2, 40, 23], [6, 0, 2, 4, 40, 25], [6, 0, 1, 2, 40, 29], [6, 0, 1, 2, 40, 33], [6, 0, 1, 2, 4, 148], [6, 0, 1, 2, 40, 149], [0, 1, 2, 4, 40, 36], [6, 1, 2, 4, 40, 37], [6, 0, 2, 4, 40, 38], [6, 0, 1, 4, 40, 39], [6, 0, 1, 2, 4, 66], [0, 1, 2, 4, 40, 12], [0, 1, 2, 3, 4, 147], [6, 0, 1, 2, 40, 35], [6, 0, 1, 2, 3, 149], [0, 1, 2, 3, 41, 5], [0, 1, 2, 3, 41, 9], [0, 1, 2, 3, 41, 11], [0, 1, 2, 3, 41, 12], [6, 1, 2, 3, 41, 17], [6, 1, 2, 3, 41, 19], [6, 0, 1, 2, 3, 150], [6, 0, 2, 3, 41, 25], [6, 0, 1, 2, 3, 151], [6, 0, 1, 2, 41, 31], [6, 0, 1, 2, 3, 152], [6, 0, 1, 2, 3, 153], [0, 1, 2, 3, 41, 36], [6, 1, 2, 3, 41, 37], [6, 0, 2, 3, 41, 38], [6, 0, 1, 3, 41, 39], [6, 0, 1, 2, 41, 40], [6, 0, 1, 2, 3, 154]]
def F6 : List (List ℕ) := dec [[2, 3, 4, 43, 155], [0, 2, 3, 4, 43, 156], [0, 2, 3, 4, 43, 157], [0, 2, 3, 43, 158], [0, 2, 3, 4, 159], [0, 1, 2, 3, 4, 156], [2, 3, 4, 42, 43], [0, 2, 3, 4, 160], [1, 2, 3, 5, 161], [0, 2, 3, 43, 45], [2, 3, 4, 9, 155], [0, 2, 3, 4, 162], [2, 3, 4, 17, 52], [2, 3, 4, 17, 53], [2, 3, 4, 17, 54], [2, 3, 4, 17, 64], [2, 3, 4, 17, 163], [2, 3, 4, 17, 164], [2, 3, 4, 9, 17, 73], [2, 3, 4, 9, 17, 74], [1, 2, 3, 4, 72, 74], [6, 1, 2, 4, 73, 74], [2, 3, 9, 17, 75], [1, 2, 3, 72, 75], [6, 1, 2, 3, 73, 75], [6, 1, 2, 3, 17, 165], [2, 3, 4, 9, 76], [2, 3, 4, 17, 43], [0, 2, 3, 4, 43], [0, 2, 3, 4, 163], [2, 3, 4, 9, 77], [1, 3, 4, 19, 65], [2, 3, 4, 19, 166], [1, 2, 3, 82, 83], [2, 3, 4, 19, 43], [0, 2, 3, 4, 166], [0, 2, 3, 4, 167], [0, 1, 3, 4, 168], [2, 3, 4, 21, 43], [1, 2, 3, 4, 21, 43], [2, 3, 23, 43], [1, 2, 3, 23, 43], [2, 3, 5, 23, 43], [1, 2, 3, 23, 44], [1, 2, 3, 23, 46], [6, 2, 3, 23, 43], [1, 2, 3, 23, 47], [0, 2, 3, 23, 43], [1, 2, 3, 23, 50], [1, 2, 3, 23, 59], [2, 3, 9, 17, 23], [1, 2, 3, 23, 72], [1, 2, 3, 23, 82], [1, 2, 3, 23, 86], [1, 2, 3, 23, 169], [1, 2, 3, 5, 90], [2, 3, 4, 23, 43], [1, 2, 3, 5, 91], [0, 2, 3, 4, 170], [0, 3, 4, 25, 65], [2, 3, 5, 25, 23], [2, 3, 4, 97, 96], [6, 0, 4, 25, 171], [2, 3, 4, 17, 96], [2, 3, 4, 9, 97], [2, 3, 4, 17, 101], [6, 3, 4, 17, 103], [0, 2, 3, 4, 27, 43], [1, 2, 3, 5, 27, 23], [1, 2, 3, 4, 5, 74], [0, 2, 3, 29, 43], [2, 3, 9, 17, 29], [1, 2, 3, 5, 21, 29], [1, 2, 3, 5, 75], [6, 0, 3, 29, 103], [0, 2, 4, 31, 43], [0, 1, 4, 31, 44], [2, 4, 9, 17, 31], [1, 4, 11, 19, 31], [1, 2, 5, 23, 31], [0, 4, 5, 25, 31], [0, 4, 25, 31, 96], [0, 4, 25, 31, 114], [6, 0, 25, 23, 31], [6, 4, 25, 31, 97], [6, 0, 25, 31, 98], [6, 0, 4, 31, 99], [0, 4, 9, 25, 31], [6, 4, 17, 25, 31], [0, 4, 11, 25, 31], [6, 4, 19, 25, 31], [6, 0, 4, 31, 100], [6, 0, 25, 29, 31], [6, 0, 4, 31, 172], [6, 0, 25, 31, 115], [6, 0, 4, 25, 116], [0, 4, 12, 25, 31], [6, 0, 4, 25, 117], [0, 2, 3, 33, 43], [2, 3, 9, 17, 33], [1, 2, 3, 5, 83], [6, 0, 25, 33, 31], [0, 2, 3, 35, 43], [0, 1, 2, 3, 35, 43], [0, 1, 2, 35, 52], [2, 3, 9, 17, 35], [1, 2, 3, 17, 35, 72], [6, 1, 2, 17, 35, 73], [6, 1, 2, 3, 17, 173], [1, 2, 3, 5, 17, 35], [6, 0, 1, 2, 3, 173], [1, 2, 3, 5, 125], [0, 1, 2, 3, 5, 126], [6, 0, 1, 2, 3, 165], [6, 0, 25, 35, 31], [0, 4, 36, 25, 31], [6, 4, 37, 25, 31], [2, 3, 4, 37, 43], [2, 3, 38, 5, 23], [0, 3, 4, 39, 43], [3, 4, 39, 9, 17], [1, 3, 39, 5, 23], [0, 2, 4, 40, 43], [1, 2, 4, 40, 174], [2, 4, 40, 9, 17], [1, 2, 40, 5, 23], [6, 1, 2, 40, 175], [6, 0, 2, 40, 176], [1, 2, 3, 4, 174], [6, 1, 2, 3, 175], [6, 0, 2, 3, 176], [0, 2, 3, 41, 43], [2, 3, 41, 9, 17], [6, 0, 41, 25, 31]]
def F5 : List (List ℕ) := dec [[2, 3, 4, 156, 155], [0, 3, 4, 43, 177], [2, 3, 4, 43, 178], [0, 2, 4, 156, 157], [2, 3, 43, 179], [0, 2, 3, 156, 158], [0, 2, 3, 43, 180], [0, 1, 3, 4, 177], [2, 3, 43, 161], [2, 3, 4, 17, 181], [2, 4, 17, 52, 74], [2, 3, 4, 74, 163], [2, 4, 9, 73, 74], [2, 3, 17, 52, 75], [2, 3, 75, 163], [2, 3, 9, 73, 75], [2, 3, 9, 17, 165], [1, 2, 3, 72, 165], [6, 1, 2, 73, 165], [2, 3, 4, 17, 156], [2, 3, 83, 166], [2, 4, 21, 43, 156], [2, 3, 21, 43, 158], [2, 3, 4, 43, 182], [1, 2, 4, 21, 156], [2, 3, 23, 43, 156], [2, 3, 23, 43, 157], [2, 3, 43, 183], [2, 3, 23, 159], [1, 2, 3, 23, 156], [2, 3, 23, 160], [2, 3, 23, 162], [2, 3, 23, 43], [2, 3, 23, 163], [2, 3, 23, 166], [2, 3, 23, 167], [1, 3, 23, 168], [2, 3, 23, 184], [2, 3, 90, 43], [2, 3, 43, 91], [2, 3, 23, 170], [0, 2, 4, 27, 156], [2, 3, 27, 23, 43], [2, 3, 4, 43, 74], [0, 2, 3, 29, 156], [2, 3, 21, 29, 43], [2, 3, 43, 75], [0, 4, 31, 160], [2, 23, 31, 43], [1, 23, 31, 44], [0, 4, 31, 170], [5, 25, 23, 31], [4, 31, 97, 96], [2, 3, 43, 83], [2, 3, 35, 43, 155], [0, 2, 35, 43, 156], [0, 2, 3, 43, 185], [0, 1, 2, 35, 156], [2, 17, 35, 52], [2, 3, 17, 35, 163], [2, 9, 17, 35, 73], [2, 3, 9, 17, 173], [1, 2, 3, 72, 173], [6, 1, 2, 73, 173], [2, 3, 17, 35, 43], [1, 2, 3, 5, 173], [2, 3, 43, 125], [1, 2, 3, 43, 125], [0, 2, 3, 43, 126], [1, 2, 3, 5, 165], [3, 39, 23, 43], [2, 4, 40, 186], [2, 40, 23, 43], [2, 3, 4, 186]]
def F4 : List (List ℕ) := dec [[3, 4, 155, 177], [0, 3, 4, 43, 187], [2, 4, 156, 178], [0, 4, 157, 177], [2, 3, 156, 179], [0, 3, 158, 177], [2, 3, 43, 188], [0, 2, 156, 180], [0, 1, 3, 4, 187], [3, 4, 17, 189], [2, 4, 74, 181], [2, 3, 75, 181], [2, 17, 52, 165], [2, 3, 163, 165], [2, 9, 73, 165], [3, 4, 17, 177], [4, 21, 43, 177], [2, 21, 156, 158], [2, 4, 156, 182], [1, 4, 21, 177], [3, 23, 43, 177], [2, 23, 156, 157], [2, 3, 156, 183], [1, 3, 23, 177], [0, 4, 27, 177], [2, 27, 23, 156], [2, 4, 74, 156], [0, 3, 29, 177], [2, 21, 29, 156], [2, 3, 75, 156], [23, 31, 160], [23, 31, 170], [2, 35, 156, 155], [0, 35, 43, 177], [2, 3, 43, 190], [0, 2, 156, 185], [0, 1, 35, 177], [2, 17, 35, 181], [2, 17, 52, 173], [2, 3, 173, 163], [2, 9, 73, 173], [2, 17, 35, 156], [2, 3, 43, 173], [2, 43, 125, 156], [1, 2, 125, 156], [0, 2, 126, 156], [2, 3, 43, 165]]
def F3 : List (List ℕ) := dec [[3, 4, 155, 187], [4, 178, 177], [0, 4, 157, 187], [3, 179, 177], [0, 3, 158, 187], [2, 156, 188], [0, 180, 177], [4, 74, 189], [3, 75, 189], [2, 165, 181], [3, 4, 17, 187], [4, 21, 43, 187], [21, 158, 177], [4, 182, 177], [1, 4, 21, 187], [3, 23, 43, 187], [23, 157, 177], [3, 183, 177], [1, 3, 23, 187], [0, 4, 27, 187], [27, 23, 177], [4, 74, 177], [0, 3, 29, 187], [21, 29, 177], [3, 75, 177], [35, 155, 177], [0, 35, 43, 187], [2, 156, 190], [0, 185, 177], [0, 1, 35, 187], [17, 35, 189], [2, 173, 181], [17, 35, 177], [2, 173, 156], [43, 125, 177], [1, 125, 177], [0, 126, 177], [2, 156, 165]]
def F2 : List (List ℕ) := dec [[4, 178, 187], [3, 179, 187], [177, 188], [0, 180, 187], [165, 189], [21, 158, 187], [4, 182, 187], [23, 157, 187], [3, 183, 187], [27, 23, 187], [4, 74, 187], [21, 29, 187], [3, 75, 187], [35, 155, 187], [190, 177], [0, 185, 187], [173, 189], [17, 35, 187], [173, 177], [43, 125, 187], [1, 125, 187], [0, 126, 187], [165, 177]]
def F1 : List (List ℕ) := dec [[187, 188], [190, 187], [173, 187], [165, 187]]
def lv (k : ℕ) (F G : List (List ℕ)) : Bool :=
  (F.all fun ws => !(ws == [GoalE])) && (expand k F).all (fun c => memL c G)

theorem lv_sound (k : ℕ) (F G : List (List ℕ)) (h : lv (k + 1) F G = true)
    (hG : G.all (fun ws => !nopt (k + 1) ws) = true) : F.all (fun ws => !nopt (k + 2) ws) = true := by
  simp only [lv, Bool.and_eq_true] at h
  apply expand_refute k F h.1
  rw [List.all_eq_true]; intro c hc
  exact List.all_eq_true.mp hG c (memL_mem c G (List.all_eq_true.mp h.2 c hc))

theorem lv_append (k : ℕ) (A B G : List (List ℕ)) : lv k (A ++ B) G = (lv k A G && lv k B G) := by
  simp only [lv, expand, List.all_append, List.flatMap_append]
  cases A.all (fun ws => !(ws == [GoalE])) <;> cases B.all (fun ws => !(ws == [GoalE])) <;> cases (A.flatMap (kidsL k)).all (fun c => memL c G) <;> cases (B.flatMap (kidsL k)).all (fun c => memL c G) <;> rfl

theorem leaf : F1.all (fun c => !nopt 1 c) = true := by decide +kernel
theorem lvl8 : lv 8 ROOTS F8 = true := by decide +kernel
def C7_0 : List (List ℕ) := (F8.drop 0).take 40
def C7_1 : List (List ℕ) := (F8.drop 40).take 40
theorem sp7 : F8 = C7_0 ++ C7_1 := by decide +kernel
theorem lvc7_0 : lv 7 C7_0 F7 = true := by decide +kernel
theorem lvc7_1 : lv 7 C7_1 F7 = true := by decide +kernel
theorem lvl7 : lv 7 F8 F7 = true := by
  rw [sp7]; simp only [lv_append, lvc7_0, lvc7_1, Bool.and_true]
def C6_0 : List (List ℕ) := (F7.drop 0).take 40
def C6_1 : List (List ℕ) := (F7.drop 40).take 40
def C6_2 : List (List ℕ) := (F7.drop 80).take 40
def C6_3 : List (List ℕ) := (F7.drop 120).take 40
def C6_4 : List (List ℕ) := (F7.drop 160).take 40
def C6_5 : List (List ℕ) := (F7.drop 200).take 40
def C6_6 : List (List ℕ) := (F7.drop 240).take 40
def C6_7 : List (List ℕ) := (F7.drop 280).take 40
theorem sp6 : F7 = C6_0 ++ C6_1 ++ C6_2 ++ C6_3 ++ C6_4 ++ C6_5 ++ C6_6 ++ C6_7 := by decide +kernel
theorem lvc6_0 : lv 6 C6_0 F6 = true := by decide +kernel
theorem lvc6_1 : lv 6 C6_1 F6 = true := by decide +kernel
theorem lvc6_2 : lv 6 C6_2 F6 = true := by decide +kernel
theorem lvc6_3 : lv 6 C6_3 F6 = true := by decide +kernel
theorem lvc6_4 : lv 6 C6_4 F6 = true := by decide +kernel
theorem lvc6_5 : lv 6 C6_5 F6 = true := by decide +kernel
theorem lvc6_6 : lv 6 C6_6 F6 = true := by decide +kernel
theorem lvc6_7 : lv 6 C6_7 F6 = true := by decide +kernel
theorem lvl6 : lv 6 F7 F6 = true := by
  rw [sp6]; simp only [lv_append, lvc6_0, lvc6_1, lvc6_2, lvc6_3, lvc6_4, lvc6_5, lvc6_6, lvc6_7, Bool.and_true]
def C5_0 : List (List ℕ) := (F6.drop 0).take 40
def C5_1 : List (List ℕ) := (F6.drop 40).take 40
def C5_2 : List (List ℕ) := (F6.drop 80).take 40
def C5_3 : List (List ℕ) := (F6.drop 120).take 40
theorem sp5 : F6 = C5_0 ++ C5_1 ++ C5_2 ++ C5_3 := by decide +kernel
theorem lvc5_0 : lv 5 C5_0 F5 = true := by decide +kernel
theorem lvc5_1 : lv 5 C5_1 F5 = true := by decide +kernel
theorem lvc5_2 : lv 5 C5_2 F5 = true := by decide +kernel
theorem lvc5_3 : lv 5 C5_3 F5 = true := by decide +kernel
theorem lvl5 : lv 5 F6 F5 = true := by
  rw [sp5]; simp only [lv_append, lvc5_0, lvc5_1, lvc5_2, lvc5_3, Bool.and_true]
def C4_0 : List (List ℕ) := (F5.drop 0).take 40
def C4_1 : List (List ℕ) := (F5.drop 40).take 40
theorem sp4 : F5 = C4_0 ++ C4_1 := by decide +kernel
theorem lvc4_0 : lv 4 C4_0 F4 = true := by decide +kernel
theorem lvc4_1 : lv 4 C4_1 F4 = true := by decide +kernel
theorem lvl4 : lv 4 F5 F4 = true := by
  rw [sp4]; simp only [lv_append, lvc4_0, lvc4_1, Bool.and_true]
def C3_0 : List (List ℕ) := (F4.drop 0).take 40
def C3_1 : List (List ℕ) := (F4.drop 40).take 40
theorem sp3 : F4 = C3_0 ++ C3_1 := by decide +kernel
theorem lvc3_0 : lv 3 C3_0 F3 = true := by decide +kernel
theorem lvc3_1 : lv 3 C3_1 F3 = true := by decide +kernel
theorem lvl3 : lv 3 F4 F3 = true := by
  rw [sp3]; simp only [lv_append, lvc3_0, lvc3_1, Bool.and_true]
theorem lvl2 : lv 2 F3 F2 = true := by decide +kernel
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
    (hd : (C.gates.foldl dstepG (List.replicate 6 0)).getD C.output 0 ≤ DM)
    (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = f x) : False := by
  have hbh : ∀ x ∈ INP2P, bhv x = x := fun x hx => Nat.beq_eq.mp (List.all_eq_true.mp hINP2P_bh x hx)
  have hdp : ∀ x ∈ INP2P, dpt x = 0 := fun x hx => Nat.beq_eq.mp (List.all_eq_true.mp hINP2P_dp x hx)
  have hnoG : ∀ e ∈ INP2P.toFinset, bhv e ≠ M60 := by
    intro e he hm
    have h := List.all_eq_true.mp hINP2P_ng e (List.mem_toFinset.mp he)
    rw [hm] at h; simp at h
  have hinv : ∀ i, (List.replicate 6 0).getD i 0 ≤ DM →
      avD INP2P.toFinset (beh X2P i) ((List.replicate 6 0).getD i 0) := by
    intro i _
    by_cases h : i < 6
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨beh X2P i, List.mem_toFinset.mpr hmem, hbh _ hmem,
          by rw [hdp _ hmem]; exact Nat.zero_le _⟩)
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X2P) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X2P; rw [List.map_map]
    apply List.map_congr_left; intro p _
    exact hrep p
  have hb := build_mono (to_buildD C.gates hF 6 X2P (List.replicate 6 0) INP2P.toFinset hX2P_wlen hX2P_len
    (by simp) hnoG hinv C.output hfin hd) hs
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
end PEqualNP.Outside.L_meta_135942

theorem PEqualNP.Outside.L_meta_135942 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 9 ∧ C.depth 6 ≤ 5 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (1971420054094076 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, hfan, _, hsz, hdep, hev⟩
  exact PEqualNP.Outside.L_meta_135942.refute_core C
    (fun g hg => ⟨(hfan g hg).1, (hfan g hg).2, by simp [PEqualNP.Outside.L_meta_135942.NT]⟩)
    (le_of_eq hsz) hdep hev
