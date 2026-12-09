import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135943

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
def rows2P : List (Fin 6 → Bool) := [pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 0, pt 1, pt 2, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 2, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 2, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 2, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 2, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 2, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 2, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 2, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 2, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 2, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 2, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 2, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 2, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 2, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 2, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 2, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 2, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 2, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 2, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 1, pt 2, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 37, pt 40, pt 41, pt 42, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 58, pt 59, pt 60, pt 61, pt 62, pt 63]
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

def f (x : Fin 6 → Bool) : Bool := (57421840158294264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def INP2P : List ℕ := [0xaaaaad55552aaaaad55552aaaaad55552aaaaad55552aaaaad55552aaaaad55552aaaaad55552aaaaad55552aaaaad55552aaaaad55552aaaaad55552aaaaad55552aaaaad55552aaaaad55552aaaaad55552aaaaad55552aaaaad55552aaaaad55552aaaaad55552aaaaad55552fffffffffff00000000000fffffffffff00000000000fffffffffff0000000000000000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff, 0xcc0cc198664cc0cc198664cc0cc198664cc0cc198664cc0cc198664cc0cc198664cc0cc198664cc0cc198664cc0cc198664cc0cc198664cc0cc198664cc0cc198664cc0cc198664cc0cc198664cc0cc198664cc0cc198664cc0cc198664cc0cc198664cc0cc198664cc0cc198664ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000ffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000fffffffffff, 0xf0cf09e0780f0cf09e0780f0cf09e0780f0cf09e0780f0cf09e0780f0cf09e0780f0cf09e0780f0cf09e0780f0cf09e0780f0cf09e0780f0cf09e0780f0cf09e0780f0cf09e0780f0cf09e0780f0cf09e0780f0cf09e0780f0cf09e0780f0cf09e0780f0cf09e0780f0cf09e0780ffffffffffffffffffffff0000000000000000000000fffffffffffffffffffffffffffffffff0000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff00000000000, 0xff0ff1fe7f8ff0ff1fe7f8ff0ff1fe7f8ff0ff1fe7f8ff0ff1fe7f8ff0ff1fe7f8ff0ff1fe7f8ff0ff1fe7f8ff0ff1fe7f8ff0ff1fe7f8ff0ff1fe7f8ff0ff1fe7f8ff0ff1fe7f8ff0ff1fe7f8ff0ff1fe7f8ff0ff1fe7f8ff0ff1fe7f8ff0ff1fe7f8ff0ff1fe7f8ff0ff1fe7f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xfff001ff800fff001ff800fff001ff800fff001ff800fff001ff800fff001ff800fff001ff800fff001ff800fff001ff800fff001ff800fff001ff800fff001ff800fff001ff800fff001ff800fff001ff800fff001ff800fff001ff800fff001ff800fff001ff800fff001ff800ffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000, 0xfffffe00000fffffe00000fffffe00000fffffe00000fffffe00000fffffe00000fffffe00000fffffe00000fffffe00000fffffe00000fffffe00000fffffe00000fffffe00000fffffe00000fffffe00000fffffe00000fffffe00000fffffe00000fffffe00000fffffe00000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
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

def ELEM : List ℕ := [43321273315891757923304682301353169789150682218878144031377224046985000912160986110621458235850756443782186221195241807144068283095823151823571097518127437083469596211768736756239928095470301666589285699092842631325785109493329381149569382287634750327019694806837451784540248360751302052129949399987589026107484850253253624980295872286324313482383836197415650729030397212125116754513721225618635546493126489274921862353842962244471884858887895249506841402427442026735142897547880779990849297432073620255894330648524778203854667775, 51795095542525667263099885699513578075337524972333307830171180495875062966691741832390685095370399611774812321552486646914119398322195566953760696988820837864859219336441409787226259822856796573671893154476972370665246185327652459698792809947894804201862543868270376219054448990299373993404301363431533982716378404561103441426940838653933275959667089097022809795639736206365729410794498332241709386875257052058758695358915597708589339991414636555196327758178395169483965732376149233063247492053962155827159198200051139977272098815, 61125814150370151084035607505470849595015209534713276557790784515993564055537443763506418323588065892657721205638125333806699290815309454259423139962348254730000145529445548680465979603652261248905272513920445497710864124987129845294874083022674407414392530925998418430295356314075434109580150153921224021205899822689653601485461092172487236815799538440331971130150301754864283552025852876071474450381714241668910690719191568094284785045167693592155739723001789458221975203569921407668946608703606946330031225237359161242676101120, 64743869428138615113643105469303709633570329258061513751526106575304850320044055381625164894953517997129360771275903190204644544359564916758358960655160043785184744932368981771294198867696868326105645199254428544303794164757300221916015348586674012420826877021099417616282719911290765883391116971979621951598194749238718344195123129793405550364565326339492981541968043712544118309345972895860318804155743811191450736241472255700600284674642883773592105492474651087070701776378488626443653498928542534358373092807743191081235251200, 64966037499513476067694310568950256774684338009946797956668909955312355334470183968460725940122897971983922247625635456216945268395606445165665116357565555103096947585724380435759579077072741976555352013575997322587405440418076111660342740232055333981347854409057422474131817074775257385514268070016083678606495562464761801148642782849217150531883472036906626653654486804505152271470799789564998036980182661509404345234318697072580097189953176044530721345093290465248327578566391490768995867697276268591757307128933037349567201280, 64981886734519681631120592110611406733336037561597567006088209310453465735235651318959403095925471104775229313856442330090080136549278885410923466277416197894853925459188089656214773155275825485938170617808563118564527499388882711629795396013428277149911153431664071640935519922583974394895182722311705161187705038373028212189755664647345364940295332979329150950852485455931481672559899288859122663987926079800248842705203100060209627654677322280036792935204805955428667922891219177080988201210484412546838744504257718879560663040, 99511958175968723971706625695391269582783752015784273492053057609895928235370506392665511322418832759222125681937691507532965283378289394048038226704208674296521182941030922488651869002140581249974330200200063540871636251130115330377519896245421632265425124477679608776672509239071767878538027776559755444129087875152547995831174345957955327753003318905474343063324205739560936661862827710496905047335604084279838592838649426218734522398679196699379641338624563868578777134613149126848183454414002562981871448510998590456030298111, 125568199644371626370225214529000727171463607998396777351973615139097485106176241928610812099022902951174472735324456558706198784146105534949787129845652902540652937228047488476070911461591019942389487507898488095605287103543310267848799049988498906878758694330281375200629345076086275835612237699053783620751257986387722150554741635662243074985704770856699178110245301862664108236035576897367036698860608660986940124247790303794798364750686029268939620439557632134971133090403108395996987859495231118911213595534371279205335826431, 105732447576468862953373233558301684579774855089771326119617655249090390333405950367396802586217953790741482807060904694878966383213454578731317803476640359109418192928574629526887280407938760933068158514176882092362150438474698092353131917354853248882632340280572479443617318457360950459446760884391525086780538407295191530648297646529905620015089925366126338325202960398397886490902286945466259573586894113638315436544003112389243855687087841463177290615226091191720947176238265522565591612023988806839180632458091981680500801536, 128678428851715971209494328472047583694150189486789693452028621520021524096986499884995254063441448200538024494286882058252777576804054237572169996046748634592896853433507920331075219836588304934529038553365142671160390855858204891469268301953846893474081465585116546744925443181573153370879353381711704016589328872373628775796138588608846743579750613739356344182877112752325712548227472206227447236115775821238615275902712588009984476516030441542101383127779499100566972519971764174885278818534889665556776438624585909246269325311, 108144474099720539320192373091298430867259795916859141992256538486603241611376380443548866641745968492172707118107811932893584555959564716282486088124896680134545815598680120058157762184500163693455082893433987346778808806431088693299655276056978167254868708080492856397708725089580861089902085337416955995760371136188768769452755055202240773558038799793529518019095049566896511572525741122242010942517743809427516237181155422163969354265959936264202783303771280128379201981798439505857972928163960642477264486136892436460943179776, 129884457606232758872282686902883697445220368383050114773125060341819959083522681426961936579278885603578439748877752676636104657602199562519937532091304102622953830166325862890632957324071509251342486859442020463336662527671984667143886208815721580108279443880297168976821400146568574514234995746744671038001791070029116279701343217557429903585567527211114174900802765541506922223924138049240540220958955694971954520787840965841574477566633536922512256208707171792757444287220157410367604392619853417947034452516169484304386097151, 108292586147303779956226509824396128961335801751449331462351740739941578287660466168105907338525555142075748102340966776901785038650259068554023525259833687679820617367583719167801348990750746127088220769648366532301216323538272619795873537153899048295216026339131528989986394355263821196105389859683965422745195298973336847649000728121800857868212025719669577793582836415003926837706683914823182154697035320856498677587369390496661598548720972188681314263886723316053721898252637550248486037647265985105023101647465186826540548096, 129958513630024379190299755269432546492258371300345209508172661468489127421664724289240456927668678928529960240994330098640204898947546738655706250658772606395591231050777662445454750727196800468159055797549210056097866286225576630391995339364182020628453103009616501242392828044370105910154842322514123338025267720470591658458617197693681419442712446982387760238001421785360540920868022150364048241604103033860925689374473438880862045799182793268972341101210367983260550172953862230302433651905281809552660051326786580207120678911, 108303162632568549984763223295062056005322073774360853085149271778730324786538088737698792434442890598819821545873116025734553613702767532832318021020018987885987379548402990177386476109021137091090090583435627172931259354742533336576412792682022495372978088617682914917377427529699977316323457945628971990931397962174635945831412866406173858274833719321742857478559870922696202993296383263093483261752657408500854706400470959435952265466130646018078739230856358070305367466354827905210933540271137426735853268355030974315286757376, 129963786379765814725189323340427769406923798829084456934794429784841491323552569070146248987553916604577193863692987723680571192048710714622670104818437948981181446743422100656324817687129493013540004587994515211444945313992122513580908739617431516719254339753671764481805497717742666799317688888864738252420274533177558971317317941207436633444502614322737004850222385929094594166367422301387871761556224364507414158032256272929200909346497265675080987724352248719189244949176499561651978482794618511876911321994545474248367931391, 113730219697442302192741974347473652874861941970495821610035261406825620854674298947061625966016468084081906870923772208126926438218036983610658233750047742735620577906570777309014516596615187627472040518467702750601096930449365575190448757111514748718626320999960265194365969298480119319546918396990674915822255499828991717505414642169807217106146048383610833685720663852854838325631315785322101262371227831576574773741764120976523642768349654096889201875641009706119390416466873127701744262765119048585385970023988366597817368576, 129154478957376441309920791081036023685249945359520361760404971811176355630248907027099657543162577075190226530781259384774868637025844247823019165244034651748084091580184445579934315375298373147207764004458451752260905439717860487181174889857445447512930333927161685428690992970002056452053547832556499144156505334147678405385666559336554108965977743621479007888968748292109373369779220472994679387713572666084192771710024214886822144567295370214078958223115533728917352114571425022821524362415647959381835968610215886102370189311, 116776990023472354668678120487205592151735839817934010492460019363310554987382254494432221961073104225123288554277932358254203828540840038516933949545584685972570448256329317627663655366859746136935835586667911152685981361732062056221790655868534702244312291683306112079879754411086296541020900933680905589306797102753931215345438139174694846939980843305461915558024122061902394013771870841690053449738509650919709668680018389590716058889245654100681730702767900273321962218648904656050460061354432980391714231844591528605107879936, 129725763909114852863592142905136944446931167235430410071715535914002707762047563097847808119471393038620484413064877091045536500247296655415679270141309497566318820633349338352113395869098421714944341621592226396768951048205334382770974256664425098993678709338916837729164571454611211004390532113924666401064258657771803650255305099952584792680908736598788936428483032040741652438958785436415571554120320416263597922294050633878945228075874560391722795165461504790563506885197960713247515454051269615603849574359996753933638828031, 116764347818429309243942830166800226231970999040547582302709845543508381437942596266715726494859414186983888266305910209258785141173388514809285060082238194319886740337068782749018933108302169437777350574875326168182883050995719168195052326995074644409174826615975166649679973541222643381023072792445836075175505359238706591952558289037176888176059866301739159104797921981138697247482167539564590856809161417087735338513619976361446728477429704422375700538642637613259205971000344808202228574253991021583724280944631692100408180736, 129960574185532759242378638325188857507810016764702122466608513113812386325913349912399864630854463051614446177386631506053255911650789707530634315307061500536914731205965271895223498337031872064552533447706380159555660634602453160542039977183266478389337151794205788017213449487959355666511511353196197642203851214513071730601704603145914351612147859299925337993395675213466383167373315632245713379874107500413525861453295488480194371003000802340967441182205406828803888935034423425421089309920445308645223739581146436706670477311, 116776983844495346733844394157949493288148987088640143478992478402700958440116425225092593708936579597550053370533507739400586422393290652367330015015438373255308521825297703792978913318799818455876495878436281224107038539835660243163693603919012995168442760036500181696214108421929331625313182143190212101519048241577472603370324191155659826886893637435386955209002480447956599254012317269663726534009868511228355158004313459009544424657698547227293250233360638829180876620131140311368284848439006679423304740730506670277662867456, 129963787394472927315903355875700740410283728268260330339745179609760919724504988304521674572579870773839588139389840849784589498584560010217847710293711964393249927591200060071718712204737306555836206748377990899608627204733318685542851356040701070798632517396287422137483017455061384431602316654747443098441517808082572130225051582825559627309725949108700066186389115398074810561932265401440702329681143824563750539433486408819726205287456105771555963077598921103062558630228455608567025369248637794760724717170596140059409252351, 125917301001562512096486558906401409982357533360248577139734293232765357385506121136544009946243012648247433604340412808636035999509249203235761096932195515683420059305604938583611071677593421665327220791268536358940634655580151499315816352139594562821370203733343676919825550163268522312793764506195675747179483420293514981584749639851410924638507712906331512952184316468379210716267772897576216104442849953676149772619990943336683157902136414162835910301705498073849590704725867756254269967085521338183484550829214096757752856576, 129916171538869179256719426291898398135987158255495812152060866064666406452769398386851753362519150896379248247088035327556284221772001378002514565728226084720610135777077856289405699339160210861786335776435074317559915694016722325273029833468144841629150784346607315100459683026205045348793517331899586281681093758360770044074513852794422675838514316341228500368833403182763389877694237924359173962922437303117309813714354050518673574116736857366528027531347301278773887870314769787649404664969826048314951282412682207046397853696, 126092804463146131850411912970434032919633673948545721997416896189679545327735864206367212726417742629381561664793416259974070686350727019133951498880189712224514457727572186446020197667881769558588990282649828209131927166611191140608506676913821847372780832122771250508189600566887239057939124310914489823326104593138537165248557824117318825199222705674702651895465779597958666088487570817551903408720955407962122325772261445875755108517377642843295870155550427132746076224255850171984979017439114558866245168894681577723009171456, 129962836148660420456845277327512322339825026419083951499521066487759723524965783903864111627513800890099681662984764142230550258966565090511630319482637399497427940008466007091461953558247736618974273099375351245652234458646458573724666900339298878638261133345137746369944729786070820105771308625217233932542773398741791317364225321584326375445117469270271006537238383145144968467599266898088165891468770699149290869554929989351581436016805920957006683530121011598055028152972690236244037983384966561865574878668404572349473488896, 126107701361946898444347800876932181259204370970558232503773988077166595790101125400474239836773032628814891514960717941245872888400792399193665292124809243654114649097489546967935755819813421335475015813853484487213877423270526061562561810669491420809255636702065068835030747195409671334290451441504591299597049963089056754470440405187986929585437728550345982748870504980514169364661305852199616066766800106812074107353916482762114122024367591129003307820721089746544448947002417662467915167926206756785133405632677485016699109376, 129963788484865859426335670962675323958906028948722210042583273955413783463365990060255761672961084023457658879048269334831882925070172150697174876157868510859584726512012355790001589484519168351471066172404260763547406260957930252740064422365002248370349627788450577209907286005357104838800896146922753938853037504699538139183455622311786485467314307337050199981031656414015794592514631362734577860430669418590183585444159355452851952974540118906805317455061864474436995774550950432073094166411082507901768079305733346585777012736, 129709961152796270910487628680559626678743854697813278005577523403618808114591492786111635607296695276874910348568085310050859378203438617234044629847433580163752762343727445383616592317202148928208858361778065630917867306263093490571570814494044432434555835753362303738968055466696677389638924941850404150207598089029547098938153512485666969925560827282614698286907198224321159940044829145020642687073099850323581046908617891256713680597134388388100730354560261508488869761556072473028919954808415951247622141310771138549856075776, 129963734736778745426377059581219588619269965393164632685095761333131747002616766942238435318000300347077972544847872948551706820658108954910473009208205320613374234795234181244693778172971964326554777705581096870459224358764726600382744028323075898582920475809647692325153638483476713547882474812339717536053574829399846126384291670836896544267545135561519970557614706476462309373362128590408270966890655826310372193940854231576938363566524365593638189100584038851160961188481035153974803936240600757512539773822699041361185734656, 129725756185378817772864583669496210498966339757928979475930814477609529367308778984082719624893152040082616728852582222728110979728316289181600823513933803833029989204013596688566567580324210200832789991229259450823061667313019834282372410648967370883640752529018572547135724067580037695001561630280874183137026691952899410492329922663625823516785366941766148241580154196555428274877751469909212243031961367436059032762637667139204520277207597596630294806097065220769245881240435921783775382492760958196403198488124288507289010176, 129963788939202404127426386133944154757699179884699700264161769614282136150664948094766028456206416716661573230794182909747590087286903723208175165461555739735853985808411739160198996988052986563313664680362468846531152056685606856641395087949525903302398858056598072683789672730402070251900752776204868985705355702384760225871228142457065905084732456844791044900139749155654370439618305764813826037939537727488738705557718858682077054351175302620614696239158750629060925413121499391531940842069463894518840154020670572933746262016, 129947924241594352064694030272696519578305981912730917178070706100023573248168444776010718597880102377759057355612353274826151035522589798291466774441523604685021793156942791537167800144216321331433699860212125091118337229594394221730674915696308976347892379989980826824295282083750833765780307755906166803216206254095201798797340482852151027439307707065360537844746112633136911706299165125127899082827769031052643533603386042508371776435297471398828969037480834022317813380803939566419211935701146224708158190012075139121111105536, 129963788954361730789648144630390392819473546481783046767164681371875597284231410889673590528388846353839694080384144123661850755528671742505615370236371450201774384508837942976063144633536749083162461625701171984519487770065008358937419974547565619398668207983593823264479211877715765683245157748616038092634476953468501294519737235324352301329528262418610300408660233811033920970321719003299818430968168914190107813709816924684889610708395721089354637860393621205689983715745898611221846657629812362240469376817909568588256116736, 86642515646031167232222589922172079100608470604091454951101044159148348550533034267642721854369823211057413653319177805036908103010553058396922464524785864805375708409099527665016664449934201285513353155435894003160106950359114376228387371710756234288281885326015704189166908603356065616486065312206827029948997756472659454998383398393616499814273328270319409919868976971609081978076463824384961266334702714658176297019838207815999777440174798914109251215148916780595658697544346729800225226991124285554137184548269173276384690176, 78168693419397257892427386524011670814421627850636291152307087710258286496002278545873494994850180043064787552961932965266856987784180643266732865054092464023986085284426854634030332722547706378430745700051764263820645874524791297679163944050496180413439036264582779754652707973807993675211713348762882073340104202164809638551738432026007537336990075370712250853259637977368469321795686717761887425952572151874339464014765572351882322307648057608419764859397963637846835862716078276727827032369235749982872316996742811502967259136, 68837974811552774071491664718054399294743943288256322424687483690139785407156576614757761766632513762181878668876294278374277095291066755961070422080565047158845159091422715740790612941752241703197366340608291136775027934865313912083082670975716577200909049206854737543411800650031933559035864558273192034850582784036259478493218178507453576480857626027403089518749072428869915180564332173932122362446114962264187468654489601966186877253895000571460352894574569349108826391522306102122127915719590959480000289959434790237563256831, 65219919533784310041884166754221539256188823564908085230952161630828499142649964996639015195267061657710239103238516421976331841746811293462134601387753258103660559688499282649962393677707634625996993655274308090182097895095143535461941405411716972194474703111753738357424437052816601785224897740214794104458287857487194735783556140886535262932091838128242079106931330471190080423244212154143278008672085392741647423132208914359871377624419810390023987125101707720260099818713738883347421025494655371451658422389050760399004106751, 64997751462409449087832961654574992115074814813022801025809358250820994128223836409803454150097681682855677626888784155964031117710769765054828445685347746785748357035143883985497013468331760975547286840952739311898486619434367645717614013766335650633953725723795733499575339889332110283101746642178332377449987044261151278830036487830723662764773692430828433995244887379229046461119385260438598775847646542423693814139362472987891565109109518119085371272483068342082474016525836019022078656725921637218274208067860914130672156671, 64981902227403243524406680112913842156423115261372031976390058895679883727458369059304776994295108550064370560657977282090896249557097324809570095765497103993991379161680174765041819390128677466164468236720173515921364560463561045748161357984962707465390426701189084332771637041523393273720831989882710894868777568352884867788923606032595448356361831488405909698046888727802717060030285761144474148839903124132849316668478070000262034644385371883579299682371552851902133672201008332710086323212713493263192770692536232600678694911, 193120783329646444556853643822150724669356960922641668128552224693116869606703434506684329077179736308191575535721985046072527270470221034417433845868952852110145363716819506647488664662553136540650441413915987733586679139028037923360392102859078694380151424847748811035101579000889963060812382818050300770017585327351095532723469749719892680674292915409053172667373049249776261672648588346556634025786852731305894097147115202924453962511050239324218006506927128451956740330504009605134449306074788654176328498498597508067809558527, 194938254598131764839711776339412416277620051351174015732313960707980487163457309831869236341152604318916455647454736501061534112746950337857924604709376518093731390819433001442779319794848962728096980875966457280075363040761415127722791713479419690486741077920131214108728703599761436962429055788197926843686358416429227195433111757466652879716100055003136451154499398256285397088406278485243788133503204526458041607670099574770994184269822310965546559068626038363286415283050123349756950609962314779831254691618037613220801282047, 194945679815760612076537015220307388198819758870763077330878171490326546229440224543450002020903733844663652644200478354840134793420688019731152984673760374928540514367410763300594527066053613558747035944491719705436381440505594344379816851311500399815792421329054519911176316527099028475616564206663964308705205970778288211470905784644486249434877052983914538866331900497188768085557235060681073845872348713561011027553173549043983068132145883384789574385429475952263267833857212901442503209103156872893775227540322329310451990527, 194939772902154022083732328999900293482836037819828975230073857916394173334963908513499536783912839722170697173586278987930678182463889852991426555616507190970209922546641106016347221494260742330649716051426941137599847817695683241422767501309686505128210956718493362203333761467607555758727096566027720131733732203729178356099820872878204700139491366144764512009438338538696786618841047728866015053156451552607564751156487101483648453400109999971046116470477463568233756483878224063149032352231989169515490353442144636244393459712, 190391400428200407767112905318945988249572721696377775312852929578715725805391636261538220504918114999564993632237026684455715057009847099408702120452422145591729156614958871777988745550620881969255284702239632811058310800481069579998884943757842323806607707603936787874932635275912177113139131671889899632319286977852178967298303193306328162638266297076690267983468182885105810584630813101693348706923852097484050286231459735195807706913763048555291367774751374121757527564318841893046809149667632399551640459104544183601676156927, 193628578383984786636176334845439381215502610563881366275623017685864358628821427097912761743022508998365139149614345071093740168857354876901813131834875675982970342108445930033930187790927229625561073925282689133934159877575154003532282419318582019967765753294973120192876345431566753381466404747369742898893684184287673283197282446373738071695380833352753031055205285495953153590864899608265672000627415751923242212298420669750858419292255598884147993340283036543477118044794638667516634995829884951526665606818770492765316841472, 194940361632305605743834324726146643930914191480738420430605656344614182755030586203155318918854885991939689028783406859227437227308192258475866086286600933369178675472643090589220106837941892177956728377931888110825879425884138942393914768291663033459263988764686373023951135989981139939503749039694783620942203478238760071291528221960963955220096024031805563022227549374966056161125142356796244532139050907332115017287796500115800049640375765186346428260471361927410617715237638939433584263008291198412299961722639674344139128832, 194945680845590113399009302941850071342750900992312055166456094983761478987317862755006606729593154615925858508157882457982404361111946250756086973762118093714750835439249365606375317407396934838923592562530324693532871910821661313222833026636420684328437343270188842985309726437200950078642905899703425081570460552198124941296523496973786267234358191868127120682976910711569540005658960306164656121840886647547974190856001052515102353651717771949499456882891674942737373979772890993242339644731936004401527360979728922569177300992, 194707658390061540269170377692828958523329482081031112734004374781438199782738075759889344985174097651968960645790322802385620930465941126978852522698073345674030049553237246192550791413101371278208284053783165178789686224609743979293972102585064997036128457153952573589989876875398133552007131684174038007654677355964631424173802400473346363661222490807228042190867417896278317041936157945863915616983573015124548895615153425761071946973705577937208198110051009894401503371470716136234728023351740440168404608004537142561474609152, 194945675696420444028369762348030740070373298035741020745141034663140041131944925406587753417034672938507843631573215800145450878403839645310806735623290295528632094994237017522185014607631375568859743979727155450217103278958608045758781353393985870367411170187430976517302487501973047187149582807353473309193121678357590793530059917249554821786818722979837228422287953070590992865695193433979671489183537156772281025401212340402472022024394087839880194558899403714341695241289485954634727849560789274462931378623639898704406642687, 130043120317613091438771857544166800334297937262889083191831476070446739841865359329566423601162273706100760000151086547725848114610552857921049591994522501154736779075410665951880227766737496652862790849615452805635121592032902847612027299181060389122323716385409142970592913781646160822997033677644161074111174143422709880256015323802451723007746801724355946396995982825961475241256232050766653404696702712894241797959521374279368847031491851404719929026445545821904158902964297609214544656226542393673028577877418418656092618752, 194866352087194221450046323014646321890099944794534914264364194444886633814869691616094026624389175430998239686134962482726592850655387667630184313112760753567376482476759995101261253596773760727393806286706388780579608557598206545832864585814917072415930233946723746963674978628622258348543003102841879066030032373392072819690682852897400310233896109444981705225252452633374021590219230574242338627372870296938503600474681550871810308716164884004320302517495351196422845084766271165263141654831452370852050210114566460044505776127, 181754670436086135438196659825499761290027135970290000587115762193109838535582711940992146850778830706496621728877801448012885792471544302391297767412592506366098531260343271545410377553376138713267660010001417808427894621412836305568522923243243508606917260060622380297423281584155139123629853154530471212227126909840215446247687628314642210711947867034101453281193146341051842698122553710241582546918268680069823521262560269029624984407767492261583491953387206107631892877937962912294646054307430579918205907835339292231522582527, 194944622179348298748493889478734236612207489536842915224945482080454376046814784748035265307591117316067550645440644715812903083957762318548909523299370890727619876058178197319155521814784212756717247223817869570064055939919058420589200357066419793146350757016544231124584730896675392282853312599706810192599243125280349273605889314052883704635417415746911707725797072926275725732425244347369570300802835211749508102531350522650533894831423978808009315832366095256108825420030389815757646876286610244176660614486689355173229232127, 191084645384825215288686295289621445182905797346943099779582710047694688596882578562273933525097394552148536653496849985597315407365822321849466157117674697147204780378054779815979543812367518436632034893236403706901423513962576391681953060992257526211993144365780612250537966477665853596843945450828918248425099931039997180210396278806335968158502017548693006926799944240283201069562726231851122018483309697093733652007589265256587633578003119688003218972146420832066104332021568989469478239762228506884962457609496200877715750912, 194945365838453702718939975820569824239006512722569784760098138245988027074360620057869211861490219751298544604907234865121053361556598186396403576567816116811654553133470827941826075336588297708586251700026356798636144987028795720071851492392185378753804859769114041382710953326940737925815069093898053194890791522209117699701700917079743908044995714575629315414700840575542921502216426369589795892744251384335749967146597496809266690714941408418549000778430274820412623437140555913188513807481457107712776091749840467792440066047, 194702390804626938008864006725993389390094131757120100988275135689853960803804884831674138540918393469410877192468646906970863144062836325433998818755012307485411837920212023326448823805369047653558915298869588101913395261802934442616164465554456639604821180042564676301933795899848876109320398555431896064515064701440588829091699316257443367965444797043646104331030573702914964463404079187250090775818053494179742639275255109269697801898025630448108390961150153566985759100681206166797971087907831928163149038306080799804308324352, 194940400367074309058170324127135978828010452019594358471998929880782632356825577122457091997143117943019373955915373654736929420912422869002971466514831290077276412141006675496861273672228078518935536821682581081466002451224812662945956682580255815694042741991960906496333302722292745356334361644753131335043003961814468465196186880034518787654860881038243760609744875074853180515828458440684865185794211477351427774277891980114629907620741833456126425931222294239602621872427907295492361288314266123789241259115536668461086277632, 194945683440354139496540931588195847732222686076802816515979343207359984994115829053139038161781901572545215410707028192264820193743967070394398593485727467046436701300261473236693139028351301863315647875468297044925229424168312315142769183794940959007273884648599400347555780690822386451639685468364321248254692707118021025420204888326419216673132645625075741552458093442040140176484740573543700939039561442209393996862306313917149259281712323338306847031557417910082798616055515376577672351436296957025304809510698557845954101247, 129969064293821471120754789177617951287259934345593988456783874943777571503723316467287903252772480381149239508034509125721747873265205681785280873427053997382099378190958866397058434363612205436046221911508263212873917833479310884363918168632599948602150057256089810705021485883844629427077187101874708774087697492981234501498741343666200207150601881953082361059797326582107856544312347949643145384051555374005270629372888901240081278798942595058259844133942349631401053017230592789279715396941114002067402979066801322753358036992, 173285062277814683078831954524878418678909835041847743013855492253118350374855006488885638326071336098621786095709661419325044669202199362044064659561040738972314900832637001177496520640874804618691924553621579265811677169345773138527526136286025734942321274939690607758247405324858669720745964112182005082163967456979166704958975142966265126779041000665150711377929771395859315487103906275622232359320955693208020021727524132304943547157950589413122934020003800834065944492640108289781923821855271526065925845845318729684094025727, 194929826461436401223221582792475505664443490832916396939147178161445704797164204346724906030343477626823522122140055068397921654501982655386158678400478856991942252206592644857016171622477244928657990868104733957073297500270519869038299494230446318596649434541910578447838974038882625054130282782210499734662978169190674881127322053529157963828540636504641687302553860988239351004060984839568594849808011865442502504607999867133051759489015870208146813962669649272579129173658619000560070392120474174401788822325726988829806559232, 194940408110985841768063391381195170937137947711830008999411795571555802153011734478372546972778968755949760178251539904730693092000734843765953031680229257340013883361211794656083046999899051944210375224813578373340812316151798509080973716363377512936103893076043079229246406526423789744462849678611331366053509023833548198447956833033651826091041029216255290562451108877227640287163114675365846648018017635827474769061314023911097876948714140350780387409998547386925950970499975985197970914116880762457675808925183555947240357887, 193660323014649240082587164625957331764115191026032298202637956279695943302552488213515433949983797749750746237587834409277472637722802058698253338787970626742286735931735596367660781221166534618684227522595480097925820255535959288510305478583153624461898315589535294932508080751001459708137999306362314147837969426270713354650162464278343430957994091612919230069559575707041607822783243925610334493847212833419144433280132656016838051752365638265085206467384160769643063196154445611039409605145534994340393746959442304650258153472, 194940408105954895638934240535152340469268384528295038741836267839138089174474326504039189384496203364664038785185865642218211846838627620987416589452329891439774218880222396606081348877786750640108508402310821630178016691974716431564602884115197665635149006477464080133023416195370852810376329314960256238461534573546985007536828815371555317395765228243657379743102936338088520447295185630123762546360539709774737665595665219709074059524928885183636224547622930086198536867736472974737682482521995120577856133830791542429662052352, 189534504016641629617158067270115428155570623561518083720120868021037999082630769408195483633040062184175821740265182220003857417590482321544201810470571102902714209364682549543625260748845783335832164917356024076931060802853487704028016262990132153745979785250868500807039931106974182444371072684547585246612337979591139277892544826045581646694019942644273342888649602820330996538904944770928991336933888726208641449684881291832430182694440898379078668723369226858010521306335692978309912803154371813705706125422752901170775195647, 194941725007359267505325385446974673588928046858691858764794400580083044608401529737516901763250480015660604746113722973334786301436054677699239986130687319723879859660014324742799439630531434763160094408615402177782095910375313175416406156699585196559131754605280887616153886360123300689375609378898632123872456165292125846310732617734137057002739684176941626444736716550892503032825087250159394498328182755045546723264292620073991596336515609425292100157979890671487964960036465743791343615295262226170697420036239799866676477952, 194945681511950378960609018526377689847647522365079040824771221950101729595356334538954998011686309232624932890718555701192108199029819223772220731407526029399945749073968461215998181745913201549626070374202363215242365744555586998944784669493722044895442880996805169680337226967266899351189362289317193816953860575469784001771923193186862749339904811146147026564335446732639451248077805967557005920013958694303029480035374770137809518249854922107699765449616442512789519911743077109337097986813626375643284120580239174802973130752, 172745522274783693848427633763218935209237030066214918199139961323147021153224930921442623294699334378855537199887554601054306169815178053779081728361788305545140758805514455283281669194137384748762007986908056010995019422589384291729671560192062043540740444135896294061569962662121795576370986192423393807563982608593676921896966668737340657225254720100980009537976020801442765245229929890949620742578118001308749763285086162189177202003439040113431511090363250781790311505626239965135557047183571561780462148120933352765514579967, 193945965808554027150186341157895973704111007619171565513398185292316966249561086873046695986409938616708615224951782764853801582885240363252283593749189109864792581965797611112888506720540231650842335286733113078268465116789069859036136627895810008654706964483116109853327727229382948071026059719797807161165286829502999443653859775416953357186345251673822242408020735029071915650061499441206735395758211323228178886953489046282241355389298014598695349810139543411024200997630969211217743864540816410352423748089151928548754194432, 194120725611017467761480207556022398646106863455857744006977836848066320453588497105945399033277980948540425621406431972133282229293338677755906413964045277485140879921926003982436178460325192679447723306832488164665457727188559918680195286265716113333462447868583039118672095612924122588968612659154991399917073752012659544868451670529637996091664153498998446781175580380762776405397617507386991058092974485042876188887250639231853862223488779467735701322650475842460128362713282350612273814314373536538507835124234690002589581312, 194136365805469177737175010991411680341923324480699228700175083609623522504316924709368712450343692442712941654175357037531072742003398301201387557498853054734471764320562712801055264859933176751516051502951494740154711247897303138161817553958087942696953013237319505389427014881488124762042887398612409113031756938571336889928177847373386517117466213535072449561185595760456800502265121490237326188017558799000086049259796905842498963359362737005262282384064176023301386341972429023495028276991637397814481794816780268879837396992, 190550094125318313775803449316692741247861922843997480014262454006532977126866754590652348964725607564522948968049902270046283214364750006512960382402416750648364166147935396316508307005593969505653429940089426877626022279947719864371796895909138804921208442145317119122589463967869540622983595304709904269256819390109491596744341310911173273542925087689015506455787916385871080369596165714518317373762487376192406884725250067158436956404522025086080828817997041123951464966341038590166898088236216201894825337260716913972423426047, 194136373438323128715499025868728037761648260205121064422693810678611847650939419689141194408865281688538702763506705096114953067244488719386192417800798499855795320500072353420371710919301322710471706436649390534281640616122270083704172735778085345555380081742197429350651111862243543702120452723620563463219944535262094603543910863078000076011965659441690230910436407407424087852114671944703792148110990213187488884739530256070078813681860641109823225540224014199061986294021136617527957768370500971403986180095693968773797117952, 194942468666479446647956873112880871584208331610302825128897351981247878346603862574441401496557167664962922410112077217393340341869434179093807567863825348644625960125853179735660893881034821627816475879897318941576395811006862757065037823103906376431786899609241531939173568380200842916578442291191640398198048540048377109324369455647325153498407101537238338166162287052311397192537973860241774468605258715710037519823755826712349707670647744181986351120031704458376915423553442927208287037185854603214402189602022211447005642752, 194945681875419614721481590663392754486682043113861033002034018477196411745195500966563211438282575387188064372115286561124673928803204481781020962850475812500961156511087967912156107748740256119100149180568929681629362381137728282065849201961340968841082265211323166059443136347302871681669247592742885854435715133617961671122141209303086285033839330752339702499621920925950311925760735499625043450845912920310899628611424408993986566391313323050668771148913776978732954872130779854516395028551586741610458781235464373011052756992, 130201814014730997447462401541913553332587138410508787893241000498263991163340477658680552060969766271058715335963962133316416271965455765025307853944517106211371788608387190490399789221710584189260936087465246872202833071499553131984939251332356870236924450926789474218249742473603524332841497310464165711048706555680022509702053441407296833912405592336681184869315716326726745026221584663591622071535337991602598396453311706241998096522250827935509390069691212824098096304986494306334633594795126196016213456033591149026839887872, 194707658390076315441355779016899568891810743646915209562954670017069382493394573286979898164581682866040284350322086897136024693300484760525926051162766148510741472943783470562741692141800673190995661048856594714011897078131556261459952633663620591301329499405343415716018149936664894838698539470021874429092499961134760190244644735292555199329237318832656466752932719132608751805253877961417369960534235018230147001980891218909181059225405907473530841474249684194228907682744074468143052716262868568508865331958393729673758507007, 190545880056970631967558352543224285941273642584868670617679062733265585943720201848080183809321044218476482205392561553714476985242266165277077419247967920097469596841515218023626732919408110605933934936158565216124989509702272235029550786284652118976162620456206801292144599187888357131529782134055512822233765188303877615386148789982981603089656966559910291271349024905483122157068539750365111452489705687031455870464594390085598178017507537893518738325978263669453659438418808320332849159537100590097244547571262455719466631167, 194135629779202949572867538202821839766367975453510098058590859277447013912737086852216694675558594039236385099508350852056399026811109217991624836067660470935049220034233498427510256668797935845815324965367473770487340715490720502055541069373764165682724936738236785027631429842166001474917645858258933625825110284926732521094694573924776814356569568498495296340309789629535493235230992090908360506167647920716213633521021346480619369900810177298403617198890017571601428139573467341191778667790464876907309649065309249262376189952, 194945681869391344469837850442583724146327324233149526790313562339673865797344509913617514239987808046087992923155535902959938692309401994575021349255812255122700413168228424874268610439425075701850335190609679310967334144238317158345792521910658508639057026643862867582911623703926665311310069007222654864545772179970626041484137593426036723954037489939358945923134242817378326919399214080615738922356707555001461218775392013178514925346449510523372929766088635085635183814377878529175915963664991300272344651422915587990263693312, 190550092065659311130858873873607374959999638600899524343106607019663111611111478167539139547346766021998537240135094063761744078982233544463092404225701313075943524004258191704946726322907326945300316704012216901433041339315585926685764545259298235895918598263048472974322644148123919879626485250970304831014946149083438231800595837481169697110855874731913650790188086961778065759660546556607408215051813549984200612367477444019055227595375806882173231747388186984171842294031865688872465699349750197044264105904097468456378564607, 194136373074853892954626453731712973122613739456339072245431014151517165501100253261532980982269015533975571282109974236182387337471103461377392186357848716754779913062952846724213784916474268140997627630282824067894643979540128800583108203310466421609740697527679432971545202482207571371640593467126249862668848101534890276932538169697857230996156605658925968266915079626674014055924761039110982978046387535823471712311912576204905457529694186550222760595133055138644313396086046523591596979980636540264395372019858920845934067712, 194942468660451176396313132892071841243853612729591318917176895843725332398752871521495704298262400323862850961152326559228605105375631691887807954269161791266365216782993636697773396571719641210566661889938068570914367574107451633344981143053223916229761661041781233462642055736824636546219263705671409408308105586401125641860790613746391448256459400130584217730140802632769899524840264311420749972549671230851236540795201092838983091061994207092784407870695120811376514119183846346029979904336798814156843673833465884637524918272, 173285061232848017852416010292995413025926218672041563918700099855536730549395651773057301314310863511288444938959942244394120077520988562042300758394906513975251316146191531611137933747096673687847636482854415442560167265933023090637455870980899125731208566448646785200764645652161347562736832073884023110420657591216939405123223351063344336121086857092460715069589598872086390039998626509913636037223165440295067811561600823389489874794067860041023474372292848663474566579774707874676911285952210934177773993792698609006058405887, 194929824895504552325647652492906212546417692172798077471056925026177298578930293181536739696832149491652021027654237041605521398229524802345317876398463010968445628555548994544593341155663320071294545005748872966278197844517606789757693664594343715529387463135753044779417807383039840847887186684719908478546032092329843088102382776290871979804721281791522802492578182902716657586843387391882716934782635904287306829986734370596441242977538312560357059559576483748858928474744485163618602435944054159528648339332336032491694456832, 193596864451348366251739595456424680524735820691435668896687211963017911259574710138022944959782243705564330651404062420173560604687553061419236098197953693885314036497693936635157445775838528015117225008289635279710906711230416345403138794666158758446894412828662974069238062551930282546907883162214827655214381495956019518824111811136745299442434044222638705587174647854696685937094799733147038258663934143777886919371907585073759322742152278440132222017642907057460674461700026290234834723479912321158748776922257770023305084927, 193945965808568802322371742481966584072592269185055662342348480527948148960217584400137249165817523830779938929483546859604205345719783996799357122213881912701504005356343835483079407449239533563629712281806542613490675970310882141202117158974365602919908006734506951979356000290649709357717467505645643582603109434673128209724702110236162192854360079699250666970086036265402350413379219456760189739308873326333776993319226839430350467640998344135017993174338217710851605308904327543126068557451944538692884472043008515661038092287, 194944699643839984075851336110599465570049185865135724221206206184742379561210861085214900696477230612869875402107139949569002463169572683277510313063239435406864261523369744714245256632544982221785620293743069232959295512901511502010932822316869916049752334621123464908232614440433469598186941028070665221174825664317383384888554291315237010498971771837108335377387303416559405343445677805066453224863596395169014287214771584285166992643876898412663916500742655373517701232358411855440325268667980561240157489709603721320629010432, 194945682965827322004099307074437948403785605360207009533822408058480458194713000249387851718071373850877458816305479140922371118123360255807421657179325161804007378822446488000629885757221419827522385599668629080790352290884152131429042799364197740678000417854877155196760864487410788673108903503019961966881278808062494679172795257651756892115642889570917730305481343505882893958809673939759571210968881915001055974470107962912805144586179200687200986254113649722728275816980309237041865434948863992772856755623890144067156180992, 130011406384976671054335118155152099643531147390443385812895670347600292472618642369676606817922008413299951501940803896805668550440751042438472558357600519057080473464658672553107485751648795042418941932622398951411868425688165189482883674528637127601452375919098996846954630902009689988438512092489245830431871455091056115882844688565458950754800012594241620928965345184705007587486132175648019662733221104748886505033008289602269750481388530960704157703805416335887715319869685231932744383876569763305111747980905695914080862207, 194898066019830641834483062403661022580866734666980611643300000167733081184116408575983843407629440723799048184345245133646772414825189483112761346749682735665032788087511988500033995611862462337837655203699442634802861723942944203962008210467340333936801574413033893087313261508258729183101524687996794309709335061723726584063853488134393082486842898575096030693283090274630489243989330449360972369336351905083858893401194635548909405266268204448336073840135480682439288667860883542544941927181425001219967040011079182786517532672, 193655365605209572836381380144435554837161200887534717182581412948655973906984624494630679219840487032609040004888396903952905500301379000051966232180618426065678835971683019255960487772601310646204481505416732563108004214907429559167368902924234519964031288958472162578314474863109889023835141322522190215780287677361015814531734139902725068274124510613849849655077068145877530699469253037005296397803456674696889157504269700142051493899334520556140816068135951070745700850877298001790273187381912273206691913398325973141189296127, 194861084501759619189739952047810752756864594470623902518634955353302394835936500687878820180133471248440156232813286587311835064252282866085330609169699715378758270843734772235159285989041437102744437531792811703703317594791397009155056948784308714984622956835335849675618897653073000905856269974099737122890419718868030224608579768681497314538118415681399767365415608440010669011687151815628513786207350775993697344134783234380436163640484936515220495368594494869007100813976761195826384719387543858846794640416110117287339491327, 194704497838815554085171956436798227411869533452568602515517126562118839106034658730050774298028260356505434278329081359887170021458621879599013828796929525597570545963968336843080511577161279016206039795908448467886122500447470539453268051445255576842545133138510677343184501351335340373086499592776589263208732368420334633195382884763013401911770702574507304037030612616590740258134630706249075055834923305663263248176952229014356572179997938980070957184909170397779461120270368486480998554996523461305711990139319924019458736127, 194897136445930417906193702821278275086766378727466903688171310916277039011363492529828218740996081162171151104347302328573579864283465106369551869583260199514100162505213419758957177798733228757017178364597046680059986848153507226901218627461938859095982643158083087683538658983161801399097983547630533966802344593278307302578776473272763142069940952616816865188606000122860485847777787139017356220895377871975951906988271403226902203194089390185553754931505917801130627914192146489114925997397205852042568998299586887005841129472, 194945683412628528890635346969695491277135357695295116990750333545445628447198219467715997003448247367706283856851704393132159234722838719310922429489682943957450708940271442573467921624111262517802716620177774200446562790487564830680302614885368320357518099913699277574978860408235496123259786900401788276371168313688547228813063257950724360383308738062432629503979838611806488547961434081082987463897317990874095647895129516713686903456270584694365406102097987822706846350479628593784009406350675159102814950007440216109657096192, 129963843187067104884677484865830909160248340252774565279860775079134951922771273814289924862440858962601227204180966275810245951554643465530514114877621283164316374446502347597819406917837041577650500003476376398512559760940160914373169479673706070647682684456058619622260675444738021789349554612049114576059390384051980033573066870522985082325769193373950150740184041891006088091818241509598922658765002581555824124806508108544004961031601022733593996134568678763500642001703419865607345112605795054107523256570888861599292981247, 194945629217740208004140695692982213064149541804649432176334895436198421733963777131370525363110590174497772482105082754642195013711297060020719790229661971557796887105668313455322074445674215802606097132845465187702170388690948479071722405322271390890571265876074270312007216965530397382190482168436925564081816132762802666373631306176866950915873717795387500882064393568329408739657221115410069373304570428276921273627694816607174194716055712675446235409372218254826361986027148908870341198452199710417555531421096017101305413632, 194866349512620468143865603710789614030272089490662469675419385711299301920175596087202514852665623502842725026241452224870918931427242090067849340391866456601850679797163489336809277743415457526952414741609876310338382381808039123725324147502616361134317929093887939278341453853367454340977148870243227133866895919842480995126638572074150265735193262234450250683639927097422091789964792590591370304860304615031190006086123159674599776867176006251397016852440096106433892853871549012078003195282325527829721659475227833939817136127, 194707656845332063457647347434585544175914030464591742809587784776916983356578115969644991101547551709146975554385980742422620341763597413988525067530229570331425991336025567104070506629785691270730826121798687231867161372657455808195428370676240164532362116493641931104818035071512012434159026930462683269794618089005005095506218166798605172630015610506337594027965203811037593925101215171226788967026695609085758845347756184190854740116012580821776870075216531140235536344207241176231969640533392462695468201574790554010945323007, 194898065565494097133392347232392191782073583731003121421721504508864728496817450541473576624384108030595133832599331558731065252608457910601761057445995506788763528791112605129836588108328644125995056695741234551819115928215267600060677544882816679004752344144886397613430874783213763770001668058714679262857016864038504497376080967989113662869424749067355185774174997532991913396885606099304919135951781490629627082626743154749401664351740755433114317546302200372441238274173579633159329257849226146568967884015901778179807772672, 194945629210204870189586020416970925138706143203760049411684325264295239299150038315188403865242130998122683170905394431936275968094043951013220273236332524834970957927093884657962702809030240281043829645396402224374635092566684574421651555258918315638039717666748897216342826161310139419241508936536636826719387440703633129326126786330554999566121416779161555161454795932614427481705256906677432392848436089695729136278264889608548212671619647667388898963523276044806882125839164356226872500521812022096514569809468684537096568832, 129963788984643446183628158313106343021819125761239497700794766797984562774723092661762331724234742593017626518234656314614362684925848697232811958624270864041836623433324789682314188102756019340891613028695004422440632063019280658114518420047256065928204302209108239263624641197812665085331276648183963126407609511067065934086130398902815721508581872090679076397658999211814027025562064335193367587716120680377457613189643481438866270246950085706617488995993966985600677777062955628050208206776931917101222876372917330026732453887, 194945683420163866705190022245706779202578756296184499755400903717348810882011958283898118501316706544081373168051392715838078280340091828318421946483012390680276638118845871370827293260755238039364984107626837163774098086611828735330373464948721395610049648123024650670643251212455754086208760132302077013733597005747716765860567777797036311733061039078658575224589436247521469805913398289815624444353452329455287785244559443712312885500706649702422742547946930032726326210667613146427478104281062847423855911619067548673865940992, 194940405531358979574475419245189717056718636875596448909466016252103983213795484684511847843661273615401538568494709242236932283358666593104471324034396390219181281114806554286343021931379494570486051364604164857103474235901830586208091649185063562955735138247542021350349702035397753926448860455208956398247332153256042684334409521254639649510739580147784084184665088456149193643340888928211815876948595160092044009918104567953385358163030429769362574411581557599697798101167073925167814307686801270214298079007427448089773867007, 194944730153033929022303804217666901053131533673141436370037080071396883320328560260112846701555425632902068223659333679297264460980309501218142943373045749478177706859886854424396344906267489225393239438096631435261889288995706906545634807449245752621093062548820727153365779285911482659918373690773827230448465896103625137737279089938731482607935813113189311049956342124026900272132481939011653628092353486851264297588414250327543391037718310554564386896307841600528816238920602422336163772210508566086235142593719721196951437312, 194786989745751706552414963013470509967868266520950596943357582645751590161909414711191588496115791703230120771426989737930492658970117774679408552649682544939921524007779647723174426634434364978968436048869881349938915756790203069528042647767734401543150593406508560586875633692936926706388150649623783025709368892661428224451138453595857273372312128063848927938964026538505593550602204946626972208852446524085692534200993629979969131706134735178312034518920196908974860679342786235658198155155084928031401670685161609737327869952, 151619134795094083844758709079842001147987265492951864968034571524570801240850748367751088736928212312167573957056298097586624808904911691942381934162101820256544287149443057899843118904428750277621089525720735742015027206658469127931404334075742762609084198269205627444706158165672487692332900278623742339946024173580294573467660960747327512608657193018839639833420711665102523532649393449747211101524891146552552906707471061666625992089826245101273546007571105360190808072952095205207121616684807142201781478276658777743385690112, 194935101793334947188449099746568208061944272355540786413452784899089926838193500435748629192895378353133161755660144581938693141660812126950945989784619552485196325776683246832818013440684947412601573925084260535461323273897386996024260908864655282583497911665147233179153302958619886812591455171890792452694193055445996302647384126515417357682485353989988987713451813386613008815783147739208143421031738035514674974607207598312661375988895771102790565479035640096649380595796984280048711264638390270659160286195734360102925238272, 194945683442869612561105507011217262966157467668570301644767107073568841483384533040305716955923284268188076107239865323521060816325020681783666814599677149996556533540756172261693988089407452515366581286719675416506627236256853353900954599919030882657751327947888891834532462384894290216232614282443787662646901304918740853897176571200702384276970918676174166411283760039270863335567557559451940875691081802794049132694783961942598381196893711709101495562165863911168798081364982932778287093723668730374586548841334340108075139072, 181758884504448592418627157923038826965096677795302906812649448702008412429385762210654865185590979266614412196066906259095095784428571777174254259031734139753704523957309674208482852368261299525774532009005709005151138245180096217076749563946285788817164124001123532192761605954406741662020316075625950038772861011287016521405620109333874089256324253564757870444539110390099928143384683382245306199703086255991856854732596767769061002290477330718812420375754753976814767327468376742854322016477160061637190713396845091457511456767, 194755275813115286167978223624455809277101476648504899564421776922905142792662697751301771712875526410429312273216707087010313094800315959196831519012760562842265218397027654324401684619345663368524587131876827495715662590445465411398899023115311140022279252940198414463237350813300455871829629064468867782030066204329774460077967818358864501119365338933734602470933388897249125896832105071508338466888964915940337241274480545302870035156031414734296263196280067422958417096248173858376397882805112297663484840788648886995316113407, 191089603112293076239562879728996098484774362357682875540269052722126913518231464141770598413808645547497321080152544945987675676921685664479916702005261556618845450150313813101722572149056764201007911368449182132196756184839573602672830837021065392029694111058851574404002513278182801778196164866115640077262382429415566681464140362852428050112456702908067031779049675938598482284616037926075071263209543445602008850092872738154756447344230387755771832340578148265552776798662148917460021133126804852140062740434153112722915459072, 130122482659055606336403217545342612256529615536473400512838087869581783494825636234468861729435657433868878914859059292521948306295822750871825352457600709782191737544391013329967054729076892401288161087451960236275814392840906323916849237228243059995103356925624329347392258717331492465151886130862257114431837624153354475495559723103994759869330783105488723683284408920829903280873257678382019823217126485747052864233209295171210024041522000230728197025020700109352143308387782538819488155902909836493677117306823268963270524927, 129963788961937700327712673547595859258240414388853695811428563441764532173350517905354733269628164868910923579046183706931380148940919843767567090507606104725556728011414488791447493274103804864890015849602166169708102913374256039543937285076946578880502622384243998099735430025374128955307422498042252477494305211896041846049521605499149648964671992493163485210964675420064633495907905065557051156378491207038696265739418963208580774550763023699938735981775033107158205906365585841699399217334326034150492239150650538592523255807, 130154196591692026720839956934357312947296405408919097891773893592428230864072353194358678512675922726669687413069341943442127870465624566354402386094522691879848043155143006728739796744165594011732010004445014090499067559185643982045992861880666321515974697391934475471030541596967963299710407716017172358111140312485008239868730358340987532122277572235603049151315046562086370934643357553500653565180608093892408157159722379848309120591625320674743968347660829595368586891482394916101288428252882466861593947203335991705282281472, 130201759789601592890497590223678503430579212546587918424808788860893571413919721749745360468157072177368411710829179564437550469351732143262360829574501927772612142173299331684027875577977347476500451933591036643398376223933648257155707056735597378469744388854974852695724497054239631498799365196457303612483621383524084322178508176383461400551308391455894519340096349855785290430311248219549750569148826617085470537386222560906573910041412828901854129916897567167755660209648660282426687699523657176059182438613352826020070162432, 130201813992025251591546916776403069569008427038122986003874797142043960561967902902272953606363188546952012396775489525633433735980526911560062985827852346895091893186476889599533094393058369713259338908372408619470303921854528513414358116362047383189222771101925233054360531301164988202817643160322455062135402256508998421665444648003630761368495712739165593682621392534977351496567425393955305640197708518263837049003087188011712600826063765928830637055472278945655624434289124519983824605352520313065482818811324357592630689792, 129974370611472365700369080812244914162453609701883211042742885616243446818541550509911821032656070783965837930625904448513747823605128398600287915322663702236916935775487414220323467922826309967655023211237581050753406875733722397420630976131322178954756038666985656755114589451648532358948581608595247687447013461368786397299314050184434675559157557179348663908796622072722488015692314885800848611037834974318070423826995326838517779758760964306249666064905256921677623391933584494428975046419604493865918501796250518597673156607, 173290337609713229044059471478971121076410616564472132488161098990762572415884302577909361488623236824931425729229750932865816156361028833608851970945181434465568974402727603153298362459082507102635507610601105844199702942972640265513487550920234698929169752062927262489561734244595931479207136501862297800195182343234488126479037215952524520632985718150498011788827723794232973298826069175261780930544681863280192491726731863484553163657830490307766685536369791658136195914778473569270564694373187622323297309715326100957212704767, 194707712615205719998320590335134618793818669510836079031386881654439802242815329195915089757394376959730587975456869466014890495914208382288873075532781326949501119378871329369113605785533909903756145202730804942816353925697461136289184828260380083068509561477158037238543395356028787672740671584028736527657585133290698377768190000316390632690334519713443132282152085603550206401164214405459241462920746392747274861047980364244605245706243906507186101627043329850571343778081908492050998611534337588465896349378632052680528232447, 194707658412782061297271263782410052655389455019301011452320873373289413094767148043387496619188260590146987289510559504819007229285413613991170919279430907827021368365693771453608386970452887666997258227949432966744426227776580880030533768633930078349031179230207656879907361109103430968722393620163585078005804260305784278281253528696221271873147198430172057939627042924358145334908037231053686391871864491568908349431115737139466554921592969480209594488468618072671379553441444254493861705705474451459595969180660521107967705087, 194945675696442606786647864334136655623095190384567165988566477516586815197929671697223583186146050759614829188370861942271056522655655095631417028320329499783699230080056354077471365700680328438040809472337299753050419559241326469007752150011819261765212733564517227614642676886691342063511197434506121217244187645098941292168434935327286178236952497447064211599751859639665680405150084338862719476815755283733347002078884270120681289953740016443652885552781164762759469517983446686872062725633682318356870259701051670359800020992, 259118020032911198245718832758521929541434408366068875125898627647956911136218985599298451209540008966191063479431130154185923246819883657364916671577875807826635939321893533966712855775169111898304232040153119930259820012504642101843607223975840444572145823473970459229831463004271380127360875155884813836737079838127246011209408617190949855893912521910111730392070683537167945760416420065858448085176982500936486683150750369090003544288118842620528586610904846361762724310691022460121752102419322550377901155890021300338241306623, 259927576354371653882030646701552368818110046565108663756033000534422237827258847471380069083961276100907840493052579481160250376358458424489267872673711277652630227707235585776821904918337447456068197277846881208651632332097479786181475352276975641081391309088596311220786210614897820059190862087000016885833975452431806334565479639350706837988900632715213647298575715314960082956602020850274943718347227137544646105048595225941351280253013425609478222179329583669662637204054403251676687522991209874028373553965656767563986632703, 246740778985410054996390794034801451409976254206787706303888582805075087160732772399786955230701269094034212133324116065185583977481759882284501040053190790698127176267743806419111148640963551001825851436270077322394084275106318095765727940945481281124814914067550110179615184436460425496328323431723158066801102314649973061394959744673844495904652835798625400768988797481967027509679775907247104606117000857958405934419437352799296833440008677800620466684542933380480168125014490497749859278688759014542206470995242067197631135743, 259926508914374030026964476938764048466026735729970798622581303211275849622035476369846114798226382002785616839510007291104312097590160652947101339492515585779840052643574471654408644928011128755623079922891394269989305172430011796403828942520377173879397607558344369488121241770327099688005362642003975920952954404247547204705207782238927470230083368941546228560827751948919438989465251036521031820831197764287807593676196710945455169319477644669469567146532325271720174098238155014266162142014968731870859143873706119451532853248, 256071497593254538817326515840758722929653938769167675031508186825193588249578474330902688458918935374917121017409754752078163869974873769590163483026718207563268102460747945312350868421759015677059230795713550449439702214765795481361809214020260884337344901125278152390856091760236485612504172222212848105290623732778523221453479998192398456760785285141934562103499363030465581650911130451076869669623458047568557929779713323184992278493761734837579878649366327669218177596208262672355558395338403805045078498032550088463035138048, 259688499353950857567058140935295079510043249993617806705047956301819209428954945290468946920840831856948467596914961524143561329073051905327202091395610591817440482927612558200149594892956459942117106725138247615879584915496416232813369483256694412122718834049492414245260512223608727184469200200370654068492818733592908211217563753789345006838410362313807609505415037385803180655842554734696403398715045716007734830399752140641142061359801265057518926353257692332411159626132286229151238591385685819012829975617099436862444929023, 259879650642825363102816911987962731194379525765294175149496237853647741857879113416397391897195277364009549094936474004712863091031136129308604968715665207892477898537179931130303352613521635953615482351263012300464849461939353756964056726464735334630846054061143535939575305815280103756075018330638582223435246208938210030224834118520486842329537498822870505849507080649240920811547241870914898726269941829347772310950394143138476169058406613442550013846047139125668469214184084946297140546131617571065850117038978726599745077248, 259927577898613550011435433265465641005643866507372838325089847763114424801754388867636168047137509979376143334908706414359926791520862230426168888506692559383757314036421860649002465654576164341562214372408184493241199017829962645802661558593465862833523255453009437625608699426436018599533776411099188795974362078424283460167405906521569401264805520973784123642169257460816908752891169411906543857281988818561439485814923386409673389302092641781545010041452128699718567054817732050441859133849199237555191348680255413559249338368, 259689552871023002846934013804591582968209058492515912225243508884504874514085085949021435030284387479388760583047532608476109123519129232089099303719529996618452701863671378403179087685803622754259603481047533496032632254535965857982950479584260489343779247220379151576843455357451817386315139040271246035682918659327587964163142035813316770309551073041095572515317104988145416408231250470865714023397487617091097975301994010791307778123236925019016244418839189298066904169016829891130265285563339393073420365602934118301594288128, 259927562430958594624722106113730409764310912554693708787417113018132485255501198634410347987219625560872227576094363248673535718496298072655572112481572496969375299691607887641138413673781328445782135841377505487809394345249756110096052413255608640348823626433333590739354831911822267312346111052292385060423381689015077754585128092974954872882383056696951246887161540481511972041338308321389609439888267487402385731188154239303364556497807773024348500573628349234010606987367536168943499253326311025925832265875180876103635959808, 259926515093365813133983604592090757698094850025148762464999139407516628879957803166276296229770491844430175727786196004708333266572253672643778802487354701333813402465152309859284287704770358349469796626196453733790458847848225891627906525548454475220468181456541141997815160820750825890404489218342505830178525870594134582751164065077171325951185402837049613471914694799195668512542524624100813080110500907084760210717639434674735915802725081079180690980138261015688664008029277690856662047841523161179729358941647564891261763583, 256066532598765990198662700512380435804096809324243548357613151309856954036485864533730263743495995539717499687901697753101091058478286634315472863630984139945147026433494677333993436620416984569182097404918168331958173375735937754506525761207969622039023010364380713038226891728951544300126473634694729052263286523850120187955377009812835488802572302095170060340221197704588767276849775822483620334619339668458447543104880431531829043355457468992084461248955585343139787443356273826069074424670157902375666491841991585219580264448, 259927259842524320254597775567276890398447157876003284637133099499185941301265197108761606757676347605638795222680640459804490425462198109387908866932022008639820140478694075685847001746272361102863989639742331516190477320180892268490218512391742570300015422819284923835816081235631370503020067588368458416098582474105828038683629503754052162261402446318875792697472727492597094256184905594279912927212244458428087240639565456798028973908577446383429889640421215969346412822826009896674382521194110979363669022904492147444660830208, 259927570154679854543264264025300533343794478466311042554251539218894480939583485221084883302390281345338771555774894022240557476180734805342577030644255387865952707730397404934494341233856238047106310476667042898533072872620258376418673728192510774193660540991841013795355406237586679335043673750088340856912791049663853228277260935444705006378491598328545610511999117089367761442101622272342514407425964533124326514353829412894996152044774406283118357568794114503977463680051702628498914631973691554992817917793196754417701879808, 259927570177404069364411500445899280067974766796051965479805611619653489929276681886355673231256340587034629125628071748361544715708843200741663809341786150728121882390490486288099661973382579914092128899601668070293365589167548347696730527011014754072863523630943805601496255368745025897819204790603329245272428948461897832157774570667256584885281079680931741924201546731532779771445176863864517883229669885699896081765724855150917121103271363525460931861569344166424870315529560441767599987845281271261886017299448646099919699968, 259922302591947304345827027492957795382017524123314808490650929674622476884358744667504637017889258583369560115508749710821181285053922948876199812701685908284436535671645926866711343272601303420261694652077946690583758346078020387769952093362573005243754683142469657216099985008477473578770857034708539394081750327196504738437296468373622232739369611450122820886900795969094739653458207200367645054431932237794023848748154608941333708098245487432588433718786726790591351768046089740093508176328479715362691566523580531687360036863, 194950966518694466408411492543439767841267006449314438475435874737617416031256484012335448273518621021499425667627885181805999737406705761658509219613908615589259501721598117766908503963985430337372379741903628821991673728332518609187913579414917138151861998406598561424788168170029357649513682491830116833126443858363270774739850932005303652235110612364961421336953247476349415681942096709325925252689276134447866703843151530066785079276446249034721851921506782182389782912848775233880862284955327593640853286474845185979631796223, 246740778983385856406990812637127830928043419680666440737698135523603055800792611188381169651862094766262864612472435084380268469149282086335427640390276802068662171762911067702957748809159188949955203111210230996951197342618035439026395183183364866792272125627005843289211220632189493455300854151781315798137077352273294185756708530519050893287170354937403921232276023215118101171759346306077749181955254967006203340660864999860450246106503303474926633168697237139749445103748210631068446908008133187999823792593508743221969158143, 259927577923679629623968779551256131134104113029743108639265715011415893430502443576759636912105825651376808073046493158419910440324136543036409928858032571864687096098091504677865551892941859385347286514481390997721912017584499340388632533363031533747091434937559428717362893542827523764519919720743972801729970462891697420169545941657389451195893322295406313671608830772562919937431429713049856045204420150397493551011713150554797163229498122187348567519435461536499408781503837713273837239333225494965922420946272594153915285503, 259927577923827381345822792791962234818916728688584076928768667367727720537067418847665168706181677792090045118364134105923948068669572878507145213504960600231801330003553748379774559179934878513221056465215686349944020552802622162048437844148587476399101857451467769366297489440949489606930683901761625522070410241167367411092046030281826940438045328197685253783777646412478899962097154501456378338938854157036340455665623541280260417779389025422800672155628578050421359366997623982354365846291358472704000887646304644440810061823, 194945683445414635970040885082379898937054772392105980431455461411040063393966232081653502108879837391973584212836230644278108964575161560267082092643012438620099212562343320027076638607862206992992268688117912858532446755389018956991101078200231994838630855749960067573565690201499716554208358668218926919914755113059718214515832923713403223216838847778129440394240029109162456021285814576467089499443926169589900481258737196264265727615475759152541430821171658511909606169221167152795551221833296760404789736079683296594763972608, 259689560617486946551855159791848716232474489691229289953819876530564857576181191109829951748580584023140316763245946226602122824274853902109032911160609653923088563800736757512878961896279001613553817783113482997544367065356023448291104257187861095899320447232227909020101703301639821702089578301209396810574520891058866790601101024583673168467718096762860935066378213193155721641421334611891437753455694266218464188961303425479543249547436878424560188786304323794721411320365685201182149222637346977325536259774485146817546682368, 194950958772252685461768448542288550129723467599427205990284949945004207035145125142162761324333802298854855044227117705805591680902796541959185904869868162539690774870352075212494980846559004347259230932447823623313255197795179442128730598429149922994122361771836055078870109610559648210100857858044613966285907593373342446940266961312678610527077363110423041963356045840413797988206903473183249510263287612281566466861514045096758875781592224232950598547923408734153050038193880656066313223954213053282676273380705929119072780288, 259927570179934317601161477192991305670390809953703547437543670721493529129201883400612905204805308496748813526692672974368189101124440445678005558920428636514953138021531409683291411763138032478930439305926475977096974254777901668620896474213660271988542009181624139214501210124083690949103541390530632081102460151432746426705588588360748588157134180757458591345092514565093937693845713865326212163431852249390149323963940296324475355270153081432578223756376464467338274092112386329876539423043781172951628480583941015474324635648, 259922294848035771635933960238898603272890028431079157963238063983849307088172587311589182042253407770439173893172583460827417613965610974113218247536287941021699064451440807707489569944930329994986856248946949398708948481151034541634935059579451308001693532058387484483186881204346429190642369000850339363071245265177425005185526515374489194303189463272111290934194562166720279882123550965686663592208126079317976853964732565144865738770273180537934472240010473643268022669974021050387898550525865076694257016713933644201205956608, 259927577921315602074304567699958472177102262488287616007218477310426659725462839242271128206892191399965015347964237998355308386797155175504645374507184117990859353610695605447321435301053553339366967302732665362168175454094534193831747560794136451314924674715025978334409359172876070285947692824461529276282934010480977565409544523666389623321461227858943271876907780533907239542779833098545499345453476044175943076549146898947385090431243670420114893340345597313748199413601629131473209613647895909930320567109095533586073780223, 194950958774782933698518425289380575732139510757078787948023009046844246235070326656419993297882770208569039445291718931812236066318393786895527654448510648326522030501392998607686730636314456912097541338772631530116863863405532763052896545631795440909800847322516388691875064365898313261385194457971916802115938796344191041488080979006170613798930464186949891384247013673974955910607440474644943790465469975971819709059729486270317109948473942140067890442730529035066453814776706544175252659152712954972418736665198298493477715968, 194944374292960130528764658932694893578632799720421829607960869711101582090090842941969878883747969552228787719576095873042981307645425517870313467590298744917326419179019021284677469669250448555711076404983801113577078452853396277873675937186423805590264666430499848952018043966837348289544625210840708829123335022534003799450952101227338638266695029567809369579999633987600099390472258890229742185438415842668703854598395506793243632253184757050842851602579049081623396021057759743266800091867086929362694286569700817928860991487, 259926268773921593106528295044457518023512376131906629099200003814168256821437853131101968928858259379648587656833305679133469500698613622980560248611755395861749071489453153495305765941952700031762395832248169430820024482779618156562654314185619297897915456496926426938871622448891032123852632566937916857151576325896960339440291736567309044915023611801676899904449321079467198756767351415231540591852330444635252934285236091823479463402716104132650897911367228485288796818603873498162337354078685882267710044168097793668980670463, 194131167824481874717078612207384651794686266943844299873973150870458011483523089830669696275718468143422479115518225387705074784210832209624219345668832297410572617239200368470341531165777614657877036137675973187721541311701423012163751070947837086446794066714472919089513337721700748111700648384500883979871556036388719969966324897804887367291629254316870175215371264746985565179068015846632700434036834150461662405378626311161598899372360227470951926933684939524610651046504328777235671946843147252217785115466967412752921919487, 259922163155862270756583623555600383257902470732387752297381626286904070558445807260581293317894254649125375553509058290060202402472664292364718391126722527861796641834301141555549820600631918383138623126212587297372327114709604841210833655911762784017631843454227036405533794629712934411170325863653600342645701756929691846214534916144377741676834319556380946061199232446329239144026475703816102632165786132827837800786216124093032627787418665293171085882492292358395052654995779182079005786860846842986081860266856687320258576383, 259652602308474326525246569080806759709238648330961924179927815903496015436500175587244801352200759690608527948597542012066301476651041622999449057889541381782169411576757046575184678885217286003858272131653864759781145088384033737650584024040996270156025687584693810773044358866491306090383633660356703282499782188137166293017673007373782243493744117114908407379774702433269214787237084756307110457193586444327481743507904866307601075676403123852451396172113668980551684831064310856777575983726446169408264570789749765411621044223, 194944622179333523576308488154663626243726227970958818395995186844823193336158287220944712128183532101996226940908880621062499321123218685001835994834678087890908452667631972948964621086084910843929870228744440034841845086397246138423219825987864198881149714765153397059691271306863195698612236181605044920565199147452782274513639300406374222647663184227120840850320584231918322349988777682256906520950433252583319774133232677104197193009258098342060233129119232448858546387131583960747376462472007572061880264683948630152973385727, 259926516660294986154072124266426250688605804382443617887234320947889868067505297410076802173293821929416026878166090427152987514176406790112082775856134738835331104978066105159592917358787162319981189656008808352084791116323468017112198202987059691188800504831579975046544849788916879532920243537702252948593440450815738814502978935746344629295991766460988371174770271323785421716283870207258704927364347854549868853820073262134433024158789445423868279437907411852523947184677697715642913724683606524966896022282345605893093064703, 194944622177324100159093908081060616130274655010721649658755034798982344686874623536629479728751942988296203124588963735007587575625284522599836123636456902098154871553345458603002121982979850704846598898758023244621169007430775763849867599304303378813807968575999964234180767092404460241825843319764967923935218162903670397967638099898090102017934934885690228189084298659426799394504814746200214876641089320797305508772778169711687307497918604482315482316520399015378102398764109949076234505605984417634277936084956031197567254527, 259926516658285562736857544192823240575154231422206449149994168902049019418221633725761569773862232815716003061846173541098075768678472627710082904657913553042577523863779590813630418255682102180897918326022391561864115037356997642538845976303498871121458758642426542221034345574458144076133850675862175951963459466266626937956977735238060508666263517119557758513533985751293898760799907271202013283055003922763854588459618754741923138647449951564123528625308578419043503196310223703971771767817583370539293693683353006937686933503, 194940406544041893575789470382789067578145731788651056748226318795551380254807742707481487849848053456892585323339881387535635081562038092750575529846756417001784757457751774985583516617182946060911605199927794219824269194154744101430701507846216702702570527449613412115623257968445539517706018941149818975604550465784376967603891948717969040758480434072525665984119043658280483700985302427095291020911768729196177797560762350905064066770483895540143716248982533742840388760952750105401448823460194726555728795781744789925153210367, 259922302590935205051127036794120985141051106860254175707555706033886461204388664061801744228469671419483886355082909220418523530887684050901663112870228913969704033419229557508634643356699122394326370489548023527862314879833879059400285714481514798077483288922197523770898003106342007558257122394737618259749737846008165300618170861296225431430628371019512081118544408835670276484497992399782967342351059292317922551868868432471910414431492800269741516960863878670225990257412997697238454041848213694333885036373532722003384991743, 259922302069970021379969050726434697676008924569942035334620845296199674811614107612441914906718815871645726417346810368557047866296436997862586212034347292943270994454631376762570399783663328467807212697959326360318725127493716028009750150150538804221334026007083812659959596123196545510023158335545008975376101634909560807428983375960860238064763159879083192616908903273920508514385674717805685749423473584075679087413526244850753570283897971994051222205481665317097167471364264275401998621574854271348896405432761886343308509183, 194945365838453702718939975820569824239006512722569784760098138245988027074360620057869211861490219751298544604907234865121053361556598186396403576567816116811654553133470827941826075336588297708586251700026356798636144987028795720071851492392185378753804859769114041382710953326940737925815069093898053194890791522209117699701700912295678174981184740993744173254062256353334325066958012330531799439703212479069645363263571262961802954667001149752286088256022882753905474990066573603491389206299382891403798698053142466777514508287, 259927260319415165296703611932332448683886089134054584251337272349054701805707630247001301906600509578718344542164444671211541554609786291506650357589272767756077205443904960152454371609290549184637571127290725115879091016955017598760829869391380871061455649835540619369564531808994421760123076449995261222919032825572074239691040547635648581629513323227611703578511943445201424433253104855533597846117127081036194442950411847992038785816532496834094134564811062157570875787612687358386926468510981844308814455651539442517634187263, 191084638117804527620899064400617811359217232912758748866374017206790279305138854344598173698385705712297699750644487947010602865425098529205226082609527489000724374123060545123365140347714733093130777977653800014715227345809715875817547384208774129731372220297954135051373313246897860465818466278597521024235045220487163647966037374472865082154243719861302530015771510612721667910554683297481821928205425066491898463418039846501593212205926121910276414940167405939474386645810160071173537162458558949470650734243594609479460585472, 194945683442718167046205143439493506689224536618258309148026580908349218699155433387627546866995535823957008135789283352329422247270948437926163147836575920920264443787657372467237255620239607909295967087217022680478965987658277461699654156363836041439440644871132850730509315060773839930211912364646764773701729159528740880180206306317419044547564740061538783347159143680695820571136337188048057638790505548430944471324872565524561332079966775105540521210647282132834007983957723958378299977121626542060906663347875618413795606527, 194945691189348331438212054322545006598904160433167776202293769955260007256137135728204786853627066026010955991970043036397478279915288985350673950505449610137903818868367775741584763028582133287448172583859054453240572900598723226375088908601187083478493570211128491403818983390349055818698461329229774858976326141820148446405977894790267618103152770423367953524410169480611603332075361716031118949299950455027013452719831169778942964872793994650968083293829672707650709543987196574738495723708804442967163166966741955736311431168, 259927570177381906606133398459793364515252874447225820236380168766206715863291935595719843462144962765927643568830425606235939071457027750421053516644746946473054747304671149732813310880333627044911063406991523767460049308884829924447759730393181362675061960253857554504156065984026731021457590163450681337221362981720547333519399552589525228435147305213704758746737640162458092231990285958981469895597451758738830105088052925432707853173925434921688240867687583118007096038835599709530265111772388227367947136222036874444526321663, 194945675693908664756851537256026977428558831835444559823590844605838980320340345801193712917745186546382813861173319692576811196531421942308306896625513813287690118601378874589731890728750050395005654817244134462441258180250520077542091070039534845283233987450989185485414357233899627866166591730053377063405645447671200947847558410634117504670234622641095246515418087192019332446377872031068792495698159043911883646284735698069596694676248732837194415743616422977668535287893491103753571616917326711689251058086430787849670361087, 259927570174870127334615173367789601873438408246929359314829978708905655051687355990325802962855476373802613798430529498667299389584610047418553677646970464232112770911813006800360187001452301871056974244508502779684204210176741956231069447038730337590884777517415763472267935715953311700474599086150585091433886751034157487836898045974087911318563204874962776839867774283886431812672964556070590902112073645878432725971576283099832525825780079919002462052404602381333936085439604858649108879128925664594266815684827763589790040063, 194940408088283789705194256946702339765679551730915231317283166024243567229303284103737586813024287335360888165196008320735311496724441898687476545679737698732911843786938049857764077353421662946405622294489097504413835879887226961051887714162706924454702473814026538520445746779983738058048933265248990885744937091776854093205818215888831604034385322331096142327712585804137309497274450988726891159846530410212971178327090511373386175819563111712210504111105078772896318611716078904166620434318184090082546590496343435920415916032, 194945683442865918768059156680199610374037152277099277437529533264661045805720408658533078661071387964670245181106924299833459875616384773396898432483503949287378677693119616169146262907232627037169737037951318032701074522876400283359459467149391984091451067385041191379443910958895805772622676545664417494042168937804410871102706394941856533789716745963817723459327959320611800595802061976454579932524939555069791375978782956250024586629857678340992625846840398646755958569451510227458828584079759519798985130047907668700690382847, 130201806268281828914726656878727030436802968777679506993614928087835190811900870024962588522081154941378482860297312609940806334044274728552447774968130251743447350061868035750890815739934507242754098780472726905913309114201307823842766004807311857946584293166331558901019767590682281303758465835373851357594926929118872449334936787456149271422253396640344246880319909358046874556349220538119352685027793345580830289159740084701871737349751204066288089066424752627270993464910997328191074350632246740104558285815896707623171391487, 259911767421078099825214285559286657115546823475492784999192451491453998926492362811074224129377850218253393208865397919991665712247713345786492404815563831907200112405595481134507408057136656170962957142250792536831176420464401314414336819301356290381140128919693862639987823057378958693397390777224255507802525018148419548273090299941816241347814223922958945167227107582368034496394049683139995372100893195904411336068357975958585417946885592454388819420985014135759863226467069801219994305440662691352180427126667846173027467263, 238346280368002368234919029970025461304062764694538648985871466574438432423277250468511455163827123433551189978405124542834390890003839444834933863093026931877993165660548155809048577924434670936209181673906714252692117920632396517142421280864290025201453001246824415298728492680263142393660551172790807353355298065307641218787691842658390044980292196433873764899414958924943386128874961660361363627545537155008346526340895506865841091615711140330490872370196032755650195446709436834049047278796207382581822771952789144084114571263, 129963796705834457865420339477584440998886648515205249509891133896906519258880177734179635065856430467769986096850585862174740057194688184983475127208311269151582775841073383580478365873075476377377477257659733926360701924779429603512973787781512681857362731216935328706620260768238412056744502746052616087066987668744992813230449223679073851732837312645746590601605607986108658503924841284684578275051635362409145154157103213856939631627035001058270054096352611954654130693164296199496684150225812544478466065006440838966393438207, 194940408113516090004813368128287196539553990869481590957149854673395841352936935992629778946327936665663944579316141130737337477416332088702294781258871743126845138992252718051274796789654504509048685631138386280144420981762151830005139663566023030851782378626723412842251361281762454795747186278538634201883540226804396792995770850727143829362894130292782139983342076710788798209563651676827540928220199999517728011259529465084656111115595858257897679304805667687839354747082801873306910349315380664147418272209675925321645293567, 311722673464347318984754448748890455372922996092151240228937269626669730532139621377513259696972384593682664549729644890470756662202470191445674421411733453013084824073345199913586045081861440426006522538474599314194143372544257317715373560182560359099922915693432421276064799114243177289608861507878523826165318655636250725746048165859021299935498937171271451556725710306985200538054438831079547588369169568972752420347705584890686077256034650556734679477485416543414845901294324385963984170219732140904839550191905718962088837119, 324904195505964818731316742606314316467904884611620655730704587001684729717501763085745667940068633111732185197854300999716611467668414302971069091889669718890630062078620039406840109162587449013014244054456530854310161254007187858808658261844607687317872107582466568089330414932552907186322033653344235031661033072510290047582571219397909854055137598540260726633018417842014682433575487477098887833739597933129275956934443520965535729069546589703759808866558892550171190356044977615192523347883392632365760310978538741405392568319, 324909402209740974502422030308443364560570070010952298284804188850924765593427671360144104611961518270255444745016522255911266529316830313253089947480315579864133439153371364599235243606214659564835086930179902472920503155476465750400896529563933701776942923209238377411195210339213329072467074570415880359296336079767027060997656272157573894960516609419794615066767919447215437942233831266855669384629587823500478354070841706032638138541446202310497506006422636684967487492400259879014117120214696993759338620862025413383898005504, 324908411139247025314621180304585865020033807833691248641233303005115694149568643914893659818972522643135802999103383347188563961731660732820329685679370203987000176174213723024258714528384353656949237753286759879107061067283219521227824353302694363429109548708853120207887924056511827910441858031959383979991700769629583477946317370578030915314592099353425288837983672843160998127094999796203811689468918524730403668146459339772158969796981298645931574934096757822708903993856337458867309030029182323444309451281749982677806612479, 324909472402277064652068203811721096621981838899772415498457611413493334456809849431403218252002481227384815285221447804445796579850343280614892155528640768935282005921129737657949731573755804815418286729997033679411121484020756072520725937793331943622575464781452556321262937654929754120255700180558737304311175313843934105398884159006360029969789810092810802201357467625774338909074925623547297751867390646142492156235987483977620921580775017501922939649133776717413600211147742886368746875859494862835336324707492509326193459199, 259932542918334398929718359775428784905075435090863324638851571927603333138480650553700784895864099144878821078536896223339025583709339555715677743481560671395811685268989796820870616892151037012082411099852855386453312958734745241611196960809073231528925051026603751300043513959499676649609728011906951165140302422380229193455461529739444594551527311982234623061076913693345211839241724728600442960659776786976306705422195231774106559736429654172727602635563459940739993343036443865868633019514641714289475036584146406203933589504, 324100162400127852493543087499688403703557320501017888773569716999695735428381459850680949063825179630807713001767011950292699350674515861230097752126169379050949237996570822880101097635111410360275329330590690886989845847800215583754285241148031576049073323863923912805210592107853338696807882137932235779934833443788445033523435385594471588593026685011030552761365875491786289446465345738434204542594325866008877796582026618324612708920987598547596202976906267077383798980265272442461486701439908564773570753847554566277478481919, 324671447351984465424697649916354207413088634904000711716482642987571549245432096138153525075394677306808560520304742414566597316572317337199346084740986647562875354174105510613807383958505874230310922908311901813275578284462187736671928856583455981651430037286805737624831847310960065923073477764114525213114938590033106271131073997110052263701679282710163633390615211752351352535377490532580314543988620821499360470889181349897106396069479511313601723628206731350167514219286817991957639856120210697995458425183221645862124912639, 324909470835333116459794282813314993262989622976593463247272134637488912558605857660512159129071565928327640430309789287250738569411646529599514653695167928597052880017669717987450201191039698932119516705111249525894578362023701664870453729276171133389042099155022889207639789096951503893498869443097224913862216755794762874554819274690677244637229214949081177623025402406827182322897113375276742124761141739511195184735435810971587111402544772691286268488117763073328038001600517006572224785202808826933389311564053743304106311679, 273114376864305844215118276256973164630993191611211955192214937300930342049983470324675550709020223853095534885585243364343637075276222754546546607781376405486719046720561989982068621372458822858455352306904715540992370896791739590485431832810199071668934194904406780605617407224239977219163204696996348426088853074630358134158008552200712359899458302933536321363321473519818693758601393893936638069356061848726189296833859680381436403089747473179537737301608198089573761276620699408095851189684658435240302268193667062698988273664, 311722673466238541024485818229928582538524476525315634334575059787461117496171304845104066661143291994812098729795449018522438305024055285471086064892412216112147018063261919298021338355372085262790777907873579822637132623336229434960881538237676425045656323871459181582427626610204340072466643024904478646522947817564826609554049300251821162235044612720441884992486550497909744853775716122683032948169924853949992799917758586176615735494638211970521618820757307921615813395616110407598747093289821714123909741035786795892500070399, 311722673466356742401969028822493465486374569052388408966177421672510579181423285061828492096403973707382688366049561776525668407700404353847674292609954638805838405187631714259548544184966500565089793868461016104414819451510727692288725786866121179167264661882585854101575303328701912746395254369718600822795299640185362602292049371151371153628766217442265037082221603009842528873508295953408250783157472059261070323640886898756986339134550934558883302529711801132753373864011120266668909156334502191123783806621673007645877862399, 324904189328997234213697596350661227717769604842563957454477198086915981819519597500721272087363697597858973830429793266917905807018799079223465028557744591966121716761874939918117866217632581471038175676211317715951894511077256420323913436578646800309344322124814062470040459686400113024950376356947547391099486568540381545174866150714459600951518045505978821258644249258587379248418643490688461998622040681284525933651573150175101569919804527619742518548798653046933423467520134805283435812737464029599272774312330619941325635584, 259689552868511223575415788712587820326394592292219451303693318827203813702480506343627394530994901087263730812647636500907469441646711529086599464721753514377510725470813235470725963806922297580405514318564512508256787155827877889766260196229809464259602064483937368606090138560832962767782479330717220939299221055983759885459232855154644539936766600137554121159295658781912592749765076604667637144089328106672414012085864122533995237571802809229107898504135571209828953468344709386180946361265149182316762347047615559267268952063, 324908403395335492604728113050526672910906312141455598113820437314342524353382486558978204843336671830205416776767217097194800290643348758057348120513972236724262704954008603865036941200713380231674399350155762587232251202356233675092807319519572666187048397624770947474974820252380783522313369998101183948981195707610503744694547417578897876878411951175413758885277439040786538355760343561522830227245112366254356673363037295975691000469008991751277613455320504675385574895784268769161699404226567684775874901472103095191652532224, 259927260205875354637987137111727072089631586097712502182793534141231161765852383319645394749011932047631337067823258561733826052559234299020120870657429369047144160791443787420477721919505000370039052485521461700799787128588535294283438796230916740124046469022676247695774313897169770159571341546980028277308085209633469715295847448970725706561615361203245316543024149173975170914135305243599537678932353584680395165535998328857264563000808164217187239404618069100755096811913008305753197718230185098062812889535393841395965886463, 246740778985277078446722182118165958093644900113830834843335925684394442764824294655971976616033002167392298792538239212431950111970867180360839283870955565167724365752827787087393042082669833786739458480609211505394186593410007556271903161238480932738005533805032603595574048128150656238158635668807270618494706514201870069564709664911850755586716030486574354668036863406042645487480623597681234541756010251983443720230918001146379904345106864888713572511969128517950412598069996652703209831078222761218893983437389820152380391423, 246740778985395279824205392710730841041494992640903609474938287569443904450076274872696402051293683879962888428792351970435180214647216248737427511588497987861415752877197582048920247912264249089038474441196647787171873421584505813599747409866925686859613871816159276114721724846648228912087247013621392794767058336822406062302709735811400746980437635208397506757771915917975429507213203428406452376743557457294521243954046313726750507985019587477075256220923621729087973066465006511773371894122903238218768049023276031905758183423, 259922612929357301692390729118672210653961176201015071291061500896930064712295430959355935465018219474479578419520782225384879960716165285166296504690092536159569533214483260864155753289466974796328144318262091151490255280675029787900630055184490706932281269504808872594785113896929794024854330836870713059085628004523423126459255552980318658635101345888705619534520583041591583091119015471413944290651540028756085932072529448467780089459821122481736767834741975288583213037332466173295665078178149908950651024203029399717023842303, 376704567945308781562518084860653079817802572503636039720176403729736405263486631566645349742082674421102464486986854696561244855255658296555921202433190103957507476383779332124214341354563691902057841965738967631437089402470479196404351937181755851407573705759858999262918377596296861123916868863975731854193559958999207265735387801198991706583827519405138981881175397398852299904349531356081345994783084170939301500034546169920921908405565997638542725786273595947080246698840438140859521432431331093809855307790302694702208516095, 389886089986926281309080378718076940912784461023105455221943721104751404448848773274877757985178922939151985135111510805807099660721602408081315872911126369835052714389054171617468405435289700489065563481720899171553107283933409737497636638843803179625522897648893146076183993414606591020630041009441443059689274375873246587571910854737880260703466180774128256957468104933881781799870580002100686240153512535095825036621284105995771560219077936785567855175347071953836591153591091370088060610094991585270776068576935717145512247295, 389890297876296955182491749162289297355785888552940397605059571417409199084729496748110294888446961657625216714024426903285288483696536863167594901535428887668685357264442736075665237473415631707725718777420130904475197232282455553781785696518768158494699187691197525461828398734434467356621377354198391977009437010973460284683887052918868283526740533409281289209727126132653637722055436086524628633659026968220905753049877881005926831618540338833085659764108684079050975693330382524057236666438166637680890659070500070931772211200, 324908409572303077122347259306179761661041591910512296390047826229111272251364652144002600696041607344078628144191724829993505951292963981804952183845897363648771050270753703353759184145668247773650467728400975725590517945286165113577552144785533553195576183082423453094264775498533577683685027294497871589542742211580412247102252486262348129982031504209695664259651607624213841540917187547933256062362669618099106696645907666766125159618751053835294903773080744178623341784309111579070786939372496287542362438138311216655719464959, 376705560946097713325982217407366864408515478825785259160593200993595119070136836993670641649338169789271822932954270224408341060376560817636270969793015680580193885579146705104321120988342742960417524013297024563376384421068422859020916605799330169812971492090065247439807045098515012169250190098505310485156656562713463756243009532310891015862525539499607456533843130903231972963616574724323384068770111502592981082355913081246670476420491863947502677783812341584833076396018584849881666810309605918725975357144918585381692112895]
def dec (l : List (List ℕ)) : List (List ℕ) := l.map (fun s => s.map (fun i => ELEM.getD i 0))
def F8 : List (List ℕ) := dec [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 7], [0, 1, 2, 3, 4, 5, 8], [0, 1, 2, 3, 4, 5, 9], [0, 1, 2, 3, 4, 5, 10], [1, 2, 3, 4, 5, 11], [0, 1, 2, 3, 4, 5, 11], [0, 1, 2, 3, 4, 5, 12], [1, 2, 3, 5, 13], [0, 1, 2, 3, 5, 13], [1, 2, 3, 4, 5, 13], [0, 1, 2, 3, 4, 5, 13], [0, 1, 2, 3, 4, 5, 14], [0, 1, 2, 3, 4, 5, 15], [0, 1, 2, 3, 4, 5, 16], [0, 1, 2, 3, 4, 5, 17], [0, 1, 2, 3, 4, 5, 18], [0, 2, 3, 4, 5, 19], [0, 1, 2, 3, 4, 5, 19], [0, 1, 2, 3, 4, 5, 20], [0, 1, 2, 3, 4, 5, 21], [0, 1, 2, 3, 4, 5, 22], [0, 1, 2, 3, 4, 5, 23], [0, 1, 2, 3, 4, 5, 24], [0, 1, 3, 4, 5, 25], [0, 1, 2, 3, 4, 5, 25], [0, 1, 2, 3, 4, 5, 26], [0, 1, 2, 3, 4, 5, 27], [0, 1, 2, 3, 4, 5, 28], [0, 1, 2, 3, 4, 5, 29], [0, 1, 2, 3, 4, 5, 30], [0, 1, 2, 3, 5, 31], [0, 1, 2, 3, 4, 5, 31], [0, 1, 2, 3, 4, 5, 32], [0, 1, 2, 3, 4, 33], [0, 1, 2, 3, 4, 5, 33], [0, 1, 2, 3, 4, 5, 34], [0, 1, 2, 3, 4, 5, 35], [1, 2, 3, 4, 5, 36], [0, 1, 2, 3, 4, 5, 36], [0, 2, 3, 4, 5, 37], [0, 1, 2, 3, 4, 5, 37], [0, 1, 3, 4, 5, 38], [0, 1, 2, 3, 4, 5, 38], [0, 1, 2, 4, 5, 39], [0, 1, 2, 3, 4, 5, 39], [0, 1, 2, 3, 5, 40], [0, 1, 2, 3, 4, 5, 40], [0, 1, 2, 3, 4, 41], [0, 1, 2, 3, 4, 5, 41]]
def F7 : List (List ℕ) := dec [[0, 1, 3, 4, 5, 42], [0, 1, 2, 3, 5, 43], [0, 1, 2, 3, 4, 44], [0, 1, 2, 3, 5, 45], [0, 2, 3, 4, 5, 46], [0, 1, 3, 4, 5, 47], [0, 1, 2, 3, 5, 48], [0, 1, 2, 3, 4, 49], [1, 2, 4, 5, 11, 50], [1, 2, 3, 5, 11, 51], [1, 2, 3, 4, 5, 52], [1, 2, 3, 4, 5, 53], [1, 2, 3, 5, 13, 54], [1, 2, 3, 5, 13, 55], [1, 2, 3, 5, 13, 56], [1, 2, 3, 5, 13, 57], [1, 2, 3, 5, 13, 58], [1, 2, 3, 5, 13, 51], [1, 2, 3, 5, 13, 59], [1, 2, 3, 5, 13, 60], [1, 2, 3, 5, 61], [1, 2, 3, 5, 13, 61], [1, 2, 3, 5, 6, 13], [1, 2, 3, 5, 7, 13], [1, 2, 3, 5, 8, 13], [1, 2, 3, 5, 9, 13], [1, 2, 3, 5, 10, 13], [1, 2, 3, 5, 11, 13], [1, 2, 3, 5, 13, 62], [0, 1, 2, 3, 5, 13, 59], [0, 1, 2, 3, 5, 13, 60], [0, 1, 2, 3, 5, 61], [1, 2, 3, 5, 13, 63], [1, 2, 3, 5, 64], [1, 2, 3, 5, 13, 64], [1, 2, 3, 4, 5, 13, 59], [1, 2, 3, 4, 5, 13, 60], [1, 2, 3, 4, 5, 61], [1, 2, 3, 5, 12, 13], [1, 2, 3, 4, 5, 64], [0, 1, 2, 3, 5, 64], [0, 1, 2, 3, 4, 5, 59], [1, 2, 3, 5, 14, 13], [0, 1, 3, 4, 5, 65], [0, 1, 2, 3, 5, 66], [1, 2, 3, 5, 13, 15], [1, 2, 3, 4, 5, 13, 15], [1, 2, 3, 5, 16, 13], [1, 2, 3, 4, 5, 67], [0, 1, 2, 3, 5, 68], [0, 1, 2, 3, 4, 69], [1, 2, 3, 5, 17, 13], [1, 2, 3, 4, 5, 70], [0, 1, 2, 4, 5, 71], [0, 1, 2, 3, 5, 72], [0, 1, 2, 3, 4, 73], [1, 2, 3, 5, 18, 13], [1, 2, 3, 4, 5, 74], [0, 1, 3, 4, 5, 75], [0, 1, 2, 3, 5, 76], [0, 1, 2, 3, 4, 77], [2, 3, 4, 5, 19, 11], [2, 3, 5, 19, 13], [0, 2, 3, 5, 19, 13], [2, 3, 4, 5, 19, 13], [0, 2, 4, 5, 19, 50], [0, 2, 3, 4, 5, 78], [1, 2, 3, 5, 19, 13], [0, 2, 3, 4, 5, 79], [1, 2, 3, 5, 20, 13], [1, 2, 3, 4, 5, 80], [0, 1, 3, 4, 5, 81], [0, 1, 2, 3, 4, 82], [1, 2, 3, 5, 13, 21], [1, 2, 3, 5, 22, 13], [1, 2, 3, 4, 5, 83], [0, 1, 3, 4, 5, 84], [0, 1, 2, 3, 5, 85], [1, 2, 3, 5, 13, 23], [1, 2, 3, 4, 5, 86], [0, 1, 2, 3, 5, 87], [1, 2, 3, 5, 24, 13], [1, 2, 3, 4, 5, 88], [0, 2, 3, 4, 5, 89], [0, 1, 2, 3, 5, 90], [0, 1, 2, 3, 4, 91], [1, 3, 4, 5, 11, 25], [1, 3, 5, 25, 13], [0, 1, 3, 5, 25, 13], [1, 3, 4, 5, 25, 13], [0, 3, 4, 5, 19, 25], [0, 1, 4, 5, 25, 50], [0, 1, 3, 4, 5, 92], [1, 2, 3, 5, 25, 13], [0, 1, 3, 4, 5, 93], [1, 2, 3, 5, 26, 13], [1, 2, 3, 4, 5, 94], [1, 2, 3, 5, 13, 27], [1, 2, 3, 5, 28, 13], [1, 2, 3, 5, 13, 29], [1, 2, 3, 5, 30, 13], [1, 2, 3, 4, 5, 95], [0, 2, 3, 4, 5, 96], [0, 1, 3, 4, 5, 97], [0, 1, 2, 3, 4, 98], [1, 2, 3, 5, 11, 31], [1, 2, 3, 5, 51], [0, 1, 2, 3, 5, 51], [1, 2, 3, 5, 31, 51], [0, 2, 3, 5, 19, 31], [0, 1, 3, 5, 25, 31], [0, 1, 2, 5, 31, 50], [0, 1, 2, 3, 5, 99], [1, 2, 3, 5, 13, 31], [1, 2, 3, 4, 5, 51], [0, 1, 2, 3, 5, 100], [1, 2, 3, 5, 32, 13], [1, 2, 3, 4, 5, 101], [0, 2, 3, 4, 5, 102], [0, 1, 3, 4, 5, 103], [0, 1, 2, 3, 5, 104], [1, 2, 3, 4, 11, 33], [1, 2, 3, 13, 33], [0, 1, 2, 3, 13, 33], [1, 2, 3, 4, 13, 33], [0, 2, 3, 4, 19, 33], [0, 1, 3, 4, 25, 33], [0, 1, 2, 3, 31, 33], [0, 1, 2, 4, 33, 50], [0, 1, 2, 3, 4, 105], [1, 2, 3, 5, 13, 33], [0, 1, 2, 3, 4, 106], [1, 2, 3, 5, 34, 13], [1, 2, 3, 4, 5, 107], [0, 1, 3, 4, 5, 108], [1, 2, 3, 5, 13, 35], [0, 1, 2, 3, 5, 13, 35], [0, 1, 2, 3, 4, 5, 60], [2, 3, 4, 5, 36, 19], [1, 3, 4, 5, 36, 25], [1, 2, 3, 5, 36, 31], [1, 2, 3, 4, 36, 33], [1, 2, 3, 4, 5, 109], [1, 2, 3, 5, 36, 110], [1, 2, 3, 4, 5, 111], [1, 2, 3, 4, 5, 62], [1, 2, 3, 5, 36, 13], [0, 1, 2, 3, 5, 110], [2, 3, 4, 5, 37, 11], [2, 3, 5, 37, 13], [0, 2, 3, 5, 37, 13], [2, 3, 4, 5, 37, 13], [0, 3, 4, 5, 37, 25], [0, 2, 3, 5, 37, 31], [0, 2, 3, 4, 37, 33], [0, 2, 3, 4, 5, 112], [2, 3, 4, 5, 37, 36], [0, 2, 3, 4, 5, 113], [1, 2, 3, 5, 37, 13], [1, 3, 4, 5, 38, 11], [1, 3, 5, 38, 13], [0, 1, 3, 5, 38, 13], [1, 3, 4, 5, 38, 13], [0, 3, 4, 5, 38, 19], [0, 1, 3, 5, 38, 31], [0, 1, 3, 4, 38, 33], [0, 1, 3, 4, 5, 114], [1, 3, 4, 5, 38, 36], [0, 3, 4, 5, 38, 37], [0, 1, 3, 4, 5, 115], [1, 2, 3, 5, 38, 13], [1, 2, 5, 39, 13], [0, 1, 2, 5, 39, 13], [1, 2, 4, 5, 39, 13], [1, 2, 4, 5, 39, 116], [0, 2, 4, 5, 39, 117], [0, 1, 4, 5, 39, 118], [0, 1, 2, 5, 39, 119], [0, 1, 2, 4, 39, 120], [1, 2, 4, 5, 39, 36], [0, 2, 4, 5, 39, 37], [0, 1, 4, 5, 39, 38], [0, 1, 2, 4, 5, 50], [1, 2, 4, 5, 39, 11], [1, 2, 3, 5, 39, 13], [1, 2, 3, 4, 5, 116], [0, 2, 4, 5, 39, 19], [0, 2, 3, 4, 5, 117], [0, 1, 4, 5, 39, 25], [0, 1, 3, 4, 5, 118], [0, 1, 2, 5, 39, 31], [0, 1, 2, 4, 39, 33], [0, 1, 2, 3, 5, 119], [0, 1, 2, 3, 4, 120], [1, 2, 3, 5, 40, 11], [1, 2, 3, 5, 40, 121], [0, 1, 2, 3, 5, 122], [0, 2, 3, 5, 40, 19], [0, 1, 3, 5, 40, 25], [0, 1, 2, 3, 40, 33], [0, 1, 2, 3, 5, 123], [1, 2, 3, 5, 40, 36], [0, 2, 3, 5, 40, 37], [0, 1, 3, 5, 40, 38], [0, 1, 2, 5, 40, 39], [0, 1, 2, 3, 5, 63], [1, 2, 3, 5, 40, 13], [1, 2, 3, 4, 5, 121], [1, 2, 3, 4, 41, 11], [1, 2, 3, 41, 13], [0, 1, 2, 3, 41, 13], [1, 2, 3, 4, 41, 13], [0, 2, 3, 4, 41, 19], [0, 1, 3, 4, 41, 25], [0, 1, 2, 3, 41, 31], [0, 1, 2, 3, 4, 124], [1, 2, 3, 4, 41, 36], [0, 2, 3, 4, 41, 37], [0, 1, 3, 4, 41, 38], [0, 1, 2, 4, 41, 39], [0, 1, 2, 3, 41, 40], [0, 1, 2, 3, 4, 125], [1, 2, 3, 5, 41, 13]]
def F6 : List (List ℕ) := dec [[1, 3, 5, 13, 126], [1, 2, 3, 13, 127], [1, 2, 3, 5, 13, 127], [2, 3, 5, 13, 128], [1, 2, 3, 13, 129], [1, 2, 3, 5, 13, 129], [1, 3, 5, 13, 130], [2, 3, 5, 13, 131], [1, 3, 5, 13, 132], [1, 2, 3, 13, 133], [1, 2, 5, 13, 134], [1, 2, 3, 5, 13, 135], [1, 2, 3, 5, 54, 59], [1, 2, 3, 5, 13, 136], [1, 2, 3, 5, 59, 57], [1, 2, 3, 5, 13, 137], [1, 3, 5, 13, 138], [1, 3, 5, 13, 59, 138], [1, 2, 3, 5, 59, 51], [1, 2, 3, 5, 13, 139], [1, 2, 3, 13, 59, 140], [1, 2, 3, 5, 59, 141], [1, 2, 3, 5, 13, 142], [1, 2, 3, 5, 55, 60], [2, 3, 5, 13, 143], [1, 2, 3, 5, 13, 143], [2, 3, 5, 13, 60, 143], [1, 2, 3, 5, 56, 60], [1, 2, 3, 5, 13, 144], [1, 2, 3, 5, 51, 60], [1, 2, 3, 5, 13, 145], [1, 2, 3, 59, 60], [1, 2, 3, 5, 59, 60], [1, 2, 3, 13, 59, 60], [1, 2, 3, 13, 140], [1, 2, 3, 13, 60, 140], [1, 2, 3, 5, 60, 141], [1, 2, 3, 5, 13, 146], [1, 2, 3, 5, 147], [1, 2, 3, 5, 61, 148], [1, 2, 3, 5, 61, 149], [1, 2, 3, 5, 61, 59], [1, 2, 3, 5, 61, 60], [1, 2, 3, 5, 13, 148], [1, 2, 3, 5, 13, 149], [1, 3, 5, 13, 42], [1, 2, 3, 13, 44], [2, 3, 5, 13, 46], [1, 3, 5, 13, 47], [1, 2, 3, 13, 49], [0, 2, 3, 5, 13, 143], [0, 1, 2, 3, 59, 60], [1, 2, 3, 5, 64, 150], [1, 2, 3, 5, 64, 151], [1, 2, 3, 5, 152], [1, 2, 3, 5, 13, 150], [1, 2, 3, 5, 59, 64], [2, 3, 4, 5, 13, 143], [1, 2, 3, 5, 64, 60], [1, 2, 3, 5, 13, 151], [1, 2, 3, 4, 59, 60], [1, 2, 3, 5, 13, 59], [1, 3, 5, 13, 65], [1, 2, 3, 13, 15, 59], [1, 2, 3, 4, 15, 59], [1, 2, 3, 5, 153], [1, 2, 3, 5, 154], [1, 2, 3, 13, 69], [1, 2, 3, 5, 155], [1, 2, 3, 5, 156], [1, 2, 5, 13, 71], [1, 2, 3, 5, 157], [1, 2, 3, 13, 73], [1, 2, 3, 5, 158], [1, 3, 5, 13, 75], [1, 2, 3, 5, 159], [1, 2, 3, 13, 77], [2, 3, 5, 19, 13, 59], [2, 3, 5, 19, 13, 60], [2, 3, 5, 19, 61], [2, 3, 5, 19, 64], [2, 5, 19, 13, 50], [2, 3, 5, 13, 78], [2, 3, 5, 13, 79], [1, 3, 5, 13, 81], [1, 2, 3, 13, 82], [2, 3, 5, 22, 13, 54], [1, 2, 3, 22, 13, 59], [1, 2, 3, 5, 160], [1, 2, 3, 5, 13, 160], [1, 3, 5, 13, 84], [1, 2, 3, 5, 161], [1, 2, 3, 13, 23, 60], [1, 2, 3, 5, 162], [1, 2, 3, 5, 13, 162], [1, 2, 3, 5, 163], [1, 2, 3, 5, 164], [1, 2, 3, 5, 165], [2, 3, 5, 13, 89], [1, 2, 3, 5, 166], [1, 2, 3, 13, 91], [1, 3, 5, 25, 13, 59], [1, 3, 5, 25, 13, 60], [1, 3, 5, 25, 61], [1, 3, 5, 25, 64], [3, 5, 19, 25, 13], [1, 5, 25, 13, 50], [1, 3, 5, 13, 92], [1, 3, 5, 13, 93], [1, 2, 3, 28, 13, 60], [1, 2, 3, 5, 13, 167], [1, 3, 5, 13, 29, 57], [1, 2, 3, 13, 29, 59], [1, 2, 3, 5, 13, 168], [2, 3, 5, 13, 96], [1, 3, 5, 13, 97], [1, 2, 3, 13, 98], [1, 2, 5, 51, 134], [1, 2, 3, 5, 51, 135], [1, 2, 3, 5, 51, 145], [1, 2, 3, 5, 169], [2, 3, 5, 19, 51], [1, 3, 5, 25, 51], [1, 2, 5, 50, 51], [1, 2, 3, 5, 51], [1, 2, 3, 5, 170], [1, 2, 3, 5, 171], [2, 3, 5, 13, 102], [1, 3, 5, 13, 103], [1, 2, 3, 5, 172], [1, 2, 3, 13, 33, 173], [1, 2, 3, 13, 33, 174], [1, 2, 3, 33, 61], [1, 2, 3, 33, 64], [2, 3, 19, 13, 33], [1, 3, 25, 13, 33], [1, 2, 3, 33, 51], [1, 2, 13, 33, 50], [1, 2, 3, 13, 105], [1, 2, 3, 13, 33, 59], [1, 2, 3, 13, 33, 60], [1, 2, 3, 5, 13, 173], [1, 2, 3, 5, 13, 174], [1, 2, 3, 13, 106], [1, 2, 3, 5, 64], [1, 3, 5, 13, 108], [1, 2, 3, 13, 35, 59], [0, 1, 2, 3, 35, 59], [1, 2, 3, 5, 13, 60], [0, 2, 3, 4, 5, 143], [2, 3, 5, 37, 13, 59], [2, 3, 5, 37, 13, 60], [2, 3, 5, 37, 61], [2, 3, 5, 37, 64], [3, 5, 37, 25, 13], [2, 3, 5, 37, 51], [2, 3, 37, 13, 33], [2, 3, 5, 13, 112], [2, 3, 5, 13, 113], [1, 3, 5, 38, 13, 59], [1, 3, 5, 38, 13, 60], [1, 3, 5, 38, 61], [1, 3, 5, 38, 64], [3, 5, 38, 19, 13], [1, 3, 5, 38, 51], [1, 3, 38, 13, 33], [1, 3, 5, 13, 114], [3, 5, 38, 37, 13], [1, 3, 5, 13, 115], [1, 2, 5, 39, 13, 59], [1, 2, 5, 39, 13, 60], [1, 2, 5, 39, 175], [1, 2, 5, 39, 61], [1, 2, 5, 39, 64], [1, 2, 5, 39, 176], [2, 5, 39, 13, 117], [1, 5, 39, 13, 118], [0, 4, 5, 117, 118], [1, 2, 5, 39, 177], [1, 2, 39, 13, 120], [2, 5, 39, 37, 13], [1, 5, 39, 38, 13], [1, 2, 5, 13, 50], [1, 2, 3, 5, 175], [1, 2, 3, 5, 176], [2, 5, 39, 19, 13], [2, 3, 5, 13, 117], [1, 5, 39, 25, 13], [1, 3, 5, 13, 118], [1, 2, 5, 39, 51], [1, 2, 39, 13, 33], [1, 2, 3, 5, 177], [1, 2, 3, 13, 120], [1, 2, 3, 5, 61], [1, 2, 3, 5, 141], [1, 2, 3, 41, 13, 178], [1, 2, 3, 41, 13, 179], [1, 2, 3, 41, 61], [1, 2, 3, 41, 64], [2, 3, 41, 19, 13], [1, 3, 41, 25, 13], [1, 2, 3, 41, 51], [1, 2, 3, 13, 124], [2, 3, 41, 37, 13], [1, 3, 41, 38, 13], [1, 2, 41, 39, 13], [1, 2, 3, 13, 125], [1, 2, 3, 41, 13, 59], [1, 2, 3, 41, 13, 60], [1, 2, 3, 5, 13, 178], [1, 2, 3, 5, 13, 179]]
def F5 : List (List ℕ) := dec [[2, 3, 13, 127, 180], [1, 2, 3, 127, 181], [1, 3, 13, 129, 182], [1, 2, 3, 129, 183], [1, 3, 5, 59, 126], [1, 2, 3, 59, 127], [1, 2, 3, 59, 184], [1, 3, 5, 13, 185], [1, 2, 3, 60, 129], [3, 5, 13, 143, 186], [2, 3, 5, 13, 187], [2, 3, 13, 143, 188], [2, 3, 5, 143, 183], [2, 3, 5, 13, 189], [2, 3, 5, 55, 143], [1, 3, 5, 13, 186], [2, 3, 5, 56, 143], [2, 3, 5, 13, 190], [2, 3, 5, 51, 143], [1, 2, 3, 60, 135], [2, 3, 5, 13, 191], [1, 2, 3, 60, 136], [2, 3, 59, 143], [1, 2, 3, 59, 143], [2, 3, 59, 60, 143], [1, 2, 3, 60, 137], [1, 3, 59, 60, 138], [1, 2, 3, 59, 144], [1, 2, 3, 60, 139], [1, 2, 3, 59, 145], [1, 2, 3, 60, 142], [2, 3, 5, 59, 143], [2, 3, 13, 59, 143], [2, 3, 13, 143, 140], [2, 3, 5, 143, 141], [1, 2, 3, 60, 192], [1, 2, 3, 59, 146], [2, 3, 5, 61, 143], [0, 2, 3, 59, 143], [2, 3, 5, 64, 180], [1, 2, 3, 150, 151], [2, 3, 5, 64, 143], [1, 2, 3, 60, 150], [2, 3, 5, 13, 180], [2, 3, 4, 59, 143], [1, 2, 3, 59, 151], [2, 3, 19, 59, 60], [2, 3, 5, 13, 193], [3, 5, 22, 13, 126], [2, 3, 22, 54, 59], [2, 3, 5, 160, 143], [1, 2, 3, 160, 129], [1, 2, 3, 59, 160], [3, 5, 13, 54, 84], [1, 3, 13, 84, 59], [2, 3, 5, 161, 180], [1, 2, 3, 161, 194], [2, 3, 13, 23, 143], [1, 3, 5, 162, 195], [1, 2, 3, 162, 127], [1, 2, 3, 162, 60], [3, 5, 25, 13, 143], [1, 3, 25, 59, 60], [2, 3, 28, 13, 143], [1, 2, 3, 167, 60], [1, 3, 29, 59, 57], [2, 3, 5, 13, 196], [1, 2, 3, 59, 168], [2, 3, 5, 51, 191], [1, 2, 3, 135, 145], [2, 3, 13, 33, 197], [1, 2, 3, 173, 174], [2, 3, 13, 33, 143], [1, 2, 3, 173, 60], [2, 3, 5, 13, 197], [1, 2, 3, 59, 174], [1, 2, 3, 59, 60], [2, 3, 5, 13, 143], [2, 3, 37, 59, 60], [1, 3, 5, 13, 198], [3, 5, 38, 13, 143], [1, 3, 38, 59, 60], [1, 2, 5, 39, 13, 142], [2, 5, 39, 13, 143], [1, 2, 39, 59, 60], [5, 13, 117, 118], [2, 3, 41, 13, 143]]
def F4 : List (List ℕ) := dec [[2, 3, 180, 181], [2, 3, 129, 199], [2, 3, 59, 199], [2, 3, 143, 200], [2, 3, 143, 201], [2, 3, 143, 135], [3, 59, 143, 186], [2, 3, 59, 187], [2, 3, 143, 202], [2, 3, 59, 189], [1, 3, 59, 186], [2, 3, 143, 137], [3, 59, 143, 138], [2, 3, 59, 190], [2, 3, 143, 139], [2, 3, 59, 191], [2, 3, 142, 143], [1, 3, 60, 185], [2, 3, 143, 192], [2, 3, 150, 180], [2, 3, 143, 150], [2, 3, 59, 180], [2, 3, 59, 193], [3, 22, 59, 126], [2, 3, 143, 129], [3, 54, 84, 59], [2, 3, 180, 194], [2, 3, 162, 180], [2, 3, 162, 143], [3, 25, 59, 143], [2, 3, 167, 143], [2, 3, 59, 196], [2, 3, 135, 191], [2, 3, 173, 197], [2, 3, 173, 143], [2, 3, 59, 197], [2, 3, 59, 143], [3, 38, 59, 143], [1, 3, 60, 198], [1, 5, 39, 13, 185], [2, 39, 59, 143], [1, 2, 39, 60, 142]]
def F3 : List (List ℕ) := dec [[3, 143, 185], [3, 143, 198], [2, 39, 142, 143], [1, 39, 60, 185]]
def F2 : List (List ℕ) := dec [[3, 203], [39, 143, 185]]
def F1 : List (List ℕ) := dec [[39, 203]]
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
theorem sp6 : F7 = C6_0 ++ C6_1 ++ C6_2 ++ C6_3 ++ C6_4 ++ C6_5 := by decide +kernel
theorem lvc6_0 : lv 6 C6_0 F6 = true := by decide +kernel
theorem lvc6_1 : lv 6 C6_1 F6 = true := by decide +kernel
theorem lvc6_2 : lv 6 C6_2 F6 = true := by decide +kernel
theorem lvc6_3 : lv 6 C6_3 F6 = true := by decide +kernel
theorem lvc6_4 : lv 6 C6_4 F6 = true := by decide +kernel
theorem lvc6_5 : lv 6 C6_5 F6 = true := by decide +kernel
theorem lvl6 : lv 6 F7 F6 = true := by
  rw [sp6]; simp only [lv_append, lvc6_0, lvc6_1, lvc6_2, lvc6_3, lvc6_4, lvc6_5, Bool.and_true]
def C5_0 : List (List ℕ) := (F6.drop 0).take 40
def C5_1 : List (List ℕ) := (F6.drop 40).take 40
def C5_2 : List (List ℕ) := (F6.drop 80).take 40
def C5_3 : List (List ℕ) := (F6.drop 120).take 40
def C5_4 : List (List ℕ) := (F6.drop 160).take 40
def C5_5 : List (List ℕ) := (F6.drop 200).take 40
theorem sp5 : F6 = C5_0 ++ C5_1 ++ C5_2 ++ C5_3 ++ C5_4 ++ C5_5 := by decide +kernel
theorem lvc5_0 : lv 5 C5_0 F5 = true := by decide +kernel
theorem lvc5_1 : lv 5 C5_1 F5 = true := by decide +kernel
theorem lvc5_2 : lv 5 C5_2 F5 = true := by decide +kernel
theorem lvc5_3 : lv 5 C5_3 F5 = true := by decide +kernel
theorem lvc5_4 : lv 5 C5_4 F5 = true := by decide +kernel
theorem lvc5_5 : lv 5 C5_5 F5 = true := by decide +kernel
theorem lvl5 : lv 5 F6 F5 = true := by
  rw [sp5]; simp only [lv_append, lvc5_0, lvc5_1, lvc5_2, lvc5_3, lvc5_4, lvc5_5, Bool.and_true]
def C4_0 : List (List ℕ) := (F5.drop 0).take 40
def C4_1 : List (List ℕ) := (F5.drop 40).take 40
def C4_2 : List (List ℕ) := (F5.drop 80).take 40
theorem sp4 : F5 = C4_0 ++ C4_1 ++ C4_2 := by decide +kernel
theorem lvc4_0 : lv 4 C4_0 F4 = true := by decide +kernel
theorem lvc4_1 : lv 4 C4_1 F4 = true := by decide +kernel
theorem lvc4_2 : lv 4 C4_2 F4 = true := by decide +kernel
theorem lvl4 : lv 4 F5 F4 = true := by
  rw [sp4]; simp only [lv_append, lvc4_0, lvc4_1, lvc4_2, Bool.and_true]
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
end PEqualNP.Outside.L_meta_135943

theorem PEqualNP.Outside.L_meta_135943 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 9 ∧ C.depth 6 ≤ 5 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (57421840158294264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, hfan, _, hsz, hdep, hev⟩
  exact PEqualNP.Outside.L_meta_135943.refute_core C
    (fun g hg => ⟨(hfan g hg).1, (hfan g hg).2, by simp [PEqualNP.Outside.L_meta_135943.NT]⟩)
    (le_of_eq hsz) hdep hev
