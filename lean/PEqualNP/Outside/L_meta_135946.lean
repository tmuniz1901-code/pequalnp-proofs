import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135946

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

def P : ℕ := 999
def M60 : ℕ := 5357543035931336604742125245300009052807024058527668037218751941851755255624680612465991894078479290637973364587765734125935726428461570217992288787349287401967283887412115492710537302531185570938977091076523237491790970633699383779582771973038531457285598238843271083830214915826312193418602834034687
def P60 : ℕ := 5357543035931336604742125245300009052807024058527668037218751941851755255624680612465991894078479290637973364587765734125935726428461570217992288787349287401967283887412115492710537302531185570938977091076523237491790970633699383779582771973038531457285598238843271083830214915826312193418602834034688
def M2 : ℕ := 28703267381856363105820830029442049600557942552217380011941068420644156534809257846416487157912656747961149115974686569336177974021576383285648283904166329634782497286328070000172194787060011217857231747515871561195403865911597090986829256510116588492726249139540599702236157401405827912384041055492583170336042227246114626400594871201978514725233694125107250679176656457630502033059070322940316970829301649748849104531755444964601010539963295812885222358475522980138739445897418009790020489304157645688845106395931503882087196604858013627228818945970656293858882200205710692704491363440546212787257343
def NGOAL : ℕ := 28703267381856363105820830029442049600557942552217380011941068420644156534809257846416487157912656747961149115974686569336177974021576383285648283904166329634782497286328070000172194787060011217857231747515871561195403865911597090986829256510116588492726249139540599702236157401405827912384041055492577812793006295909509884275349571192925707701175166457070031927234804702374877352446604331046238491538663676384261338797629509238172548969745303524097873071073555696251327330404707472487489303733218668597768583158439712911453497221078430855255780414513370695620038929121880477788665051247127609953222656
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

def SH : ℕ := 1998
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
def GoalE : ℕ := 143516336909281815529104150147210248002789712761086900059705342103220782674046289232082435789563283739805745579873432846680889870107881916428241419520831648173912486431640350000860973935300056089286158737579357805977019329557985454934146282550582942463631245697702998511180787007029139561920205277462921209223247067567177874128219656018945380650226998293573472147825134043408134845907817606595663333437146222108833288392903160549433514270034471353213461079779582184581109344979800586252633632091727205535302055217149310381069682408069650908117133261310567067533254272112383678438283129396149666770321407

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
def rows2P : List (Fin 6 → Bool) := [pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63, pt 0, pt 2, pt 4, pt 6, pt 8, pt 10, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 24, pt 25, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 40, pt 41, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 56, pt 57, pt 60, pt 61, pt 62, pt 63]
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

def f (x : Fin 6 → Bool) : Bool := (931133430927461034 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def INP2P : List ℕ := [0x2a552a950152a954a80a954aa54054aa552a02a552a950152a954a80a954aa54054aa552a02a552a950152a954a80a954aa54054aa552a02a552a950152a954a80a954aa54054aa552a02a552a950152a954a80a954aa54054aa552a02a552a950152a954a80a954aa54054aa552a02a552a950152a954a80a954aa5407ffffffffc000000001fffffffff0000000007fffffffffffffffffe000000000fffffffff8000000003ffffffffe000000000ffffffffffffffffffc000000001fffffffff0000000007ffffffffc000000001ffffffffffffffffff8000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x30180c065580c06032ac060301956030180cab0180c065580c06032ac060301956030180cab0180c065580c06032ac060301956030180cab0180c065580c06032ac060301956030180cab0180c065580c06032ac060301956030180cab0180c065580c06032ac060301956030180cab0180c065580c06032ac060301957ffffffffffffffffffffffffffffffffffff8000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000fffffffffffffffffffffffffffe000000000fffffffff8000000003ffffffffe000000000, 0x3c9e4f2799e4f2793ccf2793c9e6793c9e4f33c9e4f2799e4f2793ccf2793c9e6793c9e4f33c9e4f2799e4f2793ccf2793c9e6793c9e4f33c9e4f2799e4f2793ccf2793c9e6793c9e4f33c9e4f2799e4f2793ccf2793c9e6793c9e4f33c9e4f2799e4f2793ccf2793c9e6793c9e4f33c9e4f2799e4f2793ccf2793c9e60000000000000000001fffffffffffffffffffffffffffc0000000000000000000000000000000000003fffffffffffffffffffffffffff80000000000000000000000000000000000007fffffffffffffffffffffffffff0000000000000000000000000000000000000ffffffffffffffffffc000000000000000000, 0x3f1f8fc7e1f8fc7e3f0fc7e3f1f87e3f1f8fc3f1f8fc7e1f8fc7e3f0fc7e3f1f87e3f1f8fc3f1f8fc7e1f8fc7e3f0fc7e3f1f87e3f1f8fc3f1f8fc7e1f8fc7e3f0fc7e3f1f87e3f1f8fc3f1f8fc7e1f8fc7e3f0fc7e3f1f87e3f1f8fc3f1f8fc7e1f8fc7e3f0fc7e3f1f87e3f1f8fc3f1f8fc7e1f8fc7e3f0fc7e3f1f87fffffffffffffffffe0000000000000000000000000000000000000000000000ffffffffffffffffffc0000000000000000000000000000000000000000000001ffffffffffffffffff80000000000000000000000000000000000000000000003ffffffffffffffffff0000000000000000000000000000000000000, 0x3fe00ff801ff007fc00ff803fe007fc01ff003fe00ff801ff007fc00ff803fe007fc01ff003fe00ff801ff007fc00ff803fe007fc01ff003fe00ff801ff007fc00ff803fe007fc01ff003fe00ff801ff007fc00ff803fe007fc01ff003fe00ff801ff007fc00ff803fe007fc01ff003fe00ff801ff007fc00ff803fe007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000, 0x3ffff00001ffff80000ffffc00007fffe00003ffff00001ffff80000ffffc00007fffe00003ffff00001ffff80000ffffc00007fffe00003ffff00001ffff80000ffffc00007fffe00003ffff00001ffff80000ffffc00007fffe00003ffff00001ffff80000ffffc00007fffe00003ffff00001ffff80000ffffc00007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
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

def ELEM : List ℕ := [18985722839833604283254806532334335245334509092097722632574283704757718579431272181169634805195407630433882544887484345501375005630394174693493184193857818581817647348555336865199911903109499460012145939360911659700091699841307131233894759619980646900209386829174831595889797730344195586926894731179732158558859913951184003478517773683118392031853941332344293373508287390868426523155106521854008366784118855493152924368779721996874371920561932242073624228412051124573364865043100426776684150368551257475400517821906145620696004771926816539630784959858725405760747963302642459519528100621790118800261119, 21569578628248242934912717270012977020736242536025151611251627266871254077511639255999594733682280348221737052870306535620888462870028923106352918680292807531709896613113223602014580700313840328078553509957586483481193737247137759010511477748666314412489380020528477809250132050133252029665620968885227349784335049740973823123033463176292578025766005448363875803048181536911215397742881098587686364729577202416119042048475833672941784283004465890550316515135791344473497473936379930573679505627106069966639672093659903136345592151559163898442439568989949975917389715241956915367421949874505100107448320, 27186656385800931514519825261148839560016766049789744838122644287743815635404389917886801141286602284415590852541701689274790895241043197397751831495794214168626061662450598740980103915500584577178842512328119047927445283153822347370760664846096896358231099092051967690808049904422914474608561923630205359422269709528528585142669456459221624199001892009631204378724193935263911933795630413106326782762728288289058561849862504922780555770724283680070172849443943991945378308198829207890410186023138118748207548149608853354623755943871959291830559653401830277740906720107413696425064554044406602380869632, 28310071938063306755138975261369331318254078266779619683114987958330600316622853397282493804579146443938601812899968251530282169503853985394487190562127587565855115032924543176213571998269671787373104215883734017445193442928367482278579747462796286305633105335204908515090279595772436010361225357925270337954495392202754434104533959366033691503146521038237281242624536167605081652063067409787865401950986171614740577029599000030323087347716616531801438407796390219477112787449939709250967755028447907564376634105304548433290368698811430424047489264085623672806529235949250635277380877501561598975672320, 28647315593379200597792785882849797686567696266492177422463336309577770127628757000672257105261809007165074219161501336614571863964047177769773479381906018866726250256405342369345854099180399954647421030237991191142288015023030729305939913395318226038535384042901739783951004174019671007235790528964016184591409031004495442201558302630599893899075938084867332344371938515649030401676180103690183509621932973292683804836620449497757176424974759137944305647671925826988499177401785956551880858094219479668603403170859791405651149428524819903764882918338300441144929654268595218239009343352455411311575040, 28703157887789609995284525620728209430517937899146538568633886062020861701128988913649210788836886862560604757321647542657067605719509338435971019857460212063777108040765231476331437388751748576123416498953593676403016654423655454945091281133573800676639073151013368039418775686476227691073733228463532137718959503658676495236096424449973181817568123313359198250819636447459902368879657952530730943378081220255049932592158930363441675626919138987766284832289498128689327588079706050967497253110738482994684496272275446848996767513481264645835534735681666911849380493666297647731106347494280489871605760, 43082986461507566537002531749502662333639379132168932866856617859796207489284357984718706233254445417898216703479432347891241933134645074279673523554770818557121603334797679232534644056022384189221348174631418998627883075018069462937853890142013114870190683595517696090853442275448970012884980919835580263961089274327126658962061372641279436787717626963129557017691221563367050957607456447390384200320189030517691575593876074584112113788059816036807932430780572785026424426783044125743029088750121057966681695357401319390610417230649214749933017152294288819784525723970759408502744169675272849887068160, 54878849770287006892806652111728749133547257600388701400851429953121078237277069145283497621448556056679701126227731671903377483408930790091469147127712466825970935199527021235024238121520978034583814769718822266944210093893569609280210860246867023427960581533266812718758802307840133428475616891214545585054190143857260420440679606622088562720369708067793113517218560279673595029408671818931944472852110326889278599886890371014906063495433173721586453029718315644297916803991272251187375545853851560853048707350027737130605572902552792942597845268495699149611376354985261351793188607702114794595155967, 46677916231420367394797957179517815516909738277156821080585505219584220227903133019294261002089892585382483600355618792530007922912912247028179833467421940787706379846915081540625256373262977432062377281410305857986002877294687555925610048549987246464556792209511970188007763493959755538010215885921322840438556170653193796374960283073362261393312859679017689948183930580428666511928415737735741514036688155772442498836251225871614605027659851362026206289703197885168166790703364080663232791408225359686640725887224187830538776512169855519403250796229521340049433816955066341726116824843522068810039296, 56900997757926894614618334672849458489557421969165406413993559614205627056551044772595149260217430825389288029022940380918513926001677891634361750030562751232302323736746994065899149019467129040843074665310467972032341837523636104652703888936323473779336191990796028503162398943619010348293322879873781018214657907318748045047416689472934784288010361913172309162401863660964676011140461843105227577168762287507467196445901890977242343743552956185888035505103843191628055274333401573583902523591779307914657552876153818908955377413344947566515731708972346931169985266866411199627458556703767077945606143, 47576648667215567389711449963747654920449927936853071359634258024755469015758597026664804078550489734726970765250331790136714640014297412317923508694623902946723059658442481829289123321624340317224155419602730180572218600368657925965711353065640569956449097773248380063668378283106660392499744686588872314348978799176325725486719635572164517417828257839754319033931902707126702701966046460972652047049846327088599590761699891765112618065125525755032465309733625575738223107167756469612787112529918259506148029601657217038839350756140857419315155672337815102646825712930829523537139770497042377603022848, 57125680874394069860323991888840110844254544526459030979937150479621162949914044244620298847049377835567811824486493945567298483163103514341353433869694162470514697295693538212468750153874853365875558230673658618963874274224210869520421667037369540234845892670212559451784013845821627029556457513501296522836460961469841964897521839880944595567639592781041756940554233766607809539370268116549855663343861999516992119700189720191286862283079614644613042043425861728589733437120119685994905771475396196911319335117416484779321415924313416798820756443547846563638215886732484956668751934507401765747425279, 47651981022878221818255197208313344352142837538664260577092942535394227578133171478955083834191504975792450654285033833085151144314820896174461270266366396908664048336553130119230704934854483203514430002350394110326702005007065557729310060282362303563225192009405155567158739418663457658853115808505965552423794573002142494688518338812817768647446769098492838495788316066364708629587547908530436458399193007341212543782834858407578165499248145521454791549897410423463425675972570350404324667291086094986611293418055764267393792536869194738194569988918565278568287872979231239752823808336575170938404864, 57387592174047309274434055265754887780875252924360399501826814320229574198545373395719782392091025157728804341713324987703151673322773222860101961117730099809444843841063689115659450641555438646859600462280251862906485441680466484784183125753169746360972077141752615217154377288512064760077651562622949131398558826445766203792747479904857546733950498568933288580445222755413752361361879362894389359665462120942322394486076203016255403926215137484333583043137612488375917258267152052504281319779999933535082840366573180523127754873298468959658735781219773156055154145003427823414696362518762784747945983, 47688917804699588503875956565266188127984680340693955425244891295327231397786945229613029714912397960378926822383134454694473180935850661938012676686595980667183011019750082209565591729130639434549432875982240763982526427937420072927026620547588104400170489305964314765491629381893039183583496693889207024355520717340915872233868407648332781008406374983483544320405384365683837251731060539670862855822406067791075627009206618607270144299426655198062448573812359711550489884342655441704307707307057444918997948169995968099207850073292298158570182235704315729564090900744945524780914520302363393281490944, 57406497686636351986305035646680455748983651754985065799845415312739661952391831558038790194945210028537858711775370572136325378457205617762748095173054709247976738942226626132310147136850631037300593057364007694511389658150736695225617933226199520162130468953305084274289258837739039919185213376739223612594383154761173879281935532888715822291483077912434448662275852387905495706421844580594510395998397307454825439015242923682247924327981007657547905203840235501989681460574987055619914674780547586928777278716048632134659315421831810281353775351777389175763801956635415967878702654694799640964890623, 50272846003003918307477223502851455923249447453782389737910259838066171565721715491688152174862405913498395387062888640557020107776974826751031868942813267617948534938157971420805565223240767031290526172814767065407451236445101687215075640729546430410597706220946783947319076091340738944833395837220543991243493699585252311716708330008099285411256925109783314233840127475089912082236118489750067574541529536282061077663630552437597594277224157342139701982780495177762144149425006814556731487443010231329838117090690392422303268459884461364200679847629248204397501706771692027824265935097211974066372608, 55889923774757982353596979087194459858619446236467266735346148557837211216812829375031218015931790215061230750298492723011015198377250060324369449041606413351952417910061990922533508966693680309681333344502681588391995515779052601139855014885449957345575271170714860957211420666027083384208869166280055058635195514176479349350184332031371946263978360598426267306285560912346219315420533667824579514609379253920814735298218676087326766856431183854251232098750286118934210524505038343487399182815549248762699315944441371832840472845262689080529957266703844636978559128989099969377203295702792153996460032, 50272846008016168472128746182806917592457497548695431068697861614147987363321137805143161386673604395393330056556138850721758693034361047674069045631033881416920670675534434137074654821452356100451885526691490109597436907066489802120203942044301587465622122413268402933790050227951332589927230792860968999139833851673785097485502170261519979494079504339919042037072573600850620347959359702182039066131028299577778805497014291227147916273376248976426469346119702822706532328439531520550798246949673673414848945199381737303637307444482169564145674105168379133095475590403835478522364439016932630163619840, 57013339322008107429564606407459489947648708358544100249550890452342180100431870540971901467413135892689307041163509075101767887382674627398067631419719172950209335543159472641497887451251178450714235694181573513719758004932209621142545796187394190237952861221546182795022676220766011274867697644934695029271081044762172412543254994684763319485300410396896616366953457018926680767964729452074146642208138373950779022644571432405318976437271425071695730293763524701521556824741624138853889992314195595493857573791445722030173046615604452012801892619848507103346207761198793457531421115240226494494015488, 50230800039111965903379401025556183282831906087115611186551481616099858548526366825395247878892176628100852638788808904482940392342895593194832268410334453401559170668832280312948727025974440929373101954191778835948121278375087893439825199257283318040275343997611574412680747622195561115473167402111336390083726437002425882868901214276929719714065241201879853074892657128603009863485175425426887903003222101302980600620654628794002888760035989941931562215078398142686421277205417280670802474580634939551369751928416656420446809194314750783299641063329107969203744888666883693713139866782408762095304704, 57392628946228203840967762186190690625587917819836477871045618801637478726232545124109578275877226223208256865192372106424875882534333274252590697460197032266441970773342425658756097347639821789067336081035541961066168205718274776850284704906934399396201918344899842584992703404769017746196326206723073484964102098235272635256880293933919781661244090581565856430880775839218240002052026422731615913006891373903520455327952544305898093027869826712333504664680364989053054265927584626034798867749005901461563536127966045885724325595485260273365319315940455035576338881255089825302274153325644174898233344, 50272763720234465333197068460674206980829739329658223085043636420284099574405210376438594678291060965619216096036355172820158327438976747198393629550476939091710891587020533575341024449057411322028253147903699294539353758864011366327171823937303162778106687671808962377650658112965263202740819058878095932160007027020440607654150996622603579911131775698437341349013823480492197409748678808125406009948107307282635163838581273464352522894716370886622773198143893022361692123535995841970064989797330554474912467497977858517009137536229472914738585357334728041243582096198584031253844795895979273715974144, 57406507559516113808641834488951078671540326209948227118724013749896329273853933486043185160053419741085423946104972044130153689193714280915226876795608739773341107639514061503349383214128200017888180356039223987735664364629976029602089447965170129296474263778814082875490564426455872342766617249455829896015371980871438963506168633407619209382669741313500234063207307419139924422992000888873645239818154414886232019865564380501232958095133825617464272866232442411078611830274926159151152747548829289864101913659820499232507615338526982883997026839278201434240952513121091917253666228353898741837594624, 55665240656202369539286520754555698475085636139626541614907723619054252074450070605733147924178510504093150842546084904126922897358580178899445608249049746364168321127208587310851787166364460539164950048357523006381302382986232788395000444569922575450472063744497655430893566540236719350823303301135692675489813142356733380936704038909024115691874957965311228674987507438700372026709991642727372095721574515200490883577558780060938001758403899294363380581724847681166960751711652064712502695720260490029796076469906981148087745481022085366577501043696034801466251312396891447638482632747859876924882944, 57238022431374594942013939826846571604301093281377582930212045468308476947195688402269121337512551720183340054844958175350506115429469770464089981617204714639877850140822694606686278321525818261101460174886073181382144074919151223227998480759203784198844638961840420179477077762770286958914566091404949362559036413866778891111689119320188229460740843332771758304714535579429625625266846826047454030650743244201006464365413614821367662439963592543278675392466532490533009235731952872008916223939640827660478318576869428404000772371377331603758185765732731736798949044071194269472945525679200750006173696, 55836928335272279131910278889127572262590750757662025554939610052416447614598530622004300149980593263553900431188319929260743105447405804108682264375482402299157262695526085081900948963191740333413693153846963022081641437870788623245292892681024653859949587450234224076859026325526220803777627388209963288323150994837619712470787360968371617029237279532220619785906901170170237167146283835078774874092740279574161987996059701989158854381024181078673592999341287326422580188229228670242241773323186445401174868267404351891815152396924802839840268889648508208348138599680301253767323871350748081977032704, 57403578407620579192043992313755164185109596663054656729528507386193451218053131989387732412393131523949062872464256235300975601800837337630139614310550490005760043795985996028769398625609266634127033883750890339378899592129258635405066198580623645522269393963800682802372342555728020502834807175369424596362612200187633567674630140525406930519307938812492418295542544196003709234443667327598369359950524281505278587753934142360580898894601453365111330214725628452788776189166222513780090249402486444393326295844927300632634146185188003610212811574032935098255462175107129046305732752927206357289926656, 55889820058353762788242963885474247965275519740450109301997430170190334740966656347798518511722937063967671038760748038310778211141424758634004396645870326971119327602825862631374573840202567599156123304254696100097674043487035917197052700871466333164924510206253848491039851006600532809604563330593066461148462988506159105168862607466564711652623224053923287298080454592863900629626186524942886639263529230140388286356669106996444900313249588946800020483292372912545445424342529367935944419436012812911573375141304223654797514818176133147264456880157366870275537995499139270035181018116259470632812544, 57406528978949504933203047055286900226375069312920934128641237020862655665185238176570467734225865578930822803051974332293436237862280543771015022515716758530848836673046107586281357038169787989860599202058759746623595625913636067092457758128437540855398160315892686643659289387110265180845813932485837376664850679173275228011093015846587123814414179519281616689816688705120917739167242486574805028535883577901418417148863218218979352164320425346806881915392115168366739363730841910502003998306179080209008882072443084312997401848893118044859275400867442907032513618685993459529972610303520047194177536, 56958153994504341777616454461841850058542519691771308428617235739679765427812963381326110604198276590644509989668222134216303648068307846291452263568511992078676881100864846035691393350635200214221811393777999859308345469769928769206386431365772921023884436140758754009694682066192352741438519385429695097022679024008584168317481823499605972542191183336771015007774679187555031313854476312183077680001261809092690622824967884890620006145118823089692350204563963550584027219081079178962517349662181102896918957797270166372464605037239634057503877913725296346275757728461846393307344881069990787304914944, 57405768300650891786956966741261378147395139945935248700843225369516918086057162709461614621467992356381464274342620592600906333442746083444104974183854273623469478761121179510212422320934893963513177347375468471669943720004663624351791742512574768305736551516429093693818916506411410100926578612444757766195309853690894960789800180900984642310498664036548099937575108410960084806002911847175605173230260635312431968104762454566662278707499144205823838567855398456159063637565482506420372242068801575713751292270757181230651306299812643524766132160639940355393465562167420845618028066665118648556847104, 57013231325977622279252142970434256162164675822608486545388188920171581774278945542070503278409312283637362027305626611408902187881914360921126550064949004547001014805986928442581283718431598854581697335524895461209338100411640827371028876258298967242288074713142825713717689585327586730977312184936066995997797298407228494598122162828302914050841009863502718367558710024409589966517955568401623497318687802723109320601320883059728495629995122008675462566543628802284675780623246727371845371079641799211431267298159864831197788410072305181670602347310829017989777674566548459633156904697481871908405248, 57406533263588020682813017970547383787723225447752431730242821941468193313091412461694175630832034518784142774865362321450803535384601729480628228162971454352196202840358986210308115242709843944629286874344175355029679728763576291826300665358304296725436602052156650245263680499732732795225728512437901820347742051946431687543697963391660988720341022738308262484238775505916398120542910439797606789668982888644379398083947937263238288424567225136662705390493305506159243486701235052426660615667859882725320075871283138215263741011936417142670059544397774154383896455460421208784313047179452642513387520, 57350473694815973861348465736679560767078769461307102715918748077086030201433122025341235547551031160497269263632939087543621666279644183050204155574769894111690644102842297126647235611701132603773779988186904626143443879683354582082125038070330596185590197391624117121695052433522452820434238741600435918619960944214104821923024919191053216280046438109723131231168071102571487675515250627684500249531460898309385574214536431312859843073254420458768813691845910727856993523021621960361892391460551380336501680775080989934940310227330452133455422171702323082224936591867304253042364576371943098948780032, 57406534550065562943370505825782545551122749808766373299060611135800914696943139581813206662372978205150707944799582930400373751447065099726836911472928996088377708766984416719374445450351038362711521036036423363792668521586525784142564669478794607515036758081372190106147042229785101702643367126812278744362492044941296368315819550293476888887065011538717900722376816775798449161158728074417048145127156594736046372277753838477541030058566069292712221505066559188098312134254706066737526698352721873704476431459917256083881999924391659670602633374258956858487137956479009998336733841355885227808915456, 38420811923879121928386853526549763955781376012337037391307853136530594490187243511663339510629905865488415687061888793170980942412758591877803383614474840687747347224100803135144477671010522975702317555670831462690716031981887050739763753400252530085243111449906367808582517072467460237841187379805434182113224540541045249322671968720838637418613446917870207984845025524392577542963034124026625574874484444004545284694731167932327649159364659383696820488538994835704114026751735592803356828239764033902289694969956862143478388437789210714826852932082587181957016437108778925889454626259302306774253568, 35836956135464483276728942788871122180379642568409608412630509574417058992106876436833379582143033147700561179079066603051467485173123843464943649128039851737855097959542916398329808873806182107635909985074156638909613994576056422963147035271566862572963118258552721595222182752678403795102461142099938990887749404751255429678156279227664451424701382801850625555305131378349788668375259547292947576929026097081579167015035056256260236796922125735220128201815254615803981417858456089006361472981209221411050540698203104627828801058156863356015198322951362611800374685169464470041560777006587325467066367, 30219878377911794697121834797735259641099119054645015185759492553544497434214125774946173174538711211506707379407671449397565052802109569173544736312538445100938932910205541259364285658619437858535620982703624074463362448669371834602897848174136280627221399187029231713664264898388741350159520187354960981249814744963700667658520285944735405251465496240583296979629118979997092132322510232774307158895875011208639647213648385006421465309202307945700271867507101968332100583596006811689630792585177172629482664642254154409550637265844067962627078238539482309976857680304007688983918172836685823193645055, 29096462825649419456502684797514767882861806837655140340767148882957712752995662295550480511246167051983696419049404887142073778539298781176809377246205071703709879539731596824130817575850350648341359279148009104945614288894826699695078765557436890679819392943876290889382035207039219814406856753059896002717589062289474818696655783037923337947320867211977220115728776747655922414055073236092768539707617127882957632033911889898878933732209975093969006309154655740800366104344896310329073223579867383813313578686558459330884024510904596830410148627855688914911235164462170750131601849379530826598842367, 28759219170333525613848874176034301514548188837942582601418800531710542941989758692160717210563504488757224012787871802057784084079105588801523088426426640402838744316250797630998535474939622481067042464793751931248519716800163452667718599624914950946917114236179459620521310628791984817532291582021150156080675423487733810599631439773357135551391450165347169013981374399611973664441960542190450432036670326205014404226890440431444844654951832487826139069279120133288979714393050063028160120514095811709086809621003216358523243781191207350692754973603012146572834746142826167169973383528637014262939647, 28703376875923116216357134438155889770597947205288221455248250779267451368489526779183763526988426633361693474627725596015288342323643428135325547950872447205787886531890908524012952185368273859591046996078149445987791077399538727028567231886659376308813425128067831365053539116335428133694348882521634202953124950833552757565093317953983847632899264936855303107533676467801101697238482693349902998280522079242648276471351959565760345453007452638004159884661547831588151303715129968612543725497576808383005716519587560915177625696234762608622103156259645675868383906745123737677876379386811935702908927, 86081880998572728375577100331051753832582375594279669518187413793047666142577633512488276682442564586264637690072872030410816825572722495395639297170064417880779235289194951393535004782986508887382087481268010234463763347643703414928625764882670109703086253539246052436744210370347980130445394939879675686542405787942583687859965572434382311888559977421595366103500623335763648373506323347432080215104068994037423480396128596935349076399228830991453280828551856186273001529299550595745469485934530367145570170153404352012637746381506346713973280742099477405342636849285640135365443679133031251369263104, 86109747505568138153190395112184816444534061731905622732029860342701263698825303058102999166418386216647925923401320724228500610597463886726129263552190287284395612461429338325592389790502543913754648820842332413997003666718379158642879382834245787849302380197892755382232041555624735422771569868201351944952435867251421591037670506023306359675674472985715573160534210366315061974606272078704220186858449608586008007540131312069250986742495147927066227047518300424279733084287880613558438671050116715839043093985094642461324441894502850268504985499712912849131206305550073408945280407085222304724025344, 82571043154773082271093478962308658707077749150987657963580215618498340839149748372680194101610509828943811399913761654531964071576818382785186462759630719483315808736603443729068372327541371491988787027109525485960974904633316871189661055647637150497690063974481657746709554711257352382342671858798875095600038715512782772055451090237683880265391136113908595464169704742054988770546195997428009149376137209700021083572076979720545810783056140982493424216608805699439207529750814212756318818427882425706184556588003644611943092907857399096800363446586652114973560684177907054941411985582316923171897344, 83469775595580532430658494426493959779825988905596949573416570199751405424604634693505746389882305460183233234301724862303409373935589768997967314675053295441304624285507306734001328874114323446311924519178672852737176298328675356134890661478045631044606785730539686608841143637014850881926035615106844219863765603769098790694381271127736920873060470635101451101326944834443596552043631279019578083201900065658135304505959612034830359159439824534115369939476659121335573237093589557587468549768754628580320932724336266425298049502180451700226070314549821384890346210344740291108530998607044552538718208, 83531092623819785856595550903126771846792101269181050980570815354523618117514798985031157899097335017133500944531094514136916591110170349429837549005922101132372103417049270223661743801552637658543618485424901429773011675073159582867137964374867801905134472768302746839543093560332529972266865646204798010161386265369415337853170579050271954838044728548863917632941779994084783474236339807368519895735060449122392139837366115090459829905515095467202174156599643160269185432395290134735666191657753218359421010575684158022129584848658243954540772777743905098326332032486689749385162477783740710417072128, 83582017299348652352155532738452290188633221818724949794886815715851368945794853919370219379617856114226098265045043891858644606096560499861242742472865846787608306406308973401460729736856450687130338423627388236292580258166488589027303399533433550988023551289594368692865953687152012192753130417176959329451872606380860290326937242001011587264693179266040452882265903744033641276539826703639056938101391083138128185670128754228718853981695923174292009197928959264337423631406363710732264536989487528582742211627460198955847048155036128318816382258805344594446090884650835216041697842673465419175559168, 82571043161873770004349802758912229405122486785447799848862651467947579885748929983408123818343041011628302181695866118932010400691448862426155796401276589031859667697886765910449582591674456006634046111768216465230121271346950033971926149176873622992307986913603951310876768071455693379558938045956141624476922292914618909862371094607855687605133910577596407712554415261506794119112028929205944910393486525582928152488677705920491011328799745343789261107439624846289300300159605338563287325916135910031831217986904659208072613204390115258270942113918010180352330892853882635189059363800156262000230400, 86088888658942928767112763928381218068807074150117852536147898953593061878910223717234037997781425107058953999813371419191789078964103133159281609665020852816901232904228318649496195060408030511637138220267579214696430247843073040840882599499449786372860846343561830748824433218727143455055775514862298976862133863554048436074269954284338659023314140193223749203694466311977051842704848262656960472885640728326017951632437845508812046552378121919515636698851328126802208946565702384405490452951901956140081011187017626555209728688209187423557616204867336242346735094275780325278737951604557392778362880, 86109761219084588639756447470327943397759121413986703766908319702549285930844752671008202681857432681189181656933895734953269874806164332155844682523789641272158989923431330037821530497410237139233841027556581317797798486836261539073911780004355490396105082389842302366817279322208948399504008500389515311592783844526550551787766590815650396777584213341251041548374525617213600859508390448777434012313890880794322974011246685013402809251407502255448601422079935136732231539088096767893008932861154238421479948610794185186052871367064970678935199203001918536516511315651527995874861768863328502598860800, 85267240473853932640020843568227587479183768351540171905897544844869657397114792459520178158551764401398787123415484471069807588481541727474837567380418038157967498225064057599687848901785834642183959934065818890162921971971800249421931005595692487435090618447774665008790338730789452117696873157295825319736277998125979936732684229343158232465275706578262895711712176158447161399575423890508654059509905598654662621642056448428492625677902356061743740409292256789553036321669919164376968337306110186641976792688913880009593396986386894959660201984216930899041497617200267134552961557040026478436155392, 84368508038058732645107350783997748075643578691843921626848792039698408609259328452149635082091167252054299958520771473463100871380156562185093892153216075998950818413536657311023981953424471757022181795873394567576706248897829879381829701080039163943198312884038255133129723941642547263207344356628275845825855369602848007620924876844355976440760308417526266625964204031749125209537793167271743526496747427338505529716607782534994612640436681668737481389261829098982980005205526775427414016184417286822469488974480850801292822742415893059748297108108637136444105721224503952741938611386506169643171840, 86109764934832710701418594210643527503993591776188010324117103037868730551216494378988365037892573925967416641263384870412807745615149443100738334058004670910168949898515690365306619304934933744188242034833931410640508974158650722075692488009511920520872286297602511003966105929529037295733655615153949440175646161955873993394517771685310866869524669305031607056970634427885914514481868915522417875351525065661683169604784768520687611061814553428246164849113342515173712475557758760601324079662828607680323440779189049921548924829614948214465198138422074789198152870187773494910840406213598373555994624, 86090859422243667989547613829717959535885192945563344026098502045358642797370036216669357235038389055158362271201339285979634040480717048198092200002680061471637054797352753348655922809639741353747249439750175579035604757688380511634257680536482146719713894486050041946831224380302062136626093801037674958979821833640466317905329718701452591311992089961530446975140004795394171169421903697822296839018589879149180125075618047854695090660048683255031842688410719501559948273249923757485690724662280954286629002429713598310017364281081606892770158567864458769489505058555785350446834114037561517339049984, 84368508044741732864642714357271696967920978818394643401232261074474163006058558203422980697839431894580879517845105087016085651723338190082476794404176894397580332730038607599382768084373257182570660934375691959830020476393014032588667436166379373349897534473800413781757689457123338789999124297482174070506630261942023474793318875004907614412641451233067088315411400254695096379748614289079767061938784522416956265837930403211016325057027665485607323349245090743050916035499796341325315177537051887971884245610108336638924613824572997539244229470684111128475831613047782322213654056318941575778402304, 83568101822631531427415990256589812340541715374831893047993224944531265653622157533662196028013894419736081951108231595889318426447320011234517746837579852440308199715379546969803145556867665132898566169951290540341805235818998247358551920222602733734844916727613022570510309273419095812724685624371147786632493833564571473043764885122551092947685594907822623189838407776219003400862968743632408774949287947023181624955066423644357046866792178000706229193589806841517864067363238220898046164039376026537055341375466043257518993688573879383205806694654721519377674323015811661856358133509501871066185727, 86109774772209033857473774069896296936326578058850462216583522227779202639682688253353111419338127725092527966682464020406404410778505708048370447472329353692814023789386514829439804061547080151549533910215692807519051847069724242540838535102300167182126466427500041784331344717254164733233728552084249866927396757739982097792247516721534269702863430417774399194836591566932039874411653633235756447997923483152248291751705737806161043192964156533206620540811157683040298418295994939417774833131549332116678043634563284775360365647087108751167474685613957257645639470346712977845277768826486656090505216, 83582089716339031237355212734962486906540993122346097014157276545926012662248438717343311627813522532242203103524080352001724404812680395902371533884294014337025440021442298057267244697895321930450283234521930693205549395981972738321000795115942681980788697952345485225500279437008996508480569509960067633991254030237243047972181479237775713013374439740008452614545463226848732581022943008762519419892405520589054587561457302582924092142794496031188407211004173657499038058004226705594661469355138986827989887675301880359422399458528660327105803928930410564501630147414242843484802786433438357481586687, 86095896158921123889799701767135908890374169668738712968905127279520352092061299891419504535161934207215360885769864082701126604119124701385734268136917646185914886923214878984846518195058701922728689635212010780849555688158022989789033792044064437281854120993585801493833483695567310136663437509351493455876126875103815769542959177247834841981437779685840021562510059987010355453471679167093727121186660442169536727214093901610826178125700157628075852339259080261014740853948653406301420953331725943714139666102708831428577075904045386140535767162276210858981025838480710885893885693798232089151143936, 85379582028328332639385030166256317404626292059002203190778638945516063495596725460441496043109339045066848019027323595770645928119214873136055526783818283427844583201504982635770832270331005002829182201339871930486198937356046545676943668660149152871577156643241716243247915579432815224508064257379268334282201340146952841125077238656090621804535084195960120730465217299819387253823554274330327350073479776808065059780891723624855390073302058361670121686446205318526917525442681131330885864448900830300074387305094312473537247607030867707204650217708497496014302067777790763239841250605320432420651007, 84368508046830170433247515473919805996757666357941743955727095147841586255058317500695901202760764595370435630133959341251393395580582448800408951357602150147152055953945467064494888750294752628054560665157659894909181172485259080465804228380860688789491041220601088359453928680711086142121555528999015591487173687255326826831445039121658727669561646466619172760563664648386193462591206008425731331366635075004145606921147390621411203606619178212616392876736702244956620626894062761138216925518641930212520078900318006353720095136508005500769813880476338265156627938091614451763202930617060258509488128, 84593191149513657726161485320032938761132651154224504862004781129032128705022905610719775457111915780337889084491074827947146843284195963969048399304126873438191056235106738741324493489620607012893306007359862170318253014977016529344419177866330073343683597371133167095280364707234570299376644034615371700094354164020757837943859198863178653649469280259845705737077506850524915999913771058986960724421331587786756770913373394851982576850650875305840617566394989952222857199993665227470451164631453410125897760941471861118798149153587986546288197545343142865458671120518835081834047280925499027955384320, 86106407809868429745951922921704878659368820539713310081049111854956551219741699229098441286128576409044744774164619891144219712442554727568387390902411940157206226941811736789399170753961834572274765067766501665278097498341497105621524686041398978047297328354351276529024990339675051766581726952318857202661454052582710306610030908909229526860199547122294706954179073752510560530160112019200031983687733685783465136276438948267302934329888564415725429035623457800328411249129983056161010495974301053393936795241619437527069208425523818058299223894290773610748868263475710913111801020076252152020860928, 86109795502875714856171578365685760780821770619189406354104468102169341510893376703271211470455048842542320990765333261765193035327915445730133229952788026241567433578436309318394382264679470202931821544342203577299785537130967490151492772929629746763111837869716169828280373738669480841335105080859923728193653787714372953663006802796510489532358564230089712517975313744459948071763686373960468575952494061315110390189035117373782365523688388076404537358499630660614944068694873620773767694353116663623912373146879204867714508872308952103889424124626919019216604572382139072357907205529006619364425728, 59147828871223082883996799363212499927146134069242978432856550063522374064786960779932800707472116487751445621352661373217788998727725354243147527367615572174961668018103692689836991981875584332263976941705963238400313080660155575552316581470543778520432932813664743378051063065386592298712860920834640005854355766627725124665675445898889943209059818535117774041719118391821636105526289649033895787595632083794905534549462999797466040401449283957177508852177244239387997031878019974447579261496370092725584349113819034380261040938409969142337774740186590373969277488425951323179482821014324974224146431, 84368508038058732645107350783997748075643578691843921626848792039698408609259328452149635082091167252054299958520771473463100871380156562185093892153216075998950818413536657311023981953424471757022181795873394567576706248897829879381829701080039163943198312884038255133129723941642547263207344356628275845825855369602848007337298910111002630417108652090418479354164163896330874059769061965667689066550876164949339988109314225025539012298367195107248602940200370661305700197609070074502523185024418135718641182865838485030174942085880098993806319989666691095325133512602602140342973996188406089712140288, 86109796157809736370637208546532752224006983021160140243684433510193272397217892328059081813784983810147117804550027389957701508959714979673657650546948229307259836595627437577555423097660441906682777117567348018124579831659014504421590811390970268619635553666407717393820994255787050466929539284541424707692071965966304063874268701582889493253599867619389164711936498390945355874259011715221275084185746129870868122505881757991972852173724163283120654653191468898693015380176640844863946403144611601774331216762948126188003262898193674448002049113620328267272117856876455458208297256115083887945711616, 85713978829137207819954761471254881430785701412775061075261942864414389985116647763335807627152387244563031428696654119409773522525239012804417891184851583734374360499943170455572515218356623613991923683790638772248751087176798054535141947501737084539920131312667691052532510830441905588400414753291952944756681818340684406325359558576257090778081098249091138938405157966786059409279337904752609183237760871834622849733030938695564753510069332554588251234039972543785199844911858268781626498238105030933407243472098308611795467429380618584809399943707113222020814137463251395475645194353241315226943488, 86106845586480810629478153805001016182741510371293862844571703875524067950085786140876346491952249755165357873962309292965240872898271773532782242341781960782171043718567326020043464685099920550949211799259478610879883797874637072734199251843156373286506787314315713552534047424404805788918532527425011927389833486980662403537805826261709299958493626912599966317662353881828147369535436556244839415600386833474728293110952682133574398904005191301425102952524982183115052205612021448142032654240918965958648630535432342507640007234488560013355585286785820458495066413297591044984057398738770198041460736, 85716601559207364034318365685949757911910565990433974318917702539675905049234075485276016802114817515657929144774625761180849643468744084929640476256110489090008843057329936284472033807299309263532870633397633800910703117207355771590601111544238324836034590292305027800343130236115011968854642981839875416136449355216810326624437669972861707040397756655125981955537730863779133636342913666891044159063798994034320673666441625105468174986801075284428492734278238354071552815340996287388095323017862334151814037776832118967828333164041979012495672790285424831498119553076679191555466399291661788613967872, 85810553141095656718828341402018367932445253243050458795348476319057901280051023052305816936449261073917301068068036005800439511689124095600057745223639031999347436526057068877384034331754584894514802649813364214795213299617278539280738997592099268062714614108662082436181620754751359688046469618810600688945478029233290901621167077106518525556784004493998997367497958690795623289351359195677245986044755052290150727542395033381144382796688146787612798129418325043345759294480581102664507804048033199787433176702759398001516633270229071159666316128032804773864115860069475647706094421390311281402052607, 86109800434929876873269895441860043281543064013622075849104615766676086348724933143000275892674355027158035772123540063867960928595956833998715091161872004430148999156875622127178546904883114257709425759037679060245685428576872556797741266648704288907137371114189252515718924163493627613668701431032859675845007007611568457090672938555160537963747155059712117815356479755748019074228483331618378811423310659214592088656716962029135213969876164633103461475675023338344317153908085132143118647007561844137919344943068681497414737781401505427156312942334497110314372561435499971158929704412914516731363328, 85828912251586750219373570904882503300319305286662851500938794045888506728873017105887281161186272971581585080613837498197972358293659600476615840722451369488788814427764429679680664454353384441301431297062329415428877509831182558668953145889607950135515826966123439670855956594463104351226067218646057988603850787366172343714713856882750839393000613336242898487425968969747142838311325418647365867778821615141914868548156631171181272546841492843385183533000583610303843877964421193062640457022844475789518225668226128591132450320289458275974900729671554139939551594702036597869726712690411421025959935, 86109035471992747977413844212574037641214978511804892819705019194724811121690683390767714883310312864755357271600798335018063726654101187962191837182754823701422275077637815427082853983108164276593316232068972176885949419817959889323232343802974760487437320578461695964274160170172304919369551531039715621692574809356031730336775156064484191553904796357951955268692812660791705759688484738996377194984588405882644658677531479332559204252808083702264594653037116288344137304772332586136830273408503537126350561342542724512802303069277731809252385558576663311323941668142499607992644723898580522774822912, 76392257469886326104189195125739456600902391665518047168787039850530943713065192848535696806055428275824589590350185213114035346809914383317131706982974109878792355591172471098368578858253813384757026664346706937024614881760818249070798570913409635751677453313012858027802802223540020875859378025087041156476165148391998743991694883681691951335129226850048702447379725888479347364274201179722232816966548263448859759490077011799915069194358773825657106232160681117896135325923290141548114044554989923915791786280978067289672810784567968099971026692474067313053981077060710679256157215581135064178622464, 86109802065581930439898607320703572997228694891998188798671060251960159167736992453696606135250927803643448247260941770796247332332274040960143240396311693695750492383351492486722362856386758091538335553598242770054356937401805939266148627715715384141747439016155962780942509940806760150863006999382719257453313492238825507004427053900838873759490808396335243686035347651079034419216844385369774607432632136026886850751722883568303364404659115147784406576744498135191760011066770381336158272078756144330620482188639846061166783726324548991948848479555583832770551443338073856713578816718178920792326143, 78976113222797526089565486880400244886080436937144766721052204165398283978149651869726008150879645080189990189422485081233317158476396733525144773261179751085965310049313746928277196334792731679597138811649926864459985085598483062936089821395912940790867831808755036420327069742337372332516773327006230491032402053855631583809707217692186153071193388677745291613854122142333832882221604165890114543738647920430984418466372635942470879920798092619177886548190029596573923507854866720630322080513983757908060908464334192561285539064977303392841706361296362093180958872673288668663524853787639227147616256, 86109802101085369106180226303721426487452383064298898225083239499206354400732900507336254718913583717065902156171464092796478977905426439164989908604541041438469787189768103393628414177052180664764630976891697666400088770969971753177474095361897746614837053711767430601778576741798465136944337935169025114122551722564982486830930409383518858017338710684658236949100845543267337775857215975935570878605990825967728309455123371101814966040662330002740318547438889876414104438028473306050945591378317122829590514277037478305203642825547561057889823419864513622800215399664810323154105027764389739130519552, 84593190946517526057774816781836741158206622310246330965106909197718588902246301915791902378758377263593034970014441316275234140360054016586042743431192014579819558871359998732426364762051249711858252175352578880623833354810797875686722974618746212615194741582107598143205912174505527673076328331178375860785533223567672047406440013397502508363421274234846003080020660078718852101946469964693113809241892490007357371738636489660375066320091317429269167945718820702410393770542046152042373080165728286002374989236045399111716813598030529322202152312125371931839393158503586387807880563296516655919661056, 86109802134918057717578004393420792754606721204961927207899551487758611034529001123157566898639173469856711175250903011408464428392783430395490851250030184581531703417059226728444768964980406881603806615559578214682492047664341528787090129236495056736251863009938358760457652163919972241327723885741857754007355212640496785253833606961131548898346711688824854058610320005235015092185099491651212031135897342264294875984246188633749551129088922982168893484218251418049515009603743151955625272122604643516844309561275221973050532084807130521917497553447384085965298118699969385067391922425413812631896064, 85716606491261526051416682762124040412631859384866643813917850204182649887065631925005081224334123700273643926132832563283617536736785473198222337465194467278590408635769249093256198447502953318310474848093109283856603008653260838236849605263312866980060123536778110487781680660939158741188239332012811363787802575114005830052103805731511755471786347484748387252918896875067204638807710624548954394534615591933802372134123469760821023432988851841127416851453631031800925900554207798757446275672307514665821009573021595597528562073134532335762561607993002922595887542130040090356488898175569685980905472, 86109802142436432964555288413353985258418796347331489204080954151881334730928134593340080716355971192699113179490778326655572306278862761780046616282361105279989907023123920802848403362297790485345845646374662780967470553596423701144782581208627792318788487298420787240164113368835862708968476319202487229537311543768388851570034317533934369094126267467528546749612425441227832273591295828476910065031432123663531890768495703640846125593183721422041910136835887316190717358842692006601109645621335203669567375179994720565905396364642598640574017868263546490274426250915352621371099911003515779165454336, 57406534977359889479912814291985652851109020400103146748703662546775711442293891803852741969277648786693888519099163346944338144639240433415756224143736322450752280378327863281314333697889006508717405954027062880988946942059862579804752356561671746455868238476790208702797587375838209946892797095158053936981676864043162137286559934514437170013869764961711101994329809054723558971077553217344219738190050004259350045849267941380863012101287113958828667928835532732456645649334965972422555258863908709050903994123808759444466786495040394838312642409623668316948390844343832772481231612406299623340113919, 86053850357091926809434445941733896887683581370926937446345473150866083197247272693505231421087122503087372451110874475286927812007199944341070047190238678136291244829061482369690243673300422390361884525269734313533095746846224911279598426415551403023987882321982939188423318976831326832003872639949182525263493485496724695002748045034556923349543326335081833702725251430910034467794320749570817451280536272790382013900131339426959197504901350763714750364622971787265978069196621976131921836702534771046293615962722799169825542638240847158222520810279613028862694054680016603647992070233547836886089728, 86109692651502336206926185679612308631633823003581298592516022903309174770747504606482185104662200358482902989271020681329423553762662105007267587665792871333342102613421371476675826962871771011837879993985336798793824386246849636918749794153806977662091571430094567443891090489287883515841815339448698478391043958150905748037286166853930211268035511563573699609172949362720906434997798598411364885036684519752748141655669820292643696706845730613536729549240544088966806479874542070547538231719053774372374709064138454613171160723197291900293172627622979499567144894077719033140089074375372915446120448, 86109801931921926049191335855224595151680692360983753311001679556445071231752397428229693820285634953111857060774269499736551725468641483012485195377095325723160206053312486719546640237411049580568752783552294924988072387498122875129393925988911196007763007220912789808383199631190929615027408182304861914698534272187410994716414421495455403612298705663825151401553473233428951194217798397357365115956458244484895476809509283442142040598529365105597443863542082168237051580152124076527547187656879519393321537855848759965969196529249673297831452320229613152346020156684720691041225204796431440596172800, 76392257603546330494896466591218434446450394196532482656456420546046031649049787874002609121020721126356180776836857484173730953673546941264789752002190477851382641921211476865544301477229521895726609434392654782090899431664501313207553272640213823885661885108256031000362112533155851411694976842164898499230944368443413256279707516087075421482321329582558794731861600306129430589273247167734642308442722154990851133432290611926076393000488523867844068945363097084850843756837936446356725128976866548853090730613769153384870397981642843794088422851800037993478512363714063844928510827502882544374775807, 78976113391960969146554377328897076221852127640459911635133764108159567147130154948832569049507593844144035284819679674293244410913181689677649486488625466801274891185769363602358970274433862763793017004989329605872001469070331940984169990768899491397941878299609677213722446852944907854433703079870393690456419504233203075924223205580249607476233393698578377161401494452172219463861021744468320306388180501913817251111986723602143805362931057516320761232086837304750976365731215950153720484235421361344329884885522910900519985361275191152900077460931262563635154115653378300776404676755597525681963008, 85885119034114164236408355552290958116184755194271556800667216172598749508664196380679321098717221715599858221953756353524487950160689748072990344561588191465107254037414128570216072824983898397700571031061147080844664831655604622997898292744058856077693462931526887144557831438625460700982823488490653656739627887320434048595224324853759520943340454205894525654616626418697464159032501875501679254617449526409130530791207165067359467067606207240063652449231949649499061335307658876402133488305437662659278741112161135557638382746866153329204579282235517111443108992700899136622400805584545700118527999, 57631217875167651292695794594919289886604957566815343259038125930622033165382092851403114690846062024205887357919676493156401919947192168355251074959243456708805232394226221430644901110316157691585587706518210725132354497902380831936247989806524086385937782766176111366622955568403678860937381788972262194940583248910139083407750031156133052682828016419641727741266655869455046006262849739199905599529058722335114991867570059755645585632210271824362459343145665251194635894179431172547968958215350565784946790867496383852797600277423914806939515447617764357851302008327654326900056011618185363817758720, 85716606701776032966780635320253430519369963371214379706997124799618913386241369090115468120404459939860900044849341390202638117547006751965783758370460246835420109605580683176557961572389694223087567710915477139836001174751561664252238260483029463291085603614286107919562594398584091835129307468910436678626579846694983686905723701769990720953613909288451782600977849082866085718181208055668499343609589471112438786093109889959525108427643208157571883124747436179754591679244775728831008733636763198942066846897167556197464761908527457678505127156026936260524293636360672020686363604382654024550187008, 57462486338542725451398549972374797465112996094491575888538343246867301104123640427557436715023825945946782841612768163121979861504594305242711715995189306856433955796907144350200786138230649625921331753314303733845784372475092145823454012593592969969227623178011050024432195457171258607791617653340845730107125241182915552514856118864855509713222767578957819057181534717779920792541618293667181606334525271192211671972888833944384864173554605967653138215870156341248552402750338119975666329562660039724718134684988968560318047100724853394066569401891312711201090502416125472802215861443976029284597760, 86109692865149499475197339912713862281626958299249685317337548608796573143422880717501952758114535649254493276420810889601405750358749771851727244001196534514529388419093094757645771086640755084840822452980656557391963596483518034749843637695245547132507311627803576742216363062314437637966530323621586074700636367701838632522656358964410351831437888275070300245149445502183461339957211169874950681568131224514399978441426871744304687728206252946594952761125030861145973237414672023390052511974647192045588490396084206293463554008521659484148177145305335228797771338010130420212337959900580113211719679, 57406644044132316053906810234496385721162754461837214742367793494424209530623408514580483031448748090551252303452621957079484119749132144576514175519635113659383098012547255243215202848659301004445336284598701248585055733074467420184302644855337395331123934069899421768964423944714701923953674953841329776979574768528734499480317997045482221794730582350465953150733836785969048825338140444826634172578377024229845544217350353078700364971610226117831159031252584039547723992072418025560049934546141036398637041583573313116972429015768408651995917584547946240496639663018423043310118857302150950724567040, 86053850570739090077705600174835450537676716666595324171166998856353481569922648804524999074539457793858962738260664683558910008603287611185529703525642341317478530634733205650660187797069406463364826984265054072131234957082893309110692269956989972494403622519691948486748591549857880954128587624122070121573085895047657579488118237145037063912945703046578434338701747570372589372753733321034403247811982977552033850685888390878620188526261873096772973576507458559445144826736751928974436116958128188719507397294668550850117935923565214742077525327961968758093320498612427990720240955758755034651688959, 114813069420706292667577983057049827028677036938012681713078252533501298115349331295019710830170525981498279125938293885920486184981123912656259915296634749736014932403671761333459413119651627607201650747104924762236503893332666417425626943880471135007676801796647927888666805280289421956079928291459730959238399875474657230947419398621740694455286081974940475908315629225179519807276105510707609679966699007467337680495035608507672110183396460952232236392579537921939557770781259130164456544498538465032005799718013132724214462891767588828351521502153178416543650192901436551166249677017387659918573568, 114813059690257973024088620370180239872782452680161778210747337900002896375670813441028494300697206462798440749708552552774646005308673694066754237897683161331442087576832141483066806458220048008616025087759921641410988660344539348269884658169126238853610167102944935486349014740256958947248334408191716406690472655731680736380099759509824067739701003048205757598035171620253461027345557583404198700501239703210365657501885519323127737097150657881021350871443655527636784000195008140097569598585920169596642652290822064993830114944717122227647756506246684461910216071201128923935862240175818944244875264, 114808142071376430122156862467627346470673331597051315878892788508887555630450636462390602097642649704495507532062355724453878278539601683831961890889072713789627432781731955553880209103952512415726749557246805962669828604037243628790898725589436413298395556516124929084204103354619884483896656479664361772853408524088944635819328300641190412247857268536890426940911597438391446862445566630834188309111422090263735575579109677595702261971387105738289206728155399330004193788528161621678551548901135476493882760241182450484201960166138561849852714169964757487325524083967571961100300600923718574443331584, 114813069447438293545719437350145622597786637444215568810612128672604315702546250300113093293163584551604597363235628340132425306353850424245791524300478023330532989669679562486894557643446769309395567301114114331249760803313403030252977884225831972634473688155696562483178667342212588063247048054875302427789355719484940133405021925102817388484724502521442494365212004108709536452275914708310091578261933785775735955283478328532904374944622410960669628935220021115330499456964188391126178761382913790019465588584571349943253980331182555879191000637866291460232473811812606110396517147912047163191853056, 114813069514268295741073073082885111520560638709722786554446819020361859670538547812846549450646230976870392956478964475662273109785666703219620546810086207316828132834699065370482418952934623564880358686137088253782903078265244562321355235089234066701465904053318148969458322497020503331164847463414231099166745329510647389549028241305509123558320553887697540507452941317534578064775437702316296324000020731546731642254585128595985036847687285981763110291821229098807853672421511543530484303593852102488115060750966892990852773929719990356256365323699302466711041654508958518325088533404918459823816704, 86109802038849929561757153027607777428119094385795301701137184112857141580540073448603223672257869233537130009963607316584308210959547529370611631392468420101232435117343691333287218332591616389344418999589053201041100027421069326438797687370354546514950552657107328186430647878883594043695887235967147788902357648228542604546824527419762179730052387849833225229138972767549017774217035187767292709137397357718488575963280163543071099643433165139347014034104014941800818324883841120374436055194380819343160693322081628842127266286909575201122702556182522122684767992695725858461758313576841447131316224, 83582116956247926063497137399578171829223908943088049401177062291900934015908904907500041417740205470580486909507889193967689083620995705635081108800589807150925794083391673407679514445144716466051251769886101517714340666352581209391609007038636223686815897822904137033087720536715259711775608430427394087415259076715520652269155963454926929011124976625565260191951469543935693835828515365691573782736644616846896596984589008294601883832037554628891408161656547722868661705829411770492275414552196278118165048458212305454418805771697945018942147191458393262930279861568534414132979645033365235187056640, 86109802065581930439898607320703572997228694891998188798671060251960159167736992453696606135250927803643448247260941770796247332332274040960143240396311693695750492383351492486722362856386758091538335553598242770054356937401805939266148627715715384141747439016155962780942509940806760150863006999382719257453313492238825507004427053900838873759490808396335243686035347651079034419216844385369774607432632136026886850751722883568303364404659115147784406576744498135191760011066770381336158272078756144330620482188639846061166783726324542251962181691895635166373591611606895417692025784471500950404595712, 105095524985402693600717296620660484047008336748749862668397488966690188183859045720419096278933377874317329892811544053509908927695123324550438035906356807486165139207539546865716496264289533113583841181908526343286303297576098404194382529150330412378388134247796630702598269934561679324079017897657481669566986595689527882680302387289053936207555023707666045411038256763759932622332317490674959279272023804739700237964046056890677403540451819680729291303838620064989583202735354456146745618281024194541935837009700657266957594586500857421317241797770694287337394563919774537633002190943428757162033151, 107679380711581892707952134082225476763076781514173695123128777142454510861746585736516025160764536108576412254586509467417251617988879163168919493180719175098820036399673021542189969217033309706230036775202556701708416591433026605232322839287472879790781626384490174500610675391435864673569293436161099535572267657142877820040712194818471443914180764988860616120616278134084401495279911279240359107748888683413426622151898961008000949505665188465812679077227485350276429698484001774267231437355642703546745170326498565319530805427495218923361775543219927357378588908890004528788549326008595446470017024, 113296458462033893554302918276757768604312567393478146464717358313877833373040154787675301851636326862085775272475800156671107721245262957819349072354574712187192342487727074499774282168086969440685066692914398286885521770626078030810306932855666989241905422516891370818001379885527186121295968203748816373876354670865201186095047517004864493235847071092463346043679190953999437360004586275645840271547368031298197850212605534751137400666184363284341353017396759649503841647354110466641004653891762556628519039964767989089001597399963411903561700629762050239725846813631471807163172506412132378515341312, 114419874006777893547944784257045067858737804468098459313528299320341894357859484796888480697212073298766384228594191403679491117621994414431528666388577164885963192252136324860604115853538673047137289365654928690118291424468540993360433563500233643606770804471561883162577148371960817189407879204583251876878624022411534968740711309338873740344212144342365730216577427750347789896865826935501680856840091133224642850608092514851583357779081897696199601923131569978894373777366272113356077849398341785291965060301744185574813345875067421657108776713289629896522489105812613978468762381175489594868629504, 84593190946517526057774816781836741158206622310246330965106909197718588902246301915791902378758377263593034970014441316275234140360054016586042743431192014579819558871359998732426364762051249711858252175352578880623833354810797875686722974618746212615194741582107598143205912174505527673076328331178381218328569154904276789248059346671138318851594468240869216675792271019732996779184228578357890316024570067902096148914557118353617946538634278819573822442410761501016017655558496692906384123794069574628227644217266887259038962074718636330497869242966881218696575979615008924896277868938591717350703104, 112285384471764293560025238894499199275329854026319864900787511408060178486702757779383440890618155069073227211969248034363562664506204646868387437723972504758298577699758749175027431851180436194878066287447920923976029082167861364515192965275557000313526578757687909707883188247736918159995248302997834600506080524013049790957763467062288913883550773483182603155610000419216279093886631676644300245042120158137737075458558053385364218178130600483963593233334486669962109582641476085090906988278230548744309099186934895431703589573630834340288362296755020237213693348427598272509824620395658928170467327, 113296458531370020831982315349474988361690593706441884873945849549676285239832163457136262615024572528299038200465761397283324817305772347254696683208293203072973553521434808741496688276680618230750537754875733731513656880888613620331248434376446661836409846510673766797516522108640398211760685090107960227973432322603477206186073403338792978862876168390976170012025774249169562710210599995592054202033310815430344652621049468509826467609157132509030494421562453730967220530907533778124482697563952344440595522318624853148207494235134107181812733422155308446174736141835968311626935950008120302173683712, 114813069313778289155012165884666644752238634913201133322942747977089227766561655274646180978198291701073006176748956069072729699490217866298133479281261655357942703339640556719718835024471060798425984531068166486183476253409719966116223182499027784500489256360453389510619357032596757527411449237797445085034576499433525621117009292697433918337532399788932402080730129691059453227276868720297682086785759894233744581341264728406743051138492660918482666222017605148375791026049542086317567676961037165082166644251780263848056393134107686925060271266200269446204902356890431383745716568236977653383430144, 93243491068340652545359493296252052717267218376159513350594206358466655230705895208772914796596295407576904506425634334783750685653061566188744930163818226722729673668654673072755972387567335627546251673445302502712438109871099482984885717664786590165489663028488561793089874666097595141787473005949268530983851309621056174593862009519684935280208776072898212461205816603449179316132817771751787281237161978062110208724160033845135183318981682258133447602663108284258513167529641338109800855310962116225009729911254830731237640564170778370531207314527575669972334328560975487563423326855638049575927807, 107679380773817332252375207358339125822410070192677291647074832528803723681939412795249056207420250592105184400794366243629422384934758072963297770392791796436057388472097433602531165061493873981650248752505201167067405334981929031970999247279016079890668127439150276915958604254350735766817744135362976860792461731479317702324818076782228122201467087823685627840578150909802721496920092067408637277217482151662666355643742168566744815902894353329205983590562360284889715811628633959943740973539579007033174991281454414782607181966133204780128896406901918857494036315859088993480896040196143738469220352, 86109802132411932635252243053443061920002696157505406542505750599717703135729289966430062292733574228909243840504277906326095135764090319933972262905919877682045635548370995370310224165874612347023126938621216692587499212353647471334525978579117478208739654913777549267222165095614675418780806407921647928830703102264532763148433370103530608833086859762590289828276284859904076031716367379375979353170719081797882537722829683631384026307723990168877887933345706118669114226524093533740463814289694456799269954355035389108765577324861976729027546377728646172852159454303247825620597169964372247036559360, 107679380766716644519118883561735555124365332558217149761792396679354484635340231184521126490687719409420693619012261779229376055820127593322328436751145926887513529510814111421149954797360789467004989667846510187798258968268295869188734153749779607396050204500027983351791390894152394769601477948205715689458614085414086306359517405685692125349897507366021029187965051331365060825592017749295478022982810413674498063903062071060042495575693710358214801196423481936645246926236293375000783509679666811333380984863774888333799810146288595626954034670412070078972448928294535950321645967620379461071929344, 113296458531370020831982315349474988361690593706441884873945849549676285239832163457136262615024572528299038200465761397283324817305772347254696683208293203072973553521434808741496688276680618230750537754875733731513656880888613620331248434376446661836409846510673766797516522108640398211760685090107954870430396391266872464344454070065157168374702974384952956416254163308155418032972841381927277695250633237535605875445128839816583587390614171118725839924870512932361596645891083237260471653935611055814742867337403365000885345758446000173517016491313799159317553320724545774538538644366045240742641664, 114419874073607895743298419989784556781511805733605677057362989668099438325851782309621936854694719724032179821837527539209338921053810693405357688898185348872258335417155827744191977163026527302622080750677902612651433699420382525428810914363635737673763020369183469648856803526768732457325678613122180548256013632437242224884717625541565475417808195708620776358818364959172831509365349929507885602578178078995638537579199314914664019682146772717293083279732777962371727992823595265760383391609280097760614532468139728622412139473604849394187474611462692236960909039954277917640352226784056705208549376, 114532215561252293547308970855073797784180328175560490598409393420988300456341417797809798581769647942434445124206030528380329457259667560092746625791977410155840277228577249896687099222083843407782511632928981730441568389852787289615446226564690309043257342667028934397034725220604180296219070304666694891424547364432507873133104318651806129683471521960062955235330468891720015751113957319323354147403665311378045288746927790047946122174481599996125983200285518507868254981139034080309995376541132428950062654917924618038757196495711394404653224946781196493495293556390137607155642074740783548853125119, 107679380771728894683770406241691016793573382653130191092579998455436300432939653497976135702498917891315628288505511989394114641077513814245365613439366540686485665248190574137419044395572378536166349021723233231988244638889683984093862455064534764451074620692349602338262365030762988414695312903846135339811918306166014350570317879400894005480417211218490157648633121622026938946529481973845943378913166934607322740425895081064773545218423575984796812298168572535406048492395592611431106425345487184768529695276254554062369719666178909952720603760469637263173618775001668847327037947544937811329155072, 113296458528863895749656554009497257527086568658985364208552048661635377341032452300408758009118973287351570865719136292200955524677079236793178094864182896173487485652746577383362143477574823696169858077937372209418664045577919562878684283719069083308897638414512957304281035040335101389213767612287745045253744280890908442239053833207556228309443122458718392185920128162824478972504109269652045017285454977069193537183712334814218062569249238305434834373997967632981195862811433619045310196102700869097168512131163532136600390998500846380627065315595061246204414656327824215091743891905003675147304960, 114419874083632396072601465349695480119927905923431759718938193220263069921050626936531955278317116687822049160824027959538816091568583135251432042274626576470202606891908753176730156359449705440944799458431348701031405040663158755239067516993146051783811852753826707621798751799989919747513348524403019848962622073941098313306318572971969235678847603413559033280154505540496587751240278378608816314438891120861287890624865334924126118967606503970457105483222959159893331125142193738621029222940920844630911953293099060079551958513385471305733946101997592554383175836566382713390854967823200237337444352, 107679380818301052463657471142943848136631514785030533457814798291529838885634285827162262962244637118922729592546961858841477329094060783655252713500749743901935093141313540209419335245621726970457313018161118184253528161746748551754012921447468098754009821146004645420888499716769754367025529366671701257678036690652679094695672281004644808359829459514349142929007274739426889820240087060294017311099396274941485359783885132358732881482121910765121332118550039348891829711292414683262856850073734821270119796192211448123665128955159684603925529824949374116270467516811410748440265102753392637700472831, 113296458542021052431866801044380344408757700158132097701869503323850143809730935873228157190123369302325774373138918093883394310977718066716150683670762007395789341963359792013568503672880245002718426381863770200417376430959063364504646074670301370578336730919357207143767342148937909707585084370843846627431167860364719558292405076709961163652057345071449854395173812675811909039964952859097016576602640844517858313056148986076637067881415135575212613516078830454728299973979594114674907849725479349364433876963922654674096403488212910533285975775778383954928901802641708467584620812262270066472517631, 107679380604653889195386316909842294486638379489362146732993272586042440512958909716142495308792301828151139305397171650569495132497973116810793057165346080720747807335641816928449391121852742897454370559165798425655388951510080153922919077906029529283594080948295636122563227143743200244900814382498813661368444281101746210210302088894164667796427082802852542293030778599964334915280674488830431514567949570179833522998128080907071890460761388432063108906665552576712662953752284730420342569818141403596906014860265696443372735669835317020070525307267018387039841072878999361368016217228185439934873600, 86109802359216252585733644321427702451666962952320526760644730967419867977103149650269229127190305534655037635073849916280516118660816816701404508047902652085534777664655933281486528484949017726574637701542934442184350807971459670791581613071788334948594487616330808405033744777244037859276838150650637107317719091289276763687154805716415684739103459086818352673506465512354061004136623540284536709019351654008199150381023386345464022641250409771713890287311055712595385095232383982212575748168066354739749100519740263326553983099898408465541461355594324610807273044549543465185722975846845836127371263, 64540223472837126171267509033708449466716140528273746613831612232335100323221261251336659985231303368844165103301157557175590515035397516058636989924248233906759890576654879791613833476738340336686077466934111182918895033722833994166962617613231432202347673691238952792528444691665213107278716966283797764338216672824008663707896946207226279991572705236294361146052664006356122378114334877347884513876413623551609267406647537428873181757657864112190002032303098531940606964092093375477266085751211052862950842183377575168858050673988397159447383850874563646882825684422853407786683077889884639023071232, 58923145749117126203058179132271953194589955155172182369776907200014795399124611205270765757352571185441120322709201322133673533151740232997739019754235970412905641754608627987464665049479822304424964103231459166755046764510519181416329464390398160378020763917886391069649602259497057766719161962111652394585085503111968200111164150501909924699344819679193649679886126069971103158389469078544885248373169053975236314134383683710968995358364639302098720634774307426104136701404913944065215086099466524768636761411666368618426776140935171230086937900045553808224391398592555688642327368381007210251026432, 136382648146902257570055872697859117501853925078796849330137597841304702570949681593119277244663309996750197845155864945177307834755908569633630995092572051922638648218016693849232453051683604328475101630736807400930334277306096921873853976488311143537101648242128043391870556916688024800287574018484825643010221572409558251356512118982603346698291300206971903713585684358774936818338599997385639875168659889779072276260539846023066489568080384295572686520983974717197052516747278305980696360428550999210509854455546503639697036911183173392256219499236901097303634711179531761736005152803084297874440192, 111274310347834689175040288046761652100799138128147147849188283806727435664380765745624667614634690425529087964976023640996322000903513777969767758074153929356814526581751418083104858915298194438101483111935495716000251843805961634083324295968642823251163303203241275625205686300330819662858929585168990126837991225772879141690847451440694053895889179135368554387287324525768892925531872475965574220278020815540546149586376343200186831665404126251094216239377856924860045201997744857868187194614480627296947559095089227531885846073535267334615244085920561601022865943727770596074172784568684965810667520, 111274310481494693565747559512240629946347140659161583336857664502242523600365360771091579929599983276060679151462695912056017607767146335917425803093370297329404812911790423850280581534273902949071065881981443561066536393709644698220078997695447011385147734998484448597764996609946650198694528402246847469592770445824293653978860083846077524043081281867878646671769198943418976150530918463977983711754194707082537523528589943326348155471533876293281178952580272891814753632912391162676798279036357252234246503427880313627083433270610136288745973457586583615050437398649945322724973364243754475619090432, 113071775219425089164867273615221330907879517447539648407285789417069933240091693760365753767555884724218062294765449636209735435106284108549255108528557853674847886204806218660432592812020920208425039388320344361172683289953902374163526904999949470234947914330714095376526915878624629371837987186504078359572764698108445607431120132713958746945597704751140310206848386470883283946511144956384119692103551975807564466624624667888490891562610584115702651737354692726831894685640737649962255685774798984983906525575223466068013569285945670681701042915312287484460087035793530085438940078056060011474321408, 113071775419915095750928180813439797676201521244061301638789860460342565144068586298566122240003824000015449074495458042799278845401732945470742176057382405633733315699864727311196176740484482974879413543389266128772110114809426970368658957590155752435924562023578854835365881343048375175591385412120864373704933528185567375863139081322033952166385858849905448633571198097358408784009713938402733929317812813120551527537945068077732877271805209178983095807158316677263957332012707107175172312407613922389854942074410095210809950081557974112897136972811320504966226333412057220018312043224000817914707968, 107679380765045894464235042668417067901295982526579469318196529420660546036140423746702790086750653248789048729181178375841129860734332186347982711188405722287856150931688623849060258264623593110617869883220935839734930411394499830887024719978194555044375399102587443689634399515282196887903532962992242472674179345163443624955917247780624831973057606081864653034409027901144434785279529674445322904339358240030223171728784401058465479028117088482687464162508451737058313070849860296190675871124393353521664748059614999757609840306325159765027400553266244803444752510973821069031513789362538085087182848, 132787718376989456712260447267843964318583565933808961116408710481516689832330906558543722475827862829265930948279678500538541844977641396885124685179920929692053871705899291541141840734443011085634072523957920541572214475029478828886097818080337011942735539628133769294716235698177239275162339052399072351446682852391537675576744896679297805569013942054339441985713899953320172611105626706556692426524593105018989812431517560765417636647549738800681873365129766825584385128395618110033294259320698296753176045075018699476800366326743903141076374421801438888023040249303376858861143947411838677559541759, 168680845245207419777389219571124729147463025763596343360739801343530836669983876463924554245425296771982977383412069050728373555810299102488722370901702956598969807484446563850624971108393925384785529377013186683457344125532838880193737510715680188370600233277565648002237311412758306023462610513232013810264854900316522906780049826250034553493548670118093148030122511858679980216649059109858617653412798006580235732592100833255550176551460467919051623669531318852092232524707227182256839257644672543611936716219743321391257826480326170283190278137187844869165161630792545147155509123371524871581335551]
def dec (l : List (List ℕ)) : List (List ℕ) := l.map (fun s => s.map (fun i => ELEM.getD i 0))
def F8 : List (List ℕ) := dec [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 7], [0, 1, 2, 3, 4, 5, 8], [0, 1, 2, 3, 4, 5, 9], [0, 1, 2, 3, 4, 5, 10], [0, 1, 2, 3, 4, 5, 11], [0, 1, 2, 3, 4, 5, 12], [0, 1, 2, 3, 4, 5, 13], [0, 1, 2, 3, 4, 5, 14], [0, 1, 2, 3, 4, 5, 15], [0, 1, 2, 3, 4, 5, 16], [0, 1, 2, 3, 4, 5, 17], [0, 1, 2, 3, 4, 5, 18], [0, 1, 2, 3, 4, 5, 19], [0, 1, 2, 3, 4, 5, 20], [0, 1, 2, 3, 4, 5, 21], [0, 1, 2, 3, 4, 5, 22], [0, 1, 2, 3, 4, 5, 23], [0, 1, 2, 4, 5, 24], [0, 1, 2, 3, 4, 5, 24], [0, 1, 2, 3, 4, 5, 25], [0, 1, 2, 3, 4, 5, 26], [0, 1, 2, 3, 4, 5, 27], [0, 1, 2, 3, 4, 5, 28], [0, 1, 2, 3, 4, 5, 29], [0, 1, 2, 3, 4, 5, 30], [0, 1, 2, 3, 4, 5, 31], [0, 1, 2, 3, 4, 5, 32], [0, 1, 2, 3, 4, 5, 33], [0, 1, 2, 3, 4, 5, 34], [0, 1, 2, 3, 35], [0, 1, 2, 3, 4, 35], [0, 1, 2, 3, 5, 35], [0, 1, 2, 3, 4, 5, 35], [1, 2, 3, 4, 5, 36], [0, 1, 2, 3, 4, 5, 36], [0, 2, 3, 4, 5, 37], [0, 1, 2, 3, 4, 5, 37], [0, 1, 3, 4, 5, 38], [0, 1, 2, 3, 4, 5, 38], [0, 1, 2, 4, 5, 39], [0, 1, 2, 3, 4, 5, 39], [0, 1, 2, 3, 5, 40], [0, 1, 2, 3, 4, 5, 40], [0, 1, 2, 3, 4, 41], [0, 1, 2, 3, 4, 5, 41]]
def F7 : List (List ℕ) := dec [[0, 1, 2, 3, 5, 42], [0, 1, 2, 3, 4, 43], [0, 1, 3, 4, 5, 44], [0, 1, 2, 4, 5, 45], [0, 1, 2, 3, 5, 46], [0, 1, 2, 3, 4, 47], [0, 2, 3, 4, 5, 48], [0, 1, 2, 3, 5, 49], [0, 1, 2, 3, 4, 50], [0, 1, 2, 4, 5, 51], [0, 1, 3, 4, 5, 52], [0, 1, 2, 3, 4, 53], [0, 1, 2, 3, 5, 54], [0, 1, 2, 4, 5, 55], [1, 2, 3, 4, 5, 56], [0, 1, 2, 3, 4, 57], [1, 2, 3, 4, 5, 58], [0, 1, 2, 3, 5, 59], [0, 1, 4, 5, 8, 24], [1, 2, 4, 5, 24, 60], [0, 1, 4, 5, 24, 17], [0, 2, 4, 5, 24, 61], [0, 1, 4, 5, 24, 62], [0, 1, 2, 5, 24, 63], [0, 1, 2, 4, 24, 64], [0, 1, 2, 4, 5, 65], [1, 2, 3, 4, 5, 60], [0, 2, 3, 4, 5, 61], [0, 1, 2, 4, 5, 66], [0, 1, 2, 3, 5, 63], [0, 1, 2, 3, 4, 64], [0, 1, 2, 3, 4, 67], [0, 1, 2, 4, 5, 68], [0, 1, 2, 3, 5, 69], [0, 1, 2, 4, 5, 70], [1, 2, 3, 4, 5, 71], [0, 1, 2, 3, 4, 72], [1, 2, 3, 4, 5, 73], [0, 1, 2, 3, 5, 74], [0, 1, 2, 3, 6, 35], [0, 1, 2, 3, 7, 35], [0, 1, 2, 3, 8, 35], [0, 1, 2, 3, 9, 35], [0, 1, 2, 3, 10, 35], [0, 1, 2, 3, 11, 35], [0, 1, 2, 3, 35, 75], [0, 1, 2, 3, 35, 76], [0, 1, 2, 3, 16, 35], [0, 1, 2, 3, 17, 35], [0, 1, 2, 3, 18, 35], [0, 1, 2, 3, 19, 35], [0, 2, 3, 35, 77], [0, 1, 2, 3, 35, 77], [0, 1, 2, 3, 35, 78], [0, 1, 2, 24, 35], [0, 1, 2, 3, 24, 35], [0, 1, 2, 3, 25, 35], [0, 1, 2, 3, 35, 79], [0, 1, 2, 3, 35, 80], [0, 1, 2, 3, 35, 81], [0, 1, 2, 3, 35, 82], [0, 1, 2, 3, 83], [0, 1, 2, 3, 35, 83], [0, 1, 2, 3, 12, 35], [0, 1, 2, 3, 13, 35], [0, 1, 2, 3, 20, 35], [0, 1, 2, 3, 21, 35], [0, 2, 3, 4, 35, 77], [0, 1, 2, 4, 24, 35], [0, 1, 2, 3, 26, 35], [0, 1, 2, 3, 27, 35], [0, 1, 2, 3, 30, 35], [0, 1, 2, 3, 31, 35], [0, 1, 2, 3, 35, 84], [0, 1, 2, 3, 4, 83], [0, 1, 2, 3, 14, 35], [0, 1, 2, 3, 15, 35], [0, 1, 2, 3, 22, 35], [0, 1, 2, 3, 23, 35], [0, 2, 3, 5, 35, 77], [0, 1, 2, 5, 24, 35], [0, 1, 2, 3, 28, 35], [0, 1, 2, 3, 29, 35], [0, 1, 2, 3, 32, 35], [0, 1, 2, 3, 33, 35], [0, 1, 2, 3, 35, 85], [0, 1, 2, 3, 86], [0, 1, 2, 3, 35, 86], [0, 1, 2, 3, 5, 83], [0, 2, 3, 4, 5, 77], [0, 1, 2, 4, 5, 24, 35], [0, 1, 2, 3, 34, 35], [0, 1, 2, 3, 5, 86], [0, 1, 2, 3, 4, 86], [1, 2, 4, 5, 36, 24], [1, 2, 3, 36, 35], [1, 2, 3, 4, 36, 35], [1, 2, 3, 5, 36, 35], [1, 2, 3, 4, 5, 87], [0, 1, 2, 3, 36, 35], [0, 2, 4, 5, 37, 24], [0, 2, 3, 37, 35], [0, 2, 3, 4, 37, 35], [0, 2, 3, 5, 37, 35], [2, 3, 4, 5, 37, 36], [0, 2, 3, 4, 5, 88], [0, 1, 2, 3, 37, 35], [0, 1, 4, 5, 38, 89], [0, 1, 3, 38, 35], [0, 1, 3, 4, 38, 35], [0, 1, 3, 5, 38, 35], [1, 3, 4, 5, 38, 36], [0, 3, 4, 5, 38, 37], [0, 1, 3, 4, 5, 62], [0, 1, 4, 5, 38, 24], [0, 1, 2, 4, 5, 89], [0, 1, 2, 3, 38, 35], [0, 1, 2, 4, 5, 90], [0, 1, 2, 39, 35], [0, 1, 2, 4, 39, 35], [0, 1, 2, 5, 39, 35], [1, 2, 4, 5, 39, 36], [0, 2, 4, 5, 39, 37], [0, 1, 4, 5, 39, 38], [0, 1, 2, 4, 5, 91], [0, 1, 2, 3, 39, 35], [0, 1, 2, 5, 40, 24], [0, 1, 2, 3, 40, 92], [0, 1, 2, 3, 5, 93], [1, 2, 3, 5, 40, 36], [0, 2, 3, 5, 40, 37], [0, 1, 3, 5, 40, 38], [0, 1, 2, 5, 40, 39], [0, 1, 2, 3, 5, 84], [0, 1, 2, 3, 40, 35], [0, 1, 2, 3, 4, 92], [0, 1, 2, 4, 41, 24], [0, 1, 2, 3, 41, 94], [0, 1, 2, 3, 4, 95], [1, 2, 3, 4, 41, 36], [0, 2, 3, 4, 41, 37], [0, 1, 3, 4, 41, 38], [0, 1, 2, 4, 41, 39], [0, 1, 2, 3, 41, 40], [0, 1, 2, 3, 4, 85], [0, 1, 2, 3, 41, 35], [0, 1, 2, 3, 5, 94]]
def F6 : List (List ℕ) := dec [[0, 1, 2, 3, 96], [0, 1, 2, 3, 97], [0, 1, 2, 3, 98], [0, 1, 2, 3, 99], [0, 4, 5, 24, 48], [0, 1, 2, 24, 100], [0, 1, 2, 3, 100], [0, 1, 2, 3, 101], [0, 1, 3, 35, 44], [0, 1, 2, 35, 45], [0, 1, 2, 3, 102], [0, 2, 3, 35, 48], [0, 1, 2, 3, 103], [0, 1, 2, 35, 51], [0, 1, 3, 35, 52], [1, 2, 3, 8, 35, 76], [1, 2, 3, 35, 104], [0, 2, 3, 35, 105], [0, 1, 3, 35, 106], [0, 1, 2, 35, 107], [0, 1, 2, 35, 55], [0, 1, 2, 3, 35, 108], [0, 2, 3, 8, 35, 77], [0, 2, 3, 75, 77], [2, 3, 35, 77, 109], [0, 2, 3, 35, 77, 110], [0, 2, 3, 77, 111], [0, 2, 3, 35, 112], [1, 2, 3, 35, 109], [0, 2, 3, 17, 35, 77], [0, 2, 3, 35, 113], [0, 1, 8, 24, 35], [1, 2, 24, 35, 60], [0, 1, 2, 24, 35, 75], [0, 1, 2, 24, 35, 76], [0, 1, 24, 17, 35], [0, 2, 24, 35, 61], [0, 2, 24, 35, 77], [0, 1, 2, 24, 35, 77], [0, 1, 2, 24, 35, 78], [0, 1, 24, 35, 62], [0, 1, 2, 24, 114], [0, 1, 2, 24, 35, 114], [0, 1, 2, 35, 65], [1, 2, 3, 35, 60], [0, 2, 3, 35, 61], [0, 2, 3, 24, 35, 77], [0, 1, 2, 35, 66], [0, 1, 2, 3, 114], [0, 2, 3, 25, 35, 77], [0, 2, 3, 35, 77, 79], [0, 1, 24, 35, 79], [0, 2, 3, 77, 80], [0, 2, 3, 35, 115], [0, 1, 2, 24, 35, 80], [0, 1, 3, 35, 116], [0, 1, 2, 35, 117], [1, 2, 3, 35, 118], [0, 2, 3, 35, 119], [0, 1, 3, 35, 120], [0, 1, 2, 35, 121], [0, 2, 3, 83, 122], [0, 1, 2, 24, 83], [0, 1, 2, 3, 83, 123], [0, 2, 3, 83, 77], [0, 2, 3, 35, 122], [0, 1, 2, 24, 35, 83], [0, 1, 2, 3, 35, 123], [1, 2, 3, 35, 56], [0, 2, 4, 24, 35, 77], [0, 1, 2, 35, 68], [1, 2, 3, 35, 71], [1, 2, 3, 35, 58], [0, 2, 5, 24, 35, 77], [0, 1, 2, 35, 70], [1, 2, 3, 35, 73], [0, 2, 3, 86, 124], [0, 1, 2, 24, 86], [0, 1, 2, 3, 125], [0, 2, 3, 77, 86], [0, 2, 3, 35, 124], [0, 1, 2, 24, 35, 86], [0, 2, 3, 35, 77], [0, 2, 4, 5, 24, 77], [0, 1, 2, 3, 86], [2, 3, 36, 35, 77], [1, 2, 36, 24, 35], [1, 2, 3, 36, 83], [1, 2, 3, 36, 86], [1, 2, 3, 35, 87], [0, 2, 37, 24, 35], [0, 2, 3, 35, 126], [0, 2, 3, 37, 83], [0, 2, 3, 37, 86], [2, 3, 37, 36, 35], [0, 2, 3, 35, 88], [0, 3, 38, 35, 77], [0, 1, 38, 35, 89], [0, 1, 3, 38, 35, 127], [0, 1, 3, 38, 83], [0, 1, 3, 38, 86], [1, 3, 38, 36, 35], [0, 3, 38, 37, 35], [0, 1, 3, 35, 62], [0, 2, 3, 38, 35, 77], [0, 1, 38, 24, 35], [0, 1, 2, 35, 89], [0, 1, 2, 3, 35, 127], [0, 2, 39, 35, 77], [0, 1, 2, 35, 90], [0, 1, 2, 39, 83], [0, 1, 2, 39, 86], [1, 2, 39, 36, 35], [0, 2, 39, 37, 35], [0, 1, 39, 38, 35], [0, 1, 2, 35, 91], [0, 1, 2, 3, 83], [0, 1, 2, 3, 111]]
def F5 : List (List ℕ) := dec [[0, 2, 24, 100, 128], [0, 2, 3, 35, 129], [2, 3, 35, 48, 76], [0, 2, 3, 35, 130], [2, 3, 35, 109, 110], [2, 3, 17, 35, 109], [0, 24, 35, 48], [1, 8, 24, 35, 76], [0, 2, 24, 35, 105], [0, 1, 24, 35, 108], [0, 2, 24, 35, 131], [0, 8, 24, 35, 77], [2, 24, 35, 77, 60], [0, 2, 24, 75, 77], [2, 24, 35, 77, 109], [0, 24, 35, 77, 110], [0, 2, 24, 35, 132], [0, 2, 24, 77, 111], [0, 2, 24, 35, 112], [1, 2, 24, 35, 109], [0, 24, 17, 35, 77], [0, 24, 35, 77, 62], [0, 2, 24, 114, 133], [0, 2, 24, 77, 114], [0, 2, 24, 35, 133], [0, 2, 35, 65, 77], [0, 2, 35, 77, 66], [0, 24, 35, 77, 79], [0, 2, 24, 77, 80], [0, 2, 24, 83, 122], [1, 2, 3, 83, 134], [0, 1, 24, 83, 123], [0, 2, 24, 83, 77], [0, 2, 24, 35, 122], [0, 1, 2, 35, 83, 65], [1, 2, 3, 35, 134], [0, 2, 3, 77, 123], [0, 1, 24, 35, 123], [0, 2, 24, 86, 124], [0, 2, 24, 77, 86], [0, 2, 24, 35, 124], [0, 2, 24, 35, 77], [2, 36, 24, 35, 77], [0, 2, 24, 35, 126], [0, 38, 35, 77, 89], [0, 3, 38, 127, 77], [0, 38, 24, 35, 77], [0, 2, 35, 77, 89], [0, 2, 3, 127, 77], [0, 1, 24, 35, 127], [0, 2, 35, 90, 77]]
def F4 : List (List ℕ) := dec [[0, 24, 35, 129], [24, 35, 48, 76], [0, 24, 35, 130], [24, 35, 109, 110], [24, 17, 35, 109], [1, 24, 83, 134], [0, 2, 83, 65, 77], [0, 2, 35, 65, 122], [2, 3, 77, 134], [1, 24, 35, 134], [0, 24, 77, 123], [0, 1, 35, 65, 123], [0, 24, 127, 77]]
def F3 : List (List ℕ) := dec [[2, 3, 135], [24, 77, 134], [1, 35, 65, 134], [0, 65, 77, 123]]
def F2 : List (List ℕ) := dec [[24, 135], [65, 77, 134]]
def F1 : List (List ℕ) := dec [[65, 135]]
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
theorem sp6 : F7 = C6_0 ++ C6_1 ++ C6_2 ++ C6_3 := by decide +kernel
theorem lvc6_0 : lv 6 C6_0 F6 = true := by decide +kernel
theorem lvc6_1 : lv 6 C6_1 F6 = true := by decide +kernel
theorem lvc6_2 : lv 6 C6_2 F6 = true := by decide +kernel
theorem lvc6_3 : lv 6 C6_3 F6 = true := by decide +kernel
theorem lvl6 : lv 6 F7 F6 = true := by
  rw [sp6]; simp only [lv_append, lvc6_0, lvc6_1, lvc6_2, lvc6_3, Bool.and_true]
def C5_0 : List (List ℕ) := (F6.drop 0).take 40
def C5_1 : List (List ℕ) := (F6.drop 40).take 40
def C5_2 : List (List ℕ) := (F6.drop 80).take 40
theorem sp5 : F6 = C5_0 ++ C5_1 ++ C5_2 := by decide +kernel
theorem lvc5_0 : lv 5 C5_0 F5 = true := by decide +kernel
theorem lvc5_1 : lv 5 C5_1 F5 = true := by decide +kernel
theorem lvc5_2 : lv 5 C5_2 F5 = true := by decide +kernel
theorem lvl5 : lv 5 F6 F5 = true := by
  rw [sp5]; simp only [lv_append, lvc5_0, lvc5_1, lvc5_2, Bool.and_true]
def C4_0 : List (List ℕ) := (F5.drop 0).take 40
def C4_1 : List (List ℕ) := (F5.drop 40).take 40
theorem sp4 : F5 = C4_0 ++ C4_1 := by decide +kernel
theorem lvc4_0 : lv 4 C4_0 F4 = true := by decide +kernel
theorem lvc4_1 : lv 4 C4_1 F4 = true := by decide +kernel
theorem lvl4 : lv 4 F5 F4 = true := by
  rw [sp4]; simp only [lv_append, lvc4_0, lvc4_1, Bool.and_true]
theorem lvl3 : lv 3 F4 F3 = true := by decide +kernel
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
end PEqualNP.Outside.L_meta_135946

theorem PEqualNP.Outside.L_meta_135946 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 9 ∧ C.depth 6 ≤ 5 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (931133430927461034 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, hfan, _, hsz, hdep, hev⟩
  exact PEqualNP.Outside.L_meta_135946.refute_core C
    (fun g hg => ⟨(hfan g hg).1, (hfan g hg).2, by simp [PEqualNP.Outside.L_meta_135946.NT]⟩)
    (le_of_eq hsz) hdep hev
