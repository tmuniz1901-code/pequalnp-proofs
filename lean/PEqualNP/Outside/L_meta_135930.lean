import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135930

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

def P : ℕ := 988
def M60 : ℕ := 2615987810513347951534240842431645045315929716077962908798218721607302370910488580305660104530507466131822931927619987366179553920147251083004047259447894239241837835650447017925067042251555454560047407752208612056538559879736027236124400377460220438127733515060190958901472126868316500692677165055
def P60 : ℕ := 2615987810513347951534240842431645045315929716077962908798218721607302370910488580305660104530507466131822931927619987366179553920147251083004047259447894239241837835650447017925067042251555454560047407752208612056538559879736027236124400377460220438127733515060190958901472126868316500692677165056
def M2 : ℕ := 6843392224754420067267615802155029678477750433019967082009570222054518827154459439853784360387958704939162520402595178922695630555528732129489966369668562325187324830610291957896279045834543995346363007430045976923800436475657723185260118606118342517072260174641752172049559927321869829269418968079705994209299618541268021202229230690474156075771735698010265989107288469703317173256652432189063303668332493245327259190501080742979290614119361832829766835802918190989193784212450506637101290060080920622073437308295131655237006331648353010947422729962028573479385900546481774498102990017067483135
def NGOAL : ℕ := 6843392224754420067267615802155029678477750433019967082009570222054518827154459439853784360387958704939162520402595178922695630555528732129489966369668562325187324830610291957896279045834543995346363007430045976923800436475657723185260118606118342517072260174641752172049559927321869829269418968077090006398786270589733780359797585645158226359693772789212047267499986098792828592950992327658555837536509561317707271824321526822832039531115314573381872596561080355338746766287383464385545835500033512869864825251756571775500979095523952633487202291834295058419194941645009647629786489324390318080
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

def SH : ℕ := 1976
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
def GoalE : ℕ := 34216961123772100336338079010775148392388752165099835410047851110272594135772297199268921801939793524695812602012975894613478152777643660647449831848342811625936624153051459789481395229172719976731815037150229884619002182378288615926300593030591712585361300873208760860247799636609349146347094840401145958857011440657874346853577798497686710094936641398849548667143744719427074446588922265475823984473485398154256283318684957635043704153600856423596728418256428790596415938987319575437061904860452010862575798598014218155921058894366165432197334087937876382457120461633880999358831450778014580735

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
def rows2P : List (Fin 6 → Bool) := [pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 32, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 36, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 40, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 48, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 56, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 16, pt 17, pt 18, pt 19, pt 20, pt 21, pt 22, pt 24, pt 25, pt 26, pt 27, pt 28, pt 29, pt 30, pt 38, pt 44, pt 45, pt 46, pt 52, pt 53, pt 54, pt 60, pt 61, pt 62]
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

def f (x : Fin 6 → Bool) : Bool := (10344644921750749312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def INP2P : List ℕ := [0x49152a54a92454a952a49152a54a92454a952a49152a54a92454a952a49152a54a92454a952a49152a54a92454a952a49152a54a92454a952a49152a54a92454a952a49152a54a92454a952a49152a54a92454a952a49152a54a92454a952a49152a54a92454a952a49152a54a92454a952a49152a54a92454a952afffffffffffffffffff0000000003fffffffff0000000003ffffffffffffffffffc000000000fffffffffc000000000fffffffffffffffffff0000000003fffffffff0000000003ffffffffffffffffffc000000000fffffffffc000000000fffffffffc000000000ffffffffffffffffffffffffffffffffffffff, 0x92664c993249993264c92664c993249993264c92664c993249993264c92664c993249993264c92664c993249993264c92664c993249993264c92664c993249993264c92664c993249993264c92664c993249993264c92664c993249993264c92664c993249993264c92664c993249993264c92664c993249993264cffffffffffffffffffffffffffffc0000000000000000003ffffffffffffffffffffffffffff0000000000000000000ffffffffffffffffffffffffffffc0000000000000000003fffffffff0000000000000000000fffffffffffffffffff0000000000000000000ffffffffffffffffffffffffffffffffffffff, 0xfff870e1c3ffe1c3870fff870e1c3ffe1c3870fff870e1c3ffe1c3870fff870e1c3ffe1c3870fff870e1c3ffe1c3870fff870e1c3ffe1c3870fff870e1c3ffe1c3870fff870e1c3ffe1c3870fff870e1c3ffe1c3870fff870e1c3ffe1c3870fff870e1c3ffe1c3870fff870e1c3ffe1c3870fff870e1c3ffe1c3870fffffffffc00000000000000000000000000000000000003fffffffff00000000000000000000000000000000000000fffffffffc00000000000000000000000000000000000003ffffffffffffffffffffffffffff00000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff, 0xe3bf80fe038efe03f80e3bf80fe038efe03f80e3bf80fe038efe03f80e3bf80fe038efe03f80e3bf80fe038efe03f80e3bf80fe038efe03f80e3bf80fe038efe03f80e3bf80fe038efe03f80e3bf80fe038efe03f80e3bf80fe038efe03f80e3bf80fe038efe03f80e3bf80fe038efe03f80e3bf80fe038efe03f80fffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000fffffffffc000000000fffffffffc000000000, 0xfc3fff0003f0fffc000fc3fff0003f0fffc000fc3fff0003f0fffc000fc3fff0003f0fffc000fc3fff0003f0fffc000fc3fff0003f0fffc000fc3fff0003f0fffc000fc3fff0003f0fffc000fc3fff0003f0fffc000fc3fff0003f0fffc000fc3fff0003f0fffc000fc3fff0003f0fffc000fc3fff0003f0fffc000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff0000000000000000000, 0xffc0000003ff0000000ffc0000003ff0000000ffc0000003ff0000000ffc0000003ff0000000ffc0000003ff0000000ffc0000003ff0000000ffc0000003ff0000000ffc0000003ff0000000ffc0000003ff0000000ffc0000003ff0000000ffc0000003ff0000000ffc0000003ff0000000ffc0000003ff0000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (9) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (9)) l) M60 &&
    (if NT && Nat.beq l.length 8 then disjPair l else true)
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

def ELEM : List ℕ := [3913554404120978473599117665317493692896875283986301940727433179694864402509665825677985684709912347346533545007474428722006117368606812058862891428627782919977841005338253185694613151101573339025542869472131663709638689021836930543071243407230031160667070114483146313643973369968609992389505335595532618254672285756197335626112636455658610927973532532493136232217508803882706249653968925345935733461805067492420044825595882547658375399441318106231964250316590283405692470995432556479084799017277979973094424053299605696039696938954536666308112997413792441683896876092368241415061903875816554495, 6842602894022772633990716899639375091492435870894397393093125552523881251646078174197331255994889682584280930015418111534184274373511093378555528466844439966791380770862193723333872391778500170213834787953878316304612236948814057319992035977894660914660702724811892666364102933427021123396900019398315641467827785911176767503468040991375648130818119781223149824598673159365667063018254248765534576168639802098382640999695051804495623369093447317676014138423145121697676858069940474549987988615114482078133128254705908192522238526187450800201565330115701053215209005223773944492034035188641038335, 6088161393746612278271000793764717016573039196170030095872647499732821443995789888560219344664944817908961376059469444720665889764596849502902700140469669733044284506874193030536188668919937196899286343027298981520328849550413088553588607265117968147062342877255756672067599969750803088404608153254486870976578042627380712072804039254392064557260265089426157791914627421934828856731035349738511447753803102431904555820854030965270550234520276331408653213146100648459174118189939062266799150053613964433542928492682843308466888814178930475527250290696513790831754552374549159393586445398287843328, 6743146813588687802107074187627366215329860323573871200553329377316083495781357684199279792043540660786920067951467156283925158412807034123703791577847513302636205197615445754526123557847595369854488573555965183096985417464231169825702020065077549937735762849700400066979763918644212600874164363813955335188806279833737735686485538915650679280063323610152120985467333004362494318619166738595809640349387154793930726832127408628783412745479993150921253690873850057746939661523175591896300283973185678364286367881712108530472672311045086623282343543914602756682908315293793509557808155954889359360, 6836709224559805132189871760855820842002087140356810382517005353361787354516831390629148076526640982334498388457829341699966148214446057371578392125757659690768331791409726905267902708160039609224290749198493117014673680481714685525990352353824504949987740432748941690579357379012150786215425202577267674331585345429376122690947308918006538086849433488659152220139503254749367145012072699456604822431998892765477911463837899880143402780828494507422805950410966063283935211188835803752420753125540753107587596623832106826151018062557109559261909633663863353160506701086998060884447067702653091840, 6843813201144632031681961883496712124869918199486937582765007379137525534092262781537226016064262183528432701942422948196568353852604806129988333251174760916331828329142611016329562594664434035417044724484002062587367476223307678313403096007837639371691757481217677241748470324065789139068095740712396836815259534877803291895502100348358020088306234772110180518386516911313051518193543151556562624661105614590652028547069333634806096690404743307361413920719065611492906373470993903791986745513634472619150283789250546354617610778287114415754170185656080297196577076586625852625409136476985229311, 8796512194412494805276361373044633057266958590759001217675468961023536766849871013883456396920913740353597625281052070071353791855874327009783424609985865614207521506158571374755735421782385256209239336805166497650683174841292429498016957721614059207687512554770174810228556699704729893073025529914252185624026696011718195165515459928494089075620172156015116739225643008947670209880516001988314504776581923197751304448134244279199178763752885111500904492438779352432496791909617312607428662863960632965271216118089769462350943999538926109616780523657268796886575549903602585813881006195132596223, 1953646190145839693526678172566706436779417865822747261610195185322776323367665751133974106128334383651022831803241602740999065421690687380916416842200051527950826048713678239901060811985203810951228475692565627806341538050197150222935560867644837758889624013348328975302634768312759201051952527622139759909044804859915727744017265856412637930772237912908775132880871772166835533802994616037479323464450316093268051925877313874054298651256071798860510615293212096235219590189510196585209409468802493969569927877819071814608376373778350393465743404753033123351549034941970595111372541970033410047, 10756315164290080594245214345459999701786374067305813271603847666124873169257420253006607561583415834401790793100327953733892662978521433187605307476037047358448410588150066555940966873691282274265883301321243512138088565876019721036116895910769428395810084329261010881145167702174600856960909144730126330270792534811749502307012533992811560235556885057490038089544768815285837391443965184187687735948128204584485392553813931167717681738163144725488764124280478348984471251820171803243236944381676733100819532599390502348124900265014843562733690118391584308380541803805416666149274432976225042431, 13365979634906514329743553414262932481008262202714447289417653140483300531283454394730400488736445923550910132767456996023140921338113139250846736061710943171730668339518757972360686363183446149225595838588606842132395406242690979864579299653813981297605597983225477229132934843186266953718604784980360747063989129745651597812244298706212765678049841761360504767464257379210181921783900607934069736089555917486582547674582682907414949362251441253786135998103344812322727481388050256202601183587516610455084414105957417969070523968217289461901373497281564169836395182574411787198997503302499827711, 13646686284400227438706040264653889696929108947730268367172834592272319177837330088029621511317833322666804640126567742278181403238522802334550722971575928864670358133162257072651608448681283166846235517047845882950860731127886497822005011004582342797501690385591207359371980061318546855799427277430266698757831264665486111595987543792750505922855401958069135233466523892627628380123672535085279068568718044771131559915194954323172105725322125232652347520540605696937089696835255402986598454020353491676739982360972489244165763181260012267946925623344573231746557826196634363483525108756027277311, 12930770406612265900116577374818942143623500761344470664848846266749188258242708227607600624724897051054132861039129238947784360697658467212860821149196467237497649340215054182044963437861662513044381039659287124651446421379280197546954814426177153725307631318732997086537791717083985829676488939696844298124572203079037146211056260727156165002662638947017510430804615733184625364768264996950761970365428367402780928198773100079825290919858236803720783261558666770071918583696551584092488157589775599338483568607780632794684212013762095151350382294839919107952517474663140176574709540452411899904, 13585749755785444668470893125649561914364986784310326913432168475440790541603542564607514707062195559667957475329740756195734608944766831660864808872150166520715861583006766612326554534102998563798877681205875001852657720827419767497593065385824101220513793103194003435785471091130977077869225659925647930599431835797750748352961645777157490691234288601985676556971320711928923221735274876527299724545687432314671150295721844106847261083788755296036496711739927520671972979072560375296522870579104783487721157373792852126505440738090524786325148967568037522217556872219861755738094741639550468096, 13680101446127522366514977454011883575898202226865261461977443103149171452134059999271048370581244675549637741365620643355304661173963712430111509622085316953338137614960727765897143253316008107393645512224873960959799342538230320253863869825118536372941645091281516100400222038840662915608583373024254159442860098561464278580067995716296307134256743250256946924696982803434752785693776657323579079574470641383383053778174060408365106909237007670016304436002868611164909449727717429545921985378446489434428480888852850027795360669557963516349889043468288679674483233053919512827706366168871731200, 12924922424509476440965351190599601492966410548097872700866339402464319895199734674919790958275782061658999796547878366554141568849904012880356375787497956576017414693936637494351598170395283041674910985700455298999414365349910278247480275636402115248732909044437975963278509306501788905961537183471308330733572025832818012271590742914820832240923049758002760506387214283001668482582213318441104320427944116131334787809704823720319657572195986864609807697552353162345475674906089708677240682535236424266049020005541795288331751747039072929763466227432411688407383226989564621780574281088431554560, 13579856446021559435055876540124401534526727791260108690589376083431529240989225854080745514971393807767289964748139632914451131435452120038141989109418045187645270525371782398277555614578747246664139229514191687530634326920983630331103984855048060004450209691954492371564703855028857114220688375897814552902746078377127400757567805534101066473900179881979375196071832767211645043126402366324171097415578072802037863156980057558720092052877501443350187621808794879171107113088759861605564777137599458030770179692647325702966631233429421769572125348045130281721934885490339113230496481335171874816, 11733138259363000441008553431743352920176083000217186902408945258786261330941253128573594614647583026227302209001948755104392195689366776878063515897137073122423823612506905675891497279683884179741497539167526326041259334901118296147584676344591847275254896335935175368796485086330980457486885408537272228509554432222620314660441195524535674220771233483111756845333705167239798812710310248340647283872214670397386466455124847611904282576982651866799023056312624285743167978235390816688993170651359347274576946738771191495865636289518355628429102055171024023607222766150992953884833438064101556224, 9773230045387861660936113938992565664058625582053632223291707264414173251799253054029583036066005062531791495797715929123385143742450652200117041310709341730396808655882330730097944940567514651667183145387960290137962183929478515827448993805006653873477450234800358030455146484675129666149332600563879370163926951326338706778345824925289701223569938863527395745997068135523928096859335939032190873874859918998234473555406278938300205828797405559427569421289246098572695097429468456795117781102883861271052450563290657614434315724342169355586732462510264705274874925000595307581144076158318411776, 6844181555486067500544514704670684265463064995145536770926014891585156402662840705510237464781027727294044110789772246311206986737546370880424404272492684683583268890358390192458685699890587820478891226906213637542988636002501389050528201234342024119483817624471611677735016921216718535141937916761096346950771451171359274900990420389572664020725351614797382153615903780040967283495050615612592031168025184392271877381307109681462957859145276347983519533182691260280710710354960538724214591505047359166013746361884355117951774137109255221693280129808356093743562795869189604504171944845493927936, 7598623055762227856264230810545342340382461669869904068146492944376216210313128991147349376110972591969363664745720913124725371346460614756077232598867454917330365154346390885256369422749150793793439671832792972327272023400902357816931629947118716887082177472027747672031519884892936570134229782904925117442021194455155330331654422126556247594283206306594374186299949517471805489782269514639615159582861884058749962560148130520688030993718447334250880458459735733519213450234961951007403430066547876810603946123907420002007123849117775546367595169227543356127017248718414389602619534635847122943, 6943637635920152332428157416682693141625640542466062963465811066792954158527561195508288928732376749091404972853723201561466102698250430135276141161489611347738444463605138161266434533821492620838237441304126770750615455487084276544818217147159135096408757499583104277119355935999527057664673572345456653229792957248798306717972922465297632871480147785868410992747243935044140027894138125782316966987277831696723791548874752857175168482758730514738279980731986324231447906901725421377902296146976162879860506734878154780001340352251619398612501916009454390275863485799170039438397824079245606911, 6850075224949035002345359843454238514953413725683123781502135090747250299792087489078420644249276427543826652347361016145425112896611406887401540613579464959606317869810857010524655383509048381468435265661598836832927192469600760844529884858412180084156779916534562653519762475631588872323412733582144314087013891653159919713511152462941774064694037907361379758075073684657267201501232164921521784904666093725176606917164261605815178447410229158236727721194870318694452357236065209521781826994621088136559277992758156484322994600739596462632935826260193793798265100005965488111758912331481874431, 13686784449508840134535231604310059356955500866039934164019140444109037654308918879707568720775917409878325040805190357845391261111057464258979932739337124650374649661220583915792558091669087990692726014860091953847600872951315446370520237212236685034144520349283504344099119854643739658538837936162027976229103068125856025435288198826276082504036594239529797578892136269462222819916540769666104379185685022603595558547713857435673647881172470660985993428277974234286757649147255033127753267645769769233962784489468123116024066159753381994585274514110183335813086964603841729308367466141600186367, 20209366964586629606727281471286082131039592080310379830720764790943830908357241702704144829872354588041360209198658828791489194646001451915214628397873619466788405920146115987717043507287410027826950919076164957594991574814306261711140081313400704083810189584534951202697623719383207488688039139424833312729155648654535885706646185011576159902154174198276208505138492514501435929096517136305798225435188644478666680499053053871076580456414574290009117139467258453972208474636958421197148096834070114169767964694475602052996796085570684282666324935841888185391495197648966135391911235521167228927, 20490078470615460120075174436102662889372706908876588793353833977846177369650904162914682944486779854568561978638878530498776892867292571137156298279277920588827062472149247322974640626934304743208155068721066657913813114472044588725745922136419173020080088537287590969468256597392622002190317224139271129812892667164485136667810321787119731374344861487591076625049560723770336081302041855941577965814922157678572593134576527354389311760617566264511499792240086371877887919653032334878194545944364802840121265122875972066250896440413012151848864490496730274960190888694208715411123322064803463167, 20523493623081399939644941621182409085651422462212488505750026241196669336230056970946571735968878204628452749346157663267643527789326288495248742891640303339262677339681653264787844788971919645084884853599942943203478162726756716578324971408872212478238572524285601839019352953762167246734090376613167517181786735965034320085669068024004657784562089902080143645557137457869096970326201974681306685354891965217378559826201334065443077220435294753950155086653207856603491173142628725726816184992164164988305634936591259740061208353739575081712100330906337682584201971498271600006283856402087673856, 20523487552412503184163183978150379657636087357774503649652666572305009567805323512307425370927580870364318671744771468952334507388224468322451639177216159052888968891732112971079500996285597522884179264617864618828032894261078205256849809568559578182771314336301964793354868378915748982457270886282502685444418131477390898613892953412747368750330681036322346578171136854185729365405080465400546246939566977767242610911876700428952184873406096426753268059106719197915780025185400987301349764061921635206799784313574213849876653581201848568931773750416367130998087606135748829005447347032624726016, 20530176672993558291802316034910813143451505965684219088763040696744619987663387910250368023484179977333697080409074616919374290124425532868010529636033920114675306762455689577121501484889512061382624799910552604350210578994346243686040381928698466099653998247975506001510684011323724779263809242682331303221654573312333961020996006614380251520701256134991453939884050917141869424759626263829482556529849839298493277878656281830870395976957669231442037336621553027666650397118874182908984957254487125976765427877461894202866750474429279715531219671309849861793984658189322841880873500363852873727, 20522704340523736738741144757049575106208798489928977136619295117266857554897782411501022290599574398570327636321836084256757347765757353902919793816274394232155008894462682164691996719392778843682910953819806785035350029614287591064955898123500421243944342603137453035775500198927061894459732704645154118383112673387779311549915944195037313119961319195903433227953836695732208700185657680423733465882859749492791724099294688800527634944624695066235631271716367128539330706479563002489937481538002349489666987120376871680856970449136660233807483024597743874639464627877858071688467452069681299456, 20516810673849134215764995963640116933227380687588966628273665831338506546113612605243237669173011333579065366322200707031476699503202010333029900239360905885922289046187095056734685723868071842723249128917628577101751900763937546671167490492401537486624941387670032601940863003568879544669986085752735721707641990139011048886365188027329541725811505597700347997475749597006598873182556046146631627856346991708881346830081842064088302531356734842439157890138826757845280569756683066367775635713590909414565660576150872438026556568237764746829069004034994390756528847854945073458125352997281071104, 13693467452890157902555485754608235138012799505214606866060837785068903856483777760144089070970590144207012340244760072335477861048151216087848355856588932347411161707480440065687972930022167873991806517495309946735402403364400572487176604599354833695347395607285492587798017670446816401469092499294569817394338375603607806228848927045600317168830199541784117031732171075378515907332833071432674135098859331597925982983830262563552055547240439661302762907208804152791865687122084597002483174861877193053865268344327676593152664657035448527439801876379825614243060369132007585164705593899398201343, 20523493670881942433782593256166913254375952659885228543987013325203690279288519439124832730969203380488800261768215822278000291729492444559601475991753879278525462445571019723793422299150552102740008519654919937883599779013888043439123988431236878890013905265923268272449781966162532744878002341103960153652159717102732299782297226406770463210028478948267212913804271273138069958950429089512642383242803134628710312968675141151344397523356369502846071271805786802154103233940167936183023275438527410056501918197147981683032367001206316527297311773430317253153869133600401287325809356185939214336, 20523493266170682650083809413298111292508263652922696220247189347277579628060203875215556306633116891537857989928123409323646357036085656548081669077458936326100548549041050370879532712971463961259961480389448049591903427782842809351025644308549369936982754720057692469405482994506104860592881041748582498203001810136889405017512152099353310607746385023883359775978538303860765321931972850607333474458488566946101469695730273877130913838078588382839990795006800127410306902403549303295612432609258050370155286073510786920769603977501782611486709929866495439196888178204881244283540017634066038784, 20523441867840690120338261368960262135311759768681091105289544150661526922064127258737450415950132794768189466236386964120696650973423579085066190962001181368136483689734942550815555268227269993293987493674518236546466821440098080162535940727235732902026635395129565482779513594139763556382476023615620256159947625474841769889807715057374930117920456627134011272110451205643076420588030509633102058850538471254778374031732130052018485807800386142067770241535492434948172797252982926594435393292049370204133006371587052113398699967025975303540275797261125066660286073786411385569240507324204843008, 27373568897449224968481571514347189670874728084968731545533629749524094933923731959678038252653386649923732428859031932348255190905328226522098291423826772590242239186154172994648995671285439603868643284427754975057260255368209396078420506678427029451652662592982022758351303757318092324169828760983969843453014360721491369850121311314962121312563826901463050746064794800499755516837377276550850012086382887734999713612016901303716162858041639001437154014592188502114448662385800610830864241279014944217148044289178264734196201208520872656968691496268818325568948704192663150271673485572737859583, 20530176672694804901213955712192159992396977651948764463524059527469576106769272519824253892265427944984569908456436753425559560349799494392608325054158210265054914355543881036752716625450895608522280276997708998133459818892551672893160388072308686934580402418340270586301743829996222494900409792904263849243714742180223348647892080624487965236792091203452784756957506330796438343580724844361786708418050394489672454421515820560736872243922277168607387178789270311125254878173350104193762951218934023595074606980883133078959194876872519646021268766306789752089562803646181375773570495555670376447, 27372779567091019273440123015229851522707573915012480138165911541587262209532994932054227812283757668005259803412652194327012246941593135865416609248347287543871785635045835435547570091527666344811545718592641822209010505968608943704252416370690571805583099930196207521677021990082621473751559124525163808183967317006538381617740029103228971222496667149099271060214360223093894258072605867461941094726439502599081124742636448952899400279309964564826714014502768828499676134925195677137778447378489883650313113212407154732020804656451216363478862747436244947054544198470119934634331581456479944703, 34216171791845439340707738817384881201185324348032447220175481763641781036687454371908012172671716372944422323815247373249707877497121867994906575618015849869059110465656127393443849137362210340157908726022687799132810942444266666889512534976808914322655360104837959693726581917404491303020978092604869802393266935547806402819969259793703127298268402847109537049321648692797211431329258299651004398394771995844408383933137529695878690893429326397656480850305687019488869919137646183774879737438570804272386550520702286387257810988099569374426285477398273520533930099016601709132434571473547427839, 29326688867879079298843581252259980356554801053191023463066896509120309565928941625641838461501451102240079394615136637522601404123457754130514111500656326324115116246224624474127812934116373367954076297994388145177415790663480076939450663256263008985374704199668136885820062664796999955912217234745190290977419335283227292443926016026870460545844272765942796885410056187803138846506736179974982154150114216776877552800596256454447653984683258442431137912294780014623023427358904620148848463017032483348340796437009312475446006641809865869047004753447976143915345828077965091297140891806481776639, 31286491838553340796048061751925088737219625366365714517632558332288429650720798572567960642747291949219278354308113490501979554645107629576075206585042734334010385079980942429629804011194914260304972323611381442909489875302992890591897251729124455947026864853186267397293847484140210344769166048969244312898691390435553565913700226064234028462872092151520836056866634224395788911213922480754877646953125684320467170125317173396655553580521230223978064631689232921952052604457523323154540814561919494967039844524275897313835919259959902595575958308277670028818699505444861989643583403027427491839, 34216171791845439340707738817384881201185324348032447220175481763641781036687454371908012172671716372944422323815247373249707877497121867994906575618015849869059110465656127393443849137362210340157908726022687799132810942444266666889512534976808914322655360104837959693726581917404491303020978092604869802393276452456020660631571167393691286661853242912398490170251391733652111538231682498893534092677574891659087331132605387666310875323499626661777915332875387002830946856340359206172884504473010284034779252704362986461443784727767293779196076861339880846739805894407195655688589586058759372799, 27374358230944341264700803402010385905114429549147256517910650234848888407702680586776047070819911971508040359808109237054552797502636721170503121709001211057626813009836500227622662275148685617959358340847725993181392985836652841777828532478256168330994981466937809854719457428492337160403792620112484145490429631323605788000093816420564277383677218434982856852643947534532643127980613590050565334620220443363536948781372196990934924633644930097811420671920576699413874138774408375959031873102157481326274385253953898509875245996735607724100519092259983640780543005901734261350492338680059920384, 34217750455698761331968419204165415583592179982167223599920220456903407234857140026629831431207870676447202880210704415977248428058165453299993088078669773382814137840446792185518941320983229613305721348277771970105193422312310564963088651084374510848067241641579562026769017355814206989673211588192190139699729249864873809202323047111038433459448954132993122841751236004235960301237266022239628638288552936608864207971873277733914215247764291930641187507723494890403067922986858882596133163162238401948347822562249030165112252328383960735047941822222012214259928906448216035848595328697127403520, 27373568899017680269070463208620118713911001732079868328038280888218075308617837759415137441551834819756650081610380715690782522222114928517959865478674249300749299322441167831585116183338175981385452029720183907695201745902630892741040474424473370068289040698567008688198239709287479317077675872321439964647702305208392067839746660207224394655580065635550329557106713208868857166429845634044230986522350009094250076928716018921632229109411194326645527099883810616265145217572156046401955847765931610478109659106058386426498078823050088016480119974034240482771858765696805278304573446175735152639, 34216961123772100336338079010775148392388752165099835410047851110272594135772297199268921801939793524695812602012975894613478152777643660647449831848342811625936624153051459789481395229172719976731815037150229884619002182378288615926300593030591712585361300873208760860247799636609349146347094840401145958857001923749660089041975890897698550731351801333560595546214001678572174339686498066233294290190682502339577336119217099664611519723530556159475293935686728807254339001784606553039057137826012531100183096414353518081735085154698441027427542703996269056251244666243287052802676436192802635775, 34216961123772100336338079010775148392388752165099835410047851110272594135772297199268921801939793524695812602012975894613478152777643660647449831848342811625936624153051459789481395229172719976731815037150229884619002182378288615926300593030591712585361300873208760860247799636609349146347094840398529971046507609614554363822748061052358939742443518555340283066466185389371485973185686360187846212624465362041315243151973261685328637500667109428270268661584290938288045858264965555583511217334844082872759888725136358350371005397909489459506905033751750193602805298123002819046669964670549360640, 34217750455698761331968419204165415583592179982167223599920220456903407234857140026629831431207870676447202880210704415977248428058165453299993088078669773382814137840446792185518941320983229613305721348277771970105193422312310564963088651084374510848067241641579562026769017355814206989673211588194806127510233080908193792233152784556366203811942076976502388442428795334291548774640501927527606410137572972721805248138584973683629281900698038925967647264395632742711438003709212902449683850687846329938163732435126889970662305824840636707738370876408138403114244069959094216160756814804592623615]
def dec (l : List (List ℕ)) : List (List ℕ) := l.map (fun s => s.map (fun i => ELEM.getD i 0))
def F7 : List (List ℕ) := dec [[0, 1, 2, 3, 4, 5], [0, 2, 3, 4, 1, 6], [7, 2, 3, 4, 1, 8], [7, 0, 2, 3, 4, 1, 8], [7, 0, 1, 3, 4, 9], [7, 0, 1, 2, 4, 10], [7, 0, 3, 4, 1, 11], [7, 0, 2, 4, 1, 12], [7, 0, 1, 4, 13], [7, 0, 2, 1, 4, 13], [7, 0, 3, 1, 4, 13], [7, 0, 4, 1, 3, 14], [7, 0, 4, 1, 2, 15], [0, 1, 2, 3, 4, 16], [7, 1, 2, 3, 4, 17], [7, 0, 2, 3, 4, 18], [7, 0, 1, 3, 4, 19], [7, 0, 1, 2, 4, 20], [7, 0, 1, 2, 3, 21]]
def F6 : List (List ℕ) := dec [[2, 3, 4, 1, 8, 22], [7, 3, 4, 1, 8, 23], [7, 2, 4, 1, 8, 24], [0, 2, 3, 4, 1, 22], [1, 3, 4, 5, 9], [0, 3, 4, 1, 6, 9], [7, 3, 4, 1, 8, 9], [1, 2, 4, 5, 10], [0, 2, 4, 1, 6, 10], [7, 2, 4, 1, 8, 10], [7, 0, 4, 1, 25], [7, 0, 4, 1, 26], [0, 1, 4, 5, 13], [0, 4, 1, 6, 13], [7, 4, 1, 8, 13], [7, 0, 4, 1, 8, 13], [7, 0, 1, 4, 27], [7, 0, 4, 1, 28], [7, 0, 4, 1, 29], [7, 0, 1, 4, 30], [7, 0, 1, 4, 31], [7, 0, 4, 1, 32], [7, 0, 4, 1, 33], [0, 1, 4, 16, 13], [7, 1, 4, 17, 13], [7, 0, 4, 18, 13], [7, 0, 1, 21, 13]]
def F5 : List (List ℕ) := dec [[3, 4, 1, 22, 23], [2, 4, 1, 22, 24], [7, 4, 1, 8, 34], [3, 4, 1, 9, 22], [2, 4, 1, 10, 22], [4, 1, 8, 13, 22], [7, 4, 1, 8, 35], [0, 4, 1, 13, 22], [1, 4, 5, 27], [0, 4, 1, 6, 27], [7, 4, 1, 8, 27], [7, 0, 4, 36], [7, 0, 4, 1, 36], [7, 4, 8, 28]]
def F4 : List (List ℕ) := dec [[4, 1, 22, 34], [7, 4, 8, 37], [4, 1, 22, 35], [4, 1, 22, 27], [4, 5, 36], [0, 4, 36, 38], [7, 4, 36, 39], [7, 0, 36, 40], [7, 0, 4, 36, 41], [4, 1, 5, 36], [0, 4, 6, 36], [7, 0, 4, 1, 41], [4, 8, 22, 28], [7, 4, 8, 36]]
def F3 : List (List ℕ) := dec [[4, 22, 37], [7, 4, 8, 42], [4, 36, 43], [4, 36, 44], [5, 36, 40], [4, 5, 36, 41], [0, 4, 41, 38], [7, 4, 41, 39], [7, 0, 41, 40], [7, 0, 36, 45], [4, 1, 5, 41], [0, 4, 6, 41], [7, 0, 1, 45], [4, 22, 36], [7, 4, 8, 41]]
def F2 : List (List ℕ) := dec [[4, 22, 42], [4, 43, 41], [4, 36, 46], [4, 41, 44], [5, 41, 40], [5, 36, 45], [0, 38, 45], [7, 39, 45], [1, 5, 45], [0, 6, 45], [4, 22, 41], [7, 8, 45]]
def F1 : List (List ℕ) := dec [[40, 46], [43, 45], [45, 44], [22, 45]]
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
theorem lvl7 : lv 7 ROOTS F7 = true := by decide +kernel
theorem lvl6 : lv 6 F7 F6 = true := by decide +kernel
theorem lvl5 : lv 5 F6 F5 = true := by decide +kernel
theorem lvl4 : lv 4 F5 F4 = true := by decide +kernel
theorem lvl3 : lv 3 F4 F3 = true := by decide +kernel
theorem lvl2 : lv 2 F3 F2 = true := by decide +kernel
theorem lvl1 : lv 1 F2 F1 = true := by decide +kernel
theorem roots_chain : ROOTS.all (fun l => !nopt 8 l) = true := by
  have s1 := lv_sound 0 F2 F1 lvl1 leaf
  have s2 := lv_sound 1 F3 F2 lvl2 s1
  have s3 := lv_sound 2 F4 F3 lvl3 s2
  have s4 := lv_sound 3 F5 F4 lvl4 s3
  have s5 := lv_sound 4 F6 F5 lvl5 s4
  have s6 := lv_sound 5 F7 F6 lvl6 s5
  have s7 := lv_sound 6 ROOTS F7 lvl7 s6
  exact s7

lemma roots_ok : ROOTS.all (fun l => !nopt 8 l) = true := roots_chain
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP GoalE 8 l.toFinset := by
  intro l hl hnd hlive; have h1 := nopt_complete 8 l hnd hlive
  have h2 := List.all_eq_true.mp roots_ok l hl; rw [h1] at h2; exact Bool.noConfusion h2

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 8)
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
  have hlive' : live bopP uopP GoalE 8 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 8 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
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
      · cases hlen : Nat.beq l.length (9)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ ROOTS := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hlive'

end CircP
end PEqualNP.Outside.L_meta_135930

theorem PEqualNP.Outside.L_meta_135930 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 8 ∧ C.depth 6 ≤ 5 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (10344644921750749312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, hfan, _, hsz, hdep, hev⟩
  exact PEqualNP.Outside.L_meta_135930.refute_core C
    (fun g hg => ⟨(hfan g hg).1, (hfan g hg).2, by simp [PEqualNP.Outside.L_meta_135930.NT]⟩)
    (le_of_eq hsz) hdep hev
