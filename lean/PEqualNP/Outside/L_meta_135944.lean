import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135944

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

def P : ℕ := 924
def M60 : ℕ := 141812983367708498267942666831007057202459354558886953263833223277658525196114003519551116418471942004184601191539094262166460537485590525416453416929473364427849849743600833315151825889043592154525680139765876503569388266265666970077237981829515274335102568192877188951851401215
def P60 : ℕ := 141812983367708498267942666831007057202459354558886953263833223277658525196114003519551116418471942004184601191539094262166460537485590525416453416929473364427849849743600833315151825889043592154525680139765876503569388266265666970077237981829515274335102568192877188951851401216
def M2 : ℕ := 20110922251649967162864105411026130564746114383645687779902750642486612264183981360005005755383360159636775242544194353749102068749132764137024846941834869653937583848429775913489414849548701239275574155769260998907455661447168187076423557262222801163028236749929075238642460335399111544107778623515767684387240655224360567482252134640056333760274637518523494527814613393446210973896702812041419273199377798441687035424025961527508419143510488610815947014781981483331131601697323009162695639514516983341231616841052255923222189728033602824811212862606278655
def NGOAL : ℕ := 20110922251649967162864105411026130564746114383645687779902750642486612264183981360005005755383360159636775242544194353749102068749132764137024846941834869653937583848429775913489414849548701239275574155769260998907455661447168187076423557262222801163028236749929075238642460335257298560740070125247825017556233598021901212923365181376223110482616112322409491008263496974974268969712101620502325011032917260956096510007572544598035054715660638867215113699630155594287539447171642869396819135945128717075564646763814274093706915392931034631934023910754877440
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

def SH : ℕ := 1848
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
def GoalE : ℕ := 100554611258249835814320527055130652823730571918228438899513753212433061320919906800025028776916800798183876212720971768745510343745663820685124234709174348269687919242148879567447074247743506196377870778846304994537278307235840935382117786311114005815141183749645376193212301677137370703906601615846781088767210333324262191970147626464114892079031712788731476158624183385702996873668115251746190628163349529694025702536583224567015460145402292797680568389061733305699250163012295185579354701141973182971825054282499261445626222975270582316933253264882794495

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
def rows2P : List (Fin 6 → Bool) := [pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 1, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 4, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 5, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 0, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 59, pt 60, pt 61, pt 62, pt 63, pt 0, pt 8, pt 9, pt 10, pt 11, pt 12, pt 13, pt 14, pt 15, pt 16, pt 17, pt 20, pt 21, pt 24, pt 25, pt 27, pt 28, pt 29, pt 30, pt 31, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 43, pt 44, pt 45, pt 46, pt 47, pt 48, pt 49, pt 52, pt 53, pt 56, pt 57, pt 59, pt 60, pt 61, pt 62, pt 63]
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

def f (x : Fin 6 → Bool) : Bool := (345656545701003518 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def INP2P : List ℕ := [0xad55aab5552b556aad554ad55aab5552b556aad554ad55aab5552b556aad554ad55aab5552b556aad554ad55aab5552b556aad554ad55aab5552b556aad554ad55aab5552b556aad554ad55aab5552b556aad554ad55aab5552b556aad554ad55aab5552b556aad554ad55aab5552b556aad55400000000003ffffffffff00000000003ffffffffff000000000000000000000ffffffffffc0000000000ffffffffffc000000000000000000003ffffffffff00000000003ffffffffff00000000003ffffffffff00000000003ffffffffff00000000003ffffffffff00000000003ffffffffff, 0xc819032066320640c8198c819032066320640c8198c819032066320640c8198c819032066320640c8198c819032066320640c8198c819032066320640c8198c819032066320640c8198c819032066320640c8198c819032066320640c8198c819032066320640c8198c819032066320640c8198ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000003ffffffffffffffffffffc0000000000, 0xf19e33c6783c678cf19e0f19e33c6783c678cf19e0f19e33c6783c678cf19e0f19e33c6783c678cf19e0f19e33c6783c678cf19e0f19e33c6783c678cf19e0f19e33c6783c678cf19e0f19e33c6783c678cf19e0f19e33c6783c678cf19e0f19e33c6783c678cf19e0f19e33c6783c678cf19e000000000003ffffffffffffffffffffc0000000000000000000000000000000fffffffffffffffffffff00000000000000000000000000000003ffffffffffffffffffffc000000000000000000003fffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000, 0xfe1fc3f87fbf87f0fe1fefe1fc3f87fbf87f0fe1fefe1fc3f87fbf87f0fe1fefe1fc3f87fbf87f0fe1fefe1fc3f87fbf87f0fe1fefe1fc3f87fbf87f0fe1fefe1fc3f87fbf87f0fe1fefe1fc3f87fbf87f0fe1fefe1fc3f87fbf87f0fe1fefe1fc3f87fbf87f0fe1fefe1fc3f87fbf87f0fe1feffffffffffc000000000000000000000000000000000000000003ffffffffff000000000000000000000000000000000000000000ffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffe003ff803ff800ffe00ffe003ff803ff800ffe00ffe003ff803ff800ffe00ffe003ff803ff800ffe00ffe003ff803ff800ffe00ffe003ff803ff800ffe00ffe003ff803ff800ffe00ffe003ff803ff800ffe00ffe003ff803ff800ffe00ffe003ff803ff800ffe00ffe003ff803ff800ffe00ffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000, 0xfffffc00003fffff00000fffffc00003fffff00000fffffc00003fffff00000fffffc00003fffff00000fffffc00003fffff00000fffffc00003fffff00000fffffc00003fffff00000fffffc00003fffff00000fffffc00003fffff00000fffffc00003fffff00000fffffc00003fffff00000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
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

def ELEM : List ℕ := [13616872613937843585411108105279734738667569991251178599633137678028904142483600017922170050861193628212484089209362214137445625095192669979672011702464170320537613331136230696648051022613469677284980464141655700658971092145486326991476180658560636562017857124308351471496426420168555633650691288493593491654508485813042922686172144721068700137982062939253622966189473199196705544038994727496492635431872296604018158396902054705989198305044852926210585517591718852032079367257691028634897514974672144566110484278264872710648145330008703416852124137028583423, 15719333464934204756109429399456454900411160582875250607157857327304443594039918273992132957585301149585227952050048752460538149894689260412006736784904404171697514252976409106862416559077788128288987511936747085418337790447389721237241484362936719645942026289387932762508396944795840185074755905310482283349100582339936245689951605489668210742362667194043522852712885126144107868519630998782681157358373028900911092656562649507635971624498580441699566472480078048950046238094679264686337118816121184664019246182240390122830892378840801418310732574246305792, 18981095158850161933051312953089190619411022274708487472742686073878946784255543348127577875742780518875092726556461770766782345543727313410698662418015228455652876738667969354474461122966858807739764490968077689410934283425960754743678796726939347506801318630903229831147717232968544834771390575398172165001017852903128505825582713570556629077976410778964870974090770809615081832052092952567116465210044738839567510560959960126303896423931845675581573803245292681504837240601201347183980099020536681705248007254037871609552637683497177020508876324670013440, 19963553500429126854698255269259417631078468909164272733581199069930676708722253157687366755689540970789004790696072790957645649504838508964932308200397644562949802560213963398319916733307172114514646564621308416455164020402120124282010049087765099166784192233776480005432870742755923977235026497697771108892404328420494796768831817656724511105436026864117549319180321289477070560480540419272399523978034348391258233831453521454245250284503866098182620571134225598011122165261655676052844708944630656201652481480002816800994310257731672627635938178809987072, 20101107257875137339191886952259255821721372677647277336580939382861108313613427289950298139719438465917478193417811725061404374826352603617870096264447560009870819309228103291123721607423901545475209314414071258876512968278242328557932988976306248574609998288333433991847524986190299133228133995989875700550539155374516420917655782334391563066348682918049248547360142511923213443027431429049659227251461719932981272924692303990133061271431822125571096427553222223588394592508702368509674743922542303222504905958178218384458295695043204144115015705757220864, 20110917456837032195701684354353589614010456006082177511152884242120679729787970315710830161184736218593960489736731369818092478041371431237608236453836105705841952921859037361830770870205315087519382962602890527829753188540256073873678526992362424482378323831300914549265574432677009387048198176108831474372429523911129328375467362511109143996490324105308616821631368896567022251177547267070220650717730465069501715153582045029382382820798971994964045079013561931866652748529664231128919516940791392716659122316101463449412017144757057860766805204286832640, 30800069007780350939978037357289666502063233559275994501097240467889656137658830419464561432912170615231907110999901422310776143436576893378311929611282565333954533179743016661225623245240517960903840613527342095641175376640683316391556675926910080666560693857548739781846308006366181006401536462860653178707361861721090767351189829071226141181113733098152119705359441218592860721874668455665522333179257886843183907788742170218832340244501693819346150968200753455443111289198946907042047520370381641671146784083922641322480953159975296390689484229971017728, 38757981574391631727270710969498784266507725782141810265499255822416916127232650592459753086301044481839355415347898251785411769051570565287416512759755748466155762101229174969263674035548142323221275674089582688251044828846529105990008103619032877867455663056005694929443436029396437900539467977974957965070728516880609535989438190419623437219780272072192015169172143893640374638477362894696490006009743035545119414112774457049809667972062716770195895051435006412201277519548069404604578392449445654241446180058687133357442464004941414094095798206516428799, 32764985690883408451564980713085590977686795900118012761731208025072576787021010258756724339211880505553503726915168867593623632444950973077490621887178355291039501674208422149805722264859940444435417149747979458514745183731142023572209421746849032834229115837197895126074271824044808100622049755294300415662446090631742662435006764917053577942696248899800120480684309161459531398114466855458966795929172509381567748649695665270762073891898283990662080068497148846243701839688358402514603554023880876650533460974757066845253707760771343985952791173823201280, 40054826585204531392625651167335595509884025133133028870450117011808498668086095827303035098158813960807623573939043824808808475692234538586929746116970782793026156092455329728295619579817790519140476116900275929370071514734641432315792670163096553560646533417871836653854792499890515456015589355629000609767561558533149901041252362654684418793811499855465362515225161634244677925770026448687480851111500122945391991156218272616547859124099391832761973281903825653955477971565179991629665339000361916303288264239650189321391454708801742101030635013087952895, 33629549031443632339037254603824974989174772443468675918712801629640478214113720341928050631648330496034425003430584114642181143176676392413595643888278058928122725384568052855530623361393440618387613315317049649665726196610503585088069052410129000347122137820474437943795957205006236867841706109605761107795037492302277709132004207129201573688811189815480753239907543438294302422438281766813231174090803486320367853985792073727853356295934366883738464357142062055080500131188913890622015812239562768057926537904970137740169627976045386347399304225683931136, 40172721586223272426800319592766438510063495224238150974307036403292327165460095553691497685669124422240614361563239597951114268921620314805058369898253495263239858203641693066416174093624603651963162024984436465263320238831439240338264291860642337707736385037468544010418260628716465831259568923617138861526356632379981145287504024528704305075156175024937408101091477837271895629874659004038499531717858755558282609090615425487397930580635329362286635761147845361624964604725078832391117690708773999392299661535402063617917207067762195346711183815367196671, 33721149246967475883977908691842607637978074584534367012194485857262135528799618987689965805041954059862288078927724911118475035778602577822597857895681629875569706741732243505818422249592437214863576163477078666129168887648264360687217461864646084272168176968605254775867995084135409445283458029678177002412421492316166048474008595618652937060280023758625184766188473056012467194420806991908695490136435228612159781422285389124123878722435919763821009683497917762480623901177940357727664401503040800724078095826020225465904878588649049240991613364551548928, 40218675128145439366353297187748644051903096851655464483825092488601101455665371040192513896305398353541224688787837735578579101641208224048993943954899839762713893595491642308932180079542336486447761926617170291221226495669800669015038822294666403190516151943894681164760876993021668409810924501836827558567107459320114430094323600716919993664599997135724675802990369441999873740439024788720294918945654384808213720747360892627015219141061732509592566291210986279802113261983099057742299136423207613747000528092527377475645941892470063969597952203446812671, 33727791619102886861565880943578194660993545758550376607678958536760799907313501075478972830811813700902641993289240606102729901951546444496245665566659902633076297453557585285007464886727287810502669801185776031429213316218440741247854157365502879488663975308885141464964925486104427721685318778894040560066129382297477963342854150149640024041094860281722001594030951183217447308917397178977826241511072631931796956920658203597611808481142866080057865794279820408144394350168126324508460310121323371463130327617743162589900060660049295705497897191369342976, 40221842954971923245275122338107390821176709006074355062912564668362008493326031978164038892000836465177353070745241685351012338683283184995084276473310112701178436496297234600450186705188899432852841937097292194874422287361638033770147664809865783881788679146582275033081996037539360387229127932739919774735289937875415422683289626362650487613926801799887227249419117699438702434092550439671725591037285726625096987477877819192776610931721936062748658831889423342416600969013874953580748000823174132502102512658727685416604481270783671221743457875158630399, 35201482377951685436436715217515828358605576749241414915706736278349733026736709443947907888365210214594608468599310215247936056543171534830606610710466910613961512316166115792646414937584207199221362096133610782531530553485071899050729136553546019285662293843039189887871421753234974314404835237192383851382094947127540625833811638288106927472880419192512334927778952274922988422727806260817513670111246152696192893914597910720132238216670327669745209177880097665473781959578541453677201282474050962383494827034154752056885268698022974154869925142620798976, 39720790749132615578452237957082078290708834875633698723999308407806881879926714898181814455729591773139262695095589015477588576393510567266148482376122461321264046372337814495669292443557842215358538218309735990112652843282614951083038259060775650193137524577110123183069613095327633793656868490547805965742504798564245260646226950052230579868007933817543047954653930447728623225637323314615122498855927211927659780150976621968824468118781075669167825127409236031643364722511985176518507214391640870668235660084228021521942640820382209933572109481508077568, 35830255716584171918973534810482585465157274966520938387060607969791055858223899633997138712968661309222003194594243106209640218643822024549031583726739273825635098101406185020351831408626489367564561667706008084325793451894557908313665041625159520808970263039317008001150857280194951729182502284286996081918082427762971342187919142514610035218572303409146669562860900414664275147096695192951304957205810065204679868049195861048305944262439720016093704513144241212495147651178660195966222949633505209613740463328300677883056812606688820269964886028801015808, 40074475752079094017562360680285548195824583292809960513483949712417288972906234517692372511072901130425780033240267144706747718253971273101957155142232514216887386408643739311809331582855873353790220720390569415362619681849288311358433606349987900329812428983705555244075331078155035521342837365752792679097903793446180835235368549911895354149775665686061391664661532787849325229696881849186614270529352908970863529286872232968592115933583703745420376560034025401128283955572320763098350157156280597934394498016047040887212769485950859425604210449467834368, 35822584006706254286805003859299119971074495567932763372735922607595441429685438938862102493805979380676328300418399903381855854641738609661495855257963885782805835384709680781978889481633822134615259013152023096710299212617264779989316953628656605618023838733970840938181317188338959622627749357423716630627750085204197208887270073010334766428935052592504351738101431167925356574050094127542688598565220835257810398814529942658388000271131802356852036012508168252810578830333645770549451742049360015964497569863583947384810868167810608970276982746953809920, 40219701219403022134224523314468851880550266459881140130808375387543335006335869345090340114265480554099928330137849281638290807577568782642430671675057817706637665874354383442986078383965270017700086124737317245399462869002703643958704634235031964928584659343608676293459525413445402783890697790908176722046370962958976592684841584093837674900325572556635408717600823257034386685290373924372490332443369510459456037614776933894397870911819577432050520917089094986390125203664381880971951399718337438604489815958939172968922699362140602241771191258262274048, 35830251968767334780413052634751457082780667197388474305474130607016699009499444235011028353280564824878757061586094789366565656861587229198174421111907057797243458140063610685804624127676939705338599431863362046551620342279806056249792215390107451466792437106588314749548625011679817661764096542665694763561323406971945451160107653998487247878251129619723663793984393204664673933229674165207187800965267676778752048337401288874921069217539849321078834810724917916594084932020493456670854652241963230776930585179461068374235720327732344586956730392018681856, 40221843456303836497126271941110848561133178158860329372642112247381648842696407074701946276256192862573981865289074040410269108572738990725490246010503191388171176731631387609867393000703565989020919354214797564511381959602176113013974910489637294987584386513958683039510267036591254998574414785785154362934688009727841257869815583282402774381151136716675464935989087604938878134260909724728552553509591414075034830320795328717114123514778680337216670770332685030884877257998496057469793262543983313286211017000985297044451568651932720341743233111727013888, 38974122409527115004829867669138252807070442340640346699657732687315513217374891464933633421610672728334066775113089180622644553491681227504002051652624920853967494433100200762435664959593083689207809081224698228437549276494547827044305531376376823816320808116316718550178662107693940006979059084937470535857985007853762556201620721641876392872823422779631157803115037862873423662757667981212247521864714798664929184407985427841708043335347174159614668121568046176009892399882108694974063710410900803512877201080019818140000389719729155885281650547313606656, 40192370753052108108647911375262616572911277610523789066471653741467334803970867760891322720588369080603581227227834088599987579055150123145678612849457691472510352562641283817337542595778349711597750285903209875243460350227869426134230428962773225183321176248221141763686846538828751893242915235190008106809918483918581881357298078865517414831138289900498251545785281023111150677568371014710107013722119885449270630832479976793857941660109514835781420282375435070168330209375394346588152376583300501076486521336125382116990937677566899412485589681378951168, 39082753820880433865022740287315765272887634663672331558248805790355523481526991386474950067028672869042035559927297554930652265214454322607823589483560656629545997578487761042190455467791484720398243621058946232004389249485059823018742333374691620042435426145659507320835629985152738921504167517590329152592473580152702108725019933202683470626541018443875360593592769443150069091253753516497692925052511655891667206533140108574145478548705122479632400475363453632691607791766864644551166804679585676604920225326113350010244403146031379918983039706491518976, 40221293099144799732948670440084942297736989055974808810880320951357756144709941971612937459200266435024085845135364648395738592653891122694794863082571871143852866166267863430386556961696678111367878495861724714097969325113479634435716566852999578365032364273435306979444532904804328134710914300829254081733564738573663952982722831982377389038333350290185747983487370665280648131619176489201921313807750399764255647800564078597308317433679522543152163784999024239063887244737685089467879317292527275005295921568207251830210909688576206895263278049148272640, 39092012885069188561054459183674462335272836906240102509530191949656692009152402781574778042344234792916468289037289129757189351394921530698362957752197036836979427055577631401060030052888549187046677176652888013937784513552578414103266211951643516404823508680595106948061654181836825003761306743770017748109763366187258111269471312245877591872525336021517749446580648746122642324980691095645060246890287544837661162921515947494399945695418238895694273157831922349023834194516029044589547360453939373916633195967686185144517561382869624768779624307067191296, 40221844233917939893426748945820579027640870141841938034170879651316159033259073602273641505350002263826135412344292718325889609688442742223993635003324036632390570301808927142224031639381027186763618588456602201117814281307974788666938226292103857910412607281467187909636558154606952306273839254768521260038165321075720857896083033115900848722490673899802727404770717746951883706042354748075115415436243255954782133641077980716303171836333555996483239753990895231009918998009482552048743534536422667187737167284557661760891472901451815762118482947102212096, 40064732680571451810269046440332827110783158487690273782800879038174825304370832485153518613180086570357007626044435401782699376832742187953103027503318720137600263299505255096471047632296804776356973924645368863117066971433190860075798170647593732820872651269662117677056808538594429098318827916507264440250056916052763605351440841373960463703709719541089158866687923923968216826469362580510587058192956010555861571109903818970965176920586102717936918986042373561891967961785090416231758529469590815000722707820908952788460952778749601941315354687837306880, 40221772581032746709349306603238107471508911866412651847166760699590184246332810682494157792995613185623025843157837821734554784996714452903749070845196223743095526266796363419951420407531671362184030265928532810029521340141507966916991981940923217246578012752305946797508507861150017100359889824211917737967367878190968747299551027897268277988624265278124628055481766664324489124832014891894310239435295654651752006494293929528429972922370562727448692042209037226369811999379913646656152202426616111105897913299376594243436032630092480480058024921942458368, 40074470992389024037151268385157295242649996457099026667378403197439822430734619211262654454712810084494092152727407906983280825651949934764684806137826548595936044198804746074329730632771564091175616256408769329415544806104618280926601753084636307048808771202886309417493289474237318808021988841764576669075695034697803873037944569228914115121071979380676580727904834215780190895800095490973594379325172850811779326053418858816764943426427427089986485743310650065067011535822409653448132313192570846426280685697607944588597135059852944965641090758917226496, 40221844468177069338976882060507973131931157225438799137161181399584758536143566982145553972928187424162423612793784961290661439392525533711905432400076940980730878980127806512799786669838325589409561582353951612684283725732094291381933937519936818926410218362049235614490076371993837644476793079073561282963620128082541387070858880219032207501403646625796574468536082757156323863651397819451864341769347559532354693779668630721879527965896388224792073936401100431473026581363556272059023191721885169174494151780600847508253571798702991172384078349392150528, 40212024717048816326747487332800728675772670704024555297150728645348082291810024896645210816440627009651626917986276269506765999949097962367684519102623715181299379643435782998423245372818825836269081382421637670940317804019371427336693749199928142958982754664279623309357880754199822641061452402514867148604696327272772145748487393486330301525771361680062586349853976790497154861109882483148447488770601833106423998581575820933401149400194892936993129684275655665433295437650994529277167730561956430880022718564230662428032051423842693359215814938216890368, 40221844500963287533874294795864377889451386746996275110388596264606930279959335429025928995230267994133362250256655532870934990416891600761843507499329689842288560284510909481510076803907793275276659206133846113580859675693463349247764881293186132424062040955212875709040139335465708967430437016615375395092753662461594738509140020639283073057616920380342268074766761404885502780888501837054270935597345948779433060344750451141131132979056878405173905851855091456684015106782018088686817809330411231741604543392153531252282640872024774295288431697039720448, 26604971889362090740317102716772526390824658776040196960172363606944320385884362702087841459905526691061066395879026493360758512403072858294377682181205568987337554365723321130330778676483932801266167847396866297155940230748850047161370933865884965764038616375549799005788494250629667454564865958537941877119972824635678212278332124559043967382567212097793366089439753587695716403754410896586345910966883300279355912451149868349027639981976124295421308511972244114630183836136954989690493764054361822116352749403839639135796234126058502232770301588183973888, 24502511038365729569618781422595806229081068184416124952647643957668780934328044446017878553181419169688322533038339955037665987603576267862042957098765335136177653443883142720116413140019614350262160799601774912396573532446946652915605630161508882680114447210470217714776523726002382903140801341721053085425380728108784889274552663790444456778186607843003466202916341660748314079273774625300157389040382567982462978191489273547380866662522396779932327557083884917712216965299966753639054160212912782018443987499864121723613487077226404231311693150966251519, 21240749344449772392676897868963070510081206492582888087062815211094277744112419371882433635023939800398457758531926936731421791954538214863351031465654510852222290958191582472504368576130543670811383820570444308403977039468375619409168317797506254819255154868954920646137203437829678253444166671633363203773463457545592629138921555709556038442572864258082118081538455977277340115741312671515722081188710858043806560287091962928712941863089131546050320226318670285157425962793444671141411180008497284977215226428066640236891741772570028629113549400542543871, 20258291002870807471029955552792843498413759858127102826224302215042547819645709562322644755077179348484545694392315916540558487993427019309117385683272094744925365136645588428658912965790230364036501746917213581359747302492216249870837065436680503159272281266081670471852049928042299110980530749333764259882076982028226338195672451623388156415113248172929439736448905497415351387312865204810439022420721248492115837016598401600771588002517111123449273458429737368651141038132990342272546570084403310480810752202101695045450069198335533021986487546402570239, 20120737245424796986536323869793005307770856089644098223224561902112116214754535430059713371047281853356072291670576982436799762671912924656179597619222179298004348387631448535855108091673500933075938997124450738938398354616094045594914125548139353751446475211524716485437395684607923954987423251041659668223942155074204714046848486945721104454200592118997740508269084274969208504765974195033179319147293876950392797923359619064883777015589155096060797602010740743073868610885943649815716535106491663459958327723926293461986083761024001505507410019455336447, 20110927046462902130026526467698671515481772761209198048652617042852544798579992404299181349581984100679589995351657337680111659456894097036441457429833633602033214775000514465148058828892087391031765348935631469985158134354080300279168587532083177843678149668557235928019346238121213701167359070922703894402051786537591806589036906769003523524058950931738372233997857890325399696615858357012617895681025131813872355694469878025634455466222005226667848950550401034795610454864981787196471762088242573965804111366003048397032362311310147788855620520925724671, 59831713000746001186845049183745189156980728640566351663206686760346468011063203071635210308717077923771886262730480305827437899200077790463647596458711302803529041455016535343084832492399074034621987300021780928210182060155209783562121977055190083921300877842974301752150511296176595538415990504477097628824523975107830044022285520286512550080523589417681212970479417605733036025753026512717191927724336636241265508594983728751844385964070903803665746492610977923607967815319757805149798315103955050036087789955564041323569752859607019365822033743480619008, 60328168523867180197754218775749420092227421415253748214454373556963372882915247915797039545887588170479264467607447727371010012605090286176566587162597264030132525292730560555265916952395238536823638380690396126919210391570428148845145712636264143374801919546662848336649870668052927819033878517591838415159980652157948794434433181043152854972857179190668766766875887286358740813524058592588251217950119097125284743161993223379360681176392245655751470028371377852619110093172608007564728236077383291251529463188616164036058494559280788942534809510662373376, 60332764508627540318610543010536164648556308035658764954764336976616489144816267340176301982910167821098095206332334849658095450310612052511363302571304452756286075431720822291371466655867332130775940544155504909980352243661913826303768072654533744105407598196250446702338150794667854606241226611746249058587041161892492897146715206147926748576067693294858022358896811775733897139824608110443723370752565041352553871696522413160266241369025184479018329137878874944896765836426126687735071675694447059794445581782847221360702946797455808261328343084684017664, 55941177968197557527366346037145696331429168731453591326267986322330641989360387807450534565956147459854626762229134396559489541450389247746530697809328115307900093184084905867767371457467721186828010749418053022423322668767152740792748759619573954537133616305181186570231755481043913473941656542755541630818360414107881596548262310364006514715152960312705182396352985677594731642532037008926169859426160251656203856524595717818164308613298897187013434852463801424245780932599774902480323859042952347373102992894628665847680194146099213675371869698825125888, 60165748836891080109961050762724745773104360135491751491048239944242137065317570373859650755938048129448550491392541241957163290383932843663480325918051680618636328706636160707858909230073961178428175346726752989087453620756382973989556066693127722158539653651865808562058814969839776799472024588731244315460023692438286252629698061700515116101845119292374186555028901263132687073447728874668249968641846295515160333560263088888544779565830540919895945946266046728653138082152053381323765517317081703617899368050418681366208722125644138318403136476327968767, 60028204669052648782556614100888479634695662812779250005200546287070057462694671736909265609107461511903630756831076744015797373506658644339612892400376278982070279427887970385335454914290269340973932446238123058416546396406798318820453267710403142394581231692532727619617151464503624566239911553595429742672526265069772272854045870769864593819935422421040135526155631654882917625955306301911593196845293618169802272404471190693428316836723750677487318407519398435971218665614498795055167475386207691456373349492344914402317884367977506859033996316525985792, 60322942171530910953359608568784925200505174380455114938539021722128954706665621328096153510890973898603323335436622932997962957937812695623323702742496757335718430770070650481748325947480797010507912702591244284131056123071467799006620123327126913821934204208902814755597892784340149499334040170278645029149161587556954127402794713461713337360136016854113259891693691449177463781985369002172544997842374248491909058855278487959890050002410973085905116489864597265988776276304305900115429491102335831072262246750464859489734449782656716344066215463190790143, 60156015355027598614228225728298616438771362394855602718212588215705051532097937023184952997640418455967483427266286998594760503349509194783222285684758428521376761833514681128874850638555399614513373474342901409402269078441396426411080611164358491728332143517111140708574845302785730115190022203039047221593546255711344038634817175216292158312206117390305787856867495238830879825789052161888843666391053833792834872099266227532898197377159978426856963290256971005892467493913788472646577847384175315368140143097186962323494074943590163587139127649918517248, 60332685243001971606181628624374626587072378566861766828526720106424392242153530174083397506387914449667944067723151612522758553416476239832652097522164523243332965113458079631012735097332396167929034424279228775566682388912991895691915719761712713896009098438881355653054853189492419106377037019127132141886276423869403985770847373692952824828777977938779306789161649087675644464698514151972554231570041404410599498253722233656307980448902701363923947463546021321644799875252062914980849154082279854181347877623798213152022244644355591132440161656745492479, 60165744081892594490493437612153769149248567649727535964124189614970772086486956242673902681848798738299314917997799885187861064915942130820383216111948828014694495704369979694353751470722605032368611630582912702013445261700745670666558599524199252398957302702369560606747117103649443752344262694314806977753017407704174621018479856095010619041682393105943535791291727799285869530325727343847655960017655460791972995329453938674650046089194582498030117269484286187024962278909027499960504590310248152518339464707821644327106834264308496576170236262546931712, 60332766715098870586426214142613807668884256640424733757187063566418243103939053980354979843644831920012594873310558370686346095065062131415229307284362669445986364855233715136240883527946604292117969916228036751908746425915656396752183269417928129133152264796590416312300630835115415723042860707970328159548695640413186310844996272990951945029443343410400927129008642911864463568311954808034303361409708522547981817252424263553805453286235247162143742135779045848790563246277785750286167184174456106525302772371086776213363206773351111860060842542646689791, 40388862421395337258830770476768926749100432401449722249160885558137950388649829612716987923374626677739477396237733590187599799304296517961169641650368695822724179301263773925662039818377014437961820506176768066259751131054031315989901558885794651091466413581844464300715048841705930720415525138434070127781401062364292368887756175905540916247287050218628615596033291939540165969816784799478196241686011070821356150539885573493485817449942562610501814777224100279369048435224112045021117219057706017061638203124558834371497304203332669198214216437337161728, 53838717117237777911139318927331995868159798758542554159438638963002128670851562737932181561627913947486034574297750921635649762593458198253721705586133909628412781027995782523626880721710872155836128775680177698473882415039822701144323295183006238888074330624166501948781347090966778721866248535525128860428989796261764057650676414001181367658531337976300612021818699986089127491832400351579331181830627893487392229244953977761006036592065830147842479547155681818694342570652337046960288794003706111248573717960369384557092524786075909066474549862241140735, 59202939662150096258779523775141451748903251041999863032548187358852171312623506068137589386509500838148643211644850478264986483041992841684748356301684967763528044435527521181453290822064261286290912802506599687225845606320297128896525911251384949832857792130761380308432637903766767922986947822429707533775499163351849640790086982850669296598525685816011860029719997596507503779845498576649955011608800335722941581409011883181320734710952822897213467832809255648167100443995847365509371378049570648387711240936142383455997017139564382670131302049882570752, 60165748836854498555489756578361726074630139516778716650352867654295110932270077187308040853542174120444398816483238178557910544441367302723954593058805652446963739940885105641785034429366491758416050272669536928277527176181809619392216227425319354723674770167800911892497252835289627000123367979144768294154802213757510468523504497294740752554086137373988857043039775027690888899666729260728900124310877921387079026580244234144056278267609880443577920296685807137286609573262503000792360978514878899644519881080702445244613644436835344925841847875694231551, 58770657991897420480896857468044024517014928234359307584578919774028490198862770916465633667088181349661296329569120152290147287133054287721340144945569637073740874154660997128146246374328113264323908525264976637257799933311546364086600975370601241652559943752171781401742966814234119134730515043626379459697956930043246728696565747957894751361004182880086761431098134758542534074500068648440528930404863346869795430975470320518284626688569314125268035883892018261510380185342870942511273330395583437965911569859514498530048396754292310522921334974535696384, 60146099670025662873642164795865548011782357130493078558188250316120103293759304980108215818622929462081431950818643687909037234307837494383334350107601456237693245581885514890863665927212745698781462011750763518297387064785379433596250090323188467248089978957048314139228666925177340938140021667571899056202799765343498789960259997338601163785363047938897343224945977995070786769146434085307881413390001356786127633981471684505532589068818910804270171103978626424797295108030914456427779503510360552989975772507415223795092322059779130819072434956488671232, 60329549431620329914504074301595590486199851686274756025359963764994605709579875474066251331707676591494662809620773420768519330884520733017445519942689534721104432221025213873242811634772839433146267808151206503339249372329631030817337277773524978253464155152461028672682525633189337363346673206460999092440645262312610230844239476912106590365056307671655047814382310890144627618345236597965641878133116588657460136564838902434906942576909654062541234368958248346219463522960052602967459908093905731703200422584626515748367801669264724756725169818074873856, 60332765183209695546510949756800914362421627413377744797777049744751895607114373945138707114024830862157056371335475463578357004190469747835640093497686952484659210264051768226659729101957171864368368696248274275428953421081859278549074090674733426731291486094977481752324690351602909703509478807271853671939662574128959649947410737439013037322902699900938762047261475210545527626084933506925931229592402471657433780665135105943826144256765113557194536044885747112160408867429020937933392817022470875868387362356743347551738247631833266380398145915334950912, 60165278944647293845120903805098172350040864389537446412609219141715087099010470344842586561737886265437315836439645568179992652427914949723122205561047870001421224842124665354648271143279474941130468500021293865716269773829465545212440631778829020355726272752283938457529392886000647572565023884362657918389331183686131003217632090224221650523916147243918792765180109998742103540484094409999686479747964715182422211551112040612565034395897190233622083632920791538036828544445448184442086781239643303809699541866163739846024499209089563513476177130703290368, 60332765205067174343109224913705184200768447094416062113261992988100010102991552909725623795559551242137682129644055844631872704873380459202265476897188785059030997800307170205799922524670150321613100445434870609360004054389438650459628053190232969063059367823753241815358065660584157252145241432299729746692418263714995217572931497719180281027044882403969224451415260975698313570909669518660868958811068064488819358379159161442944247678543983190989819192227145895429513792719431307001727636061937084188424881993966628760597209068498022907931435864002920448, 60165748607323535025354396792594627998132867401841608707239434381679639125774078169231708270630704623894714598061166879946556127813880677669743767719601889287305529235890093561257597390349615892337273100667363376394050693021296198383394741561717884663963349402606758728475640490180275127462125149458729079031512549644405583056843392059745990007408105381914151846616463256224520011293832012811131451536790453235566378392923912834062415961218677888733364929679638002837096926691522811717632968391362443648185892835225586715364100292969651652710701142756032512, 60329597378240690464187399763346437431494834939997171534174520808339103065330891971754098799864113130501553747686651894859439467831305498256175144378778512120566454899501577914281915899023587375208020434954748705706808262697601285704519210675033588371786840621065647947036946616066465274727038001396637530524235785159694224983965472073449787077718077739806673004986512718259484877256143867709438286719436722671936091648642234877182855887883779637833726651548708832815026085688655411163278771661970565433322897427766320819638669690184415655785930192291102720, 58868903826005017335663522196161895132779619547074463204706634174956502258369138765913148939288530632471978982982789542135261091858137788484915626842344589948420757183907895816679214084389374142484724755801627626348574045719123938469091821613447311595619016321869873498524334230245399645298589991904249628152747693424194319365496760653905407432295927672330180184997631051644787438593066092798559434878152459858725142556781563832829585817352544904693816416636748304165880612355842033235869493161759833609298309930023153159069576044166223526345722468488970239, 60330316602622754299509445070459144914997817873618787463070581217192977605652718818200398914582294387950890969002078966410998865661755290882009385933265484794056393998995286323509655747755093924446048103229491426424769374087189685488708022280298616746504750976621604046804104496138271300394543865944367322268493670060476951485369175513772876778840387934719974732435141830874574556250415267173039774070707962422392736244892355482555849689391072363481040641091337142109214863252972230459256612579439567221123558714131793712568973439310984806951175514253950976, 60332765558006011882155515648119235080048976437776205142213846397008141745205816759657962110951990114193041654600011520622365558745719443746536102902868585356167409766486447686543999750335114598595814949455425303530341309873163805594397309005361980639455222081876309745309538432217757836643714748231024088474153649700051546361256677941864075600373379122359017380747018401964554233117289671328114501073303444634774259918925909390802686263794109732798235943158066428506973268686535272219416976756121908786029224145583467924926118841801087561029934268968599552, 60332765706088144381954373949622974503694040988141240277080876102569928321458235920574847009449978562999021687458812160797481134251029166946702717130790624286806733526757355153589193014171326807678114733066039462112588947746103215626066665093633356972503565576578028130513058517165188927652195260553772792405793869690464898240935401982227259724837905937869162672821536857761169303662112057107240740198254659823164268317527747111813603782263039168942873799781555797834152691843125116327042593025277191206587151341636639093396609364450271542131900523567120384, 60330623469187330019052625322980977823111129289162051035247139242731614485097698190963240847459266254524968152307587402025502833255858958863643142795345250605273222669480350986707878397433030836357281503588559143000669857146630746570796388839028026913503838406228021384462316894019336712968478265676795151517476822921600233055961402793662160244012341777829106454433272509856677854691576256751178519132032756207585475611509352289097351179303936263776723946537965753339400637509010939829200730199631316524865950299590515017867740074658153442159858670102380544, 60126450503196827191794573013369369948934574744207440466023632977945095655248532772908390783703684803718465085154049197260163924174307686042714107156397260028422751222885924139942297425058999639146873750831990108317246953388949247800283953221057579772505187746295716385960081015065054876156675355999029810919237913804898053890465943001788054029380933063336499780252174809231531721452722074636273931385740226895139612239607133199072577989344725330775386582751036716253929503380598942230744817635834051305788912706691905296018591449974426753298029090476916735, 59713817999809568650230792673131140478368254941565557950914355021243448313046063014987870001597483982598236743652216425333450784341464481359451871610732153719578664066770045903630496280184067096826582808566356529139267836351202023383664993710213126502657014062523611902100557970053028965864569244626358222417730763314537778398329592170144890085421699283312044563402196806921972354085229656699685353490196025828933593301406465825492734749886894773091204723401253954148061601126282420174002012024431915380811596712138414412630911833247117680027245836400328704, 60332157812984674958156781894496051905943871980788821104741616354532638796570551020260421230606328288640856541626048599873846453996039580629531784879552531163133995747222194124861431858063541399550970722548715968858105644815842431183190001975185308207964320773729108941222019205925708570132257021675106385504361971119786800386171456488590038326825995429601414598243298251704570096867133278202859329652494201638328619589720293158529206354056428769139934684109272093468168172085966632655374157686030337167130973014728297611193928543004843933835279614320050176, 60332766457473273222336920766047581164185549353876868160027711614486701116968287690642242220702123508274424324543734381448882794547240064805255646044209270441779982053428412310977599545593213856727135868283928498001760509482806644986365225877500469097210328269555620924999299264403389176988704579503688399805964353535101817116577939479524641621206824117359870256618624081590831741653873866371878327062507790305248878383363237643829523434337499045872910811570298858950175893383216596223486097090766944806912245299433291613473312103678727288191050413403799552, 60162660973647933478525530552761874104206972185218102085553990678958432409965899413422162998843018183954454680092118655362833161415232051077321286433375838620282252271348444233193894261125133316210351930776739442839526944385786579791762887220495845181210060422743312642845736974217987847665034085370231395222873904432581480329232858958764255150182794089457720584683108775461329149303942709518060084885868700226380284497908854642271936103279400200062486139132753578775054561690862152716506600370323642551404148390483865491459531412983420587810851285001830399, 60332766483373013788013203295065527683933747402705535372351292896981203314593463769182053116980921883213810160330303268119826921883643049989474510390397215985972828205175399091280958446481563225311688300792899551429683268280741699902971427485824612981547834987502462974585290425505854891522796526817054526877012099521567393482885384296860890227956054597938225707900432151428777262885527584042733410387721580639342583856523303264036368772754480161311252668380981753891813666119012130207107859503543885237072638050894354906035455140795331755077868216104517632, 60165747328377518377202770184881439791668706266074025735981119398725488585841036545122105657281538825245932256462115846971678856808721120440834409189587965356093395430378401019483752456157488138426496449308053370150658699074959443486604180079479810635339421267721845851921078373112683208417413827430127593728637166444100147844049985306495628898844233281998651691264863208711338739344027704407741627137832923905881232229723751310535855056607057954998784007578166114243778897695915213249637434678113908962551238209395610371077108662301507112335676070812450815, 60332215348599873627535124789329890954029866316838406149060734197022800426044332138521349070831186054411760593121375198189675904849091430460275738469645050497435124069634335379443483768797214149915948208198022064409838312086246545671749768046720333436167591979470582044393265175703230719959871572877787348572411517019510488569525183163337430543798730988321246286617085069757541688462349325169539308759228724448816098016009401145041514370100446707980176699389110761945781912847214667626243642259648493054631392334543944975354891927919722888222663318150578176, 60332766717494962404295983218391597918945707166128515822733948557948454818549857699485428450574579509784529579869909023337400954303105062954164809564977514690540929011927821964079682974285851302912162266975688734958928545550211122877942741459376196116802133002841148168582950638861477169797074016655392398705692289229730795664195619933798730740943448772657823007622990974822635081928725031914869756830332167107094732419577663333376773514374214611745840969516693519326877759103924626271283375522668135710212944435522037534166113907057832226690696564267024384, 60332694830350639774668407761121732258523461807102368532739527857953880528739101399834032270642005271245131810233961883781294299907293982146008448010096797452905576298596378871231316711979197075686630950550269932304166159959624798413000785880362594436969927393097859351601382128017656625680170761793748853709440039338158155892887767612034801228164067424985876594568674881990800343109342104357315654496280262226492045134202962139927218470848389114402459075324630314223663177120282000868412386227399077641616705954297784269348574738447321534364643136817332224, 53838717115683061846109316091903658683005422463238573429885316640253518016333102309488760709803268564809588390652370727167408060034422708323878059068177712332327758483575942215487201691643421805320813128248495114052008520620455130757380126301150622906316782551408393492414956378612464042674583411569171147998877466876983285058066150717654827311374781061859114696000229868902527654752816618527055276405032432909427564722209358483665254195377388665267692892711422888376123792660570391218572789727952079593664470454556071977863062855756657927851314988479152128, 60332766754167970761768403042318845639351877425945943619844669229842153198661777217474355602438273536446583676446230081088278761725059854828712000959120756792311166677360525703139170683523944865067549009334789696910189231559999106711131607437264549568847825777900059404048990383219135190729880764087100791910106647070736078584002418562865947165048114813307259928399844915518313591864788382147966114222319207799084760291521031945980334519255808498564639521081331870333365486471107753591229453120682246737745407739019099754734292530377628258722879433407987711, 55941177966368479803801636818994711407718137795801849291499371824979335336985728479870039446162447009647043016763981226596852244322112200770244054847026706724270654896532152564073631422094250186221757046557249981927000440038485010925756796229155582793889442101936353092153648760768885658260315003594868397207447097526920453543323558829549029846324073933760715117359947772412610011817536143202788617246414073090727566077321029429843871035493427884241716516710930299230453273636631332706282088811932045925626997363943988094998122819391955443510612848692690944, 60332766754478913974774403609404513076382752685006739765755333694391875329565469303163039772803202612981872913175306119981927102236866952814680730262711996251528171186244493764767106489537434935170612138821126213794564010443872620788520241213635672765199335392451681095322268525689998126568213788878292334396129112947692233102524471219571255234479426196195559393563538938955633559280705128758421295307438299914677693196069955801448490998593496795079596851970183656397002876332035048154959757878151320503691642733606701049781979615574428744522190010412171264, 59202939659955202990501872713360269840450013919217772590825849962030603329773914875040995242757060297899542717086666674309821726488060385313204384746923277463172718490464217217020802779616096085563408359073636038630258931845895853056135555182882903740964783086867580134738909839266558964128126470962473116227105286573335608894637199391573004343716428995623863805035098607538186362791968600576153733360900861965814996200431244201545512503863258451225533732417360687717863510408053934505040063502174883095815094861426820677918809650874295838279474456278597632, 60332766754808147965016051268671690362650738253424053332013684303915110526992907982127528894366068694019237987359033690575201815719956821270412325995926249796581470078003989359431979695904659715279737805336070761083902011615032812164578794623910979678983286749035751121376327735365029470397036991598377497028388194464469337886841938738435699072700814719253758827266273787301031171838734625169491487044623220978246680977357051648414774329656931461977786967028967900464383642067134528853844763392323980374732306307921349953583038088748463951951472153249972224, 60185398001396987082881461838169172982839133233499677199056716870780985255312525235032246988719293216047886000316391206753487233164550802344216532307133087926697436440443754763089227887303399067292821405012306537637264501667405142854442410289427277520204343624497467798168205345022675046663086058795369909021717144792044772844420692011547368105250466529502292386081842900589592752654570443776824212238396754407685307895388515593250914976492181095952334619031800169196104944699347039427800532259930606078602890975976262750129042094120116506753769256291139584, 60332766754945328794283404460033014231929065573597933984621330391216458525921007431696066028350596227784806768268920178322399613004577599793633824218098855440353677949570445857209010198557670040325206833050630989121126178769682891904603191878192357559726599814279113632232185739396292530325713326065079648125162811763126464880307550204629217338626393270528008591309079974111613510404580248674104066935116938088067092552893341584650725717600029239852032848303461335492427132436295752799948904558662231888348984419336853072814478219737138890604239207377403904, 40221844505636581117582126848240144369533070787586476009222406305339518776776590010994094026303172644413738719920121882125473284579639455786255880268009788773461775109208194172447582594287011681825637416943197882048962970095209399057929347755705072228050906044503425245529702006130737209000677477447695342456208958435847531419868517920942261983481629693751710036491692168899341114698309411111406157200165244987315081351353394968902543594985076038089882207272834476640511300007273947963964748727656701623321923972055492440606118040109637003956419753385394175, 60322951761175071664920097774311516951213601444938652896386440667834332841981390009960309650486158785191028678506200432559608512324618131891919790148117299317745987006087655118102551306521304024026357625952593256691424291172578702710780103500751850900666471788191584469132445656988522221443691243021411069325020465823237555882160051614504230586897957955096237602989369298815635390820837053132497773650217316816355343772744227045149899558452799347202990457117185190250657795903348386835066022951576269904968139640282730230902675151110409793737441430969778176, 60332761960136966521429895176405850743502684773373553070958385527093904258155933035720841671951456537867510974825120077316296615539636959511657930337505845013717120618718589188809600569302717566070531274141412525644664511434592448026525641516808026808434797331159065026550495103475232475263755423140366843146910834359850463339971631791221811517039599142355605877260595683459444198970952891153059197116486061952875786001633968084399221107819949216595939108577524898528915951924310249454310795969825359399122355998205975295856396600824263510389230929499389952, 60332766752613254696738400206890508454197501130641962890291346907093542544143316789030934750613628153770137492800849886620037059166024364898868354441164559496226144132940685394999491653456494514552233361903107112488315337140631536324188438555408933587090277705141950947682599670864820511538215640131143079479994317685955305991392155279339406817891557898865762602581374798331713754785204649095690208796723747221120095768776412668639552122567367015989852866637072940015146708479341097849513448844928215082836160233205787175504830600058377120099644559645999104, 46548876222916654970078648473081991335962569525527538050719729976266206789786477169385870802680980492231914727273875964420464919346174632744282581356341482126426126609748874945136983406753022081131069808527881227618556084036323292400740046766758718161656913043492560421000826415121071366472676690651174802500293727944467545837332352573672052416104074434735234076850301828494183355627734533232407488879005624783060868183342179438067079962565027517367334779094088285254530206004811972157463463540206755078409396802437572533965499106826641508989723738665648128, 59369957580245499191882083429858117368511454676158209721903571632016897172905372960844565799117407196614570122794195360954382144848023831371868304068383924278377056039931743280136500941343873245701584997144845755670685414479992070733580355612733998598267732212747694131862766074674475555186915713832242292782418915267420874713338889476097545325263460997593486570124062749155247801868877752045312706896055809660923661100845533619789713873874408286083388580469392960873885675825313392205097318078242698766886210378596705981049941886829846218723092762007175168, 55941177968234139081837640221508716029903389350166626166963358612277668122407880994002144468352021468858778437138437459958742287392954788686056430668574143479572681949835960933841246258175190606840135823475269083233249113341726095390088598887382321971998499789246083239793317615594063273290313152342017652123581892788657380654455874769780878262911942231090511908342111913036529816313036622865519703757128625784285163504614572562652809911519557663331460502044041015612309441489325283011728397845155151346482479864344901969275271834908007067933158299458863104, 41184653678004336622438443625272535455219117242070229177610181580416164148014533839180462977799393601569306089926776407791128198897639989313255930640790423991310863202217136287310573306399632950676285781701459238866592892755848864648537430698380007216873451536897682061349535602321082165351977403746596129153784360854381962697921783724184123476109726595023986068949004218075807067614636308161783659100833182547511516019284274017752381843678034767996346493440514455781772332661301653608380879494342217939271873826664573635061006753338167905332971551024218111, 54005735035333180844241878582048661487768002392700900848794023236166854531133429630639157974235820305951961485447095804325045424399489187940841653352832866143261792632400004622310090840990484115246800970318423766918722223199517642981377739544355287653484270706152815772211475261874486354066216426927663619435909548177335291573928320626609616385269113157882238562222765138736871513855779526974688877117883367425374308936787628199475015754987415536712400294815819131401127802481803073656014734032378161627748687402823707082145449533341372615066340574365745151, 60185398003729061180426466091311678760570697676455648293386700354903901237090215877697378266456261290062555275784461498455849787003104037238982002084067383870824970257073515225298746432404574593065794876159830414270075343296456498434857163612210701492840665733634630482717791413554147065450583744729306477666885638869215931733336086936837178625985301901164538374809548076369492508273946043355238070376789945274632304679505444509262088571524843319814514600698188564673385368656301694378235987973664622884115715162107328647438689713798878277258363904022544384, 40231659494738117357546513254631252632476128452994685553710407524232434230529889499080636610894189687852659299383038161558632684339671761280998258176716999486355324823712582103875770046032592969077024047489035853611802368862389207766255449579102685012480279416808516955835074684674521378310081644141267378929455162311438885073736372944947843751542874980816514055221232286408500311757773220046030981545262027288138822844084108678506490851135544890418756439083850716426752115970638729339838704922385911860331254275027568791046534905015172975984628853888778240, 60332761962473613313283811202593733983543526793668653520375290547460198506564560326704924187487908863007699209656853251943565762621010887023864116721845894479303728031067231534278353464492326769345020379546088409878716158635465472931607874748067496710429229875804339794795276438807746596048875653556526816828638482346976859795335880432051405979971953799060326858123061065466363365875856678181626807917895710056816796504935439998284926415784048033053927286286396408507164048536938179092884265668448094339981046288156955890018135184866694864723224957672226815, 40221849295776222501036715852536918840187045124559785379138462664972862814355346473320104589428891935176177003064118516801944581124652933661260117987328453790384191211081648033168720783251179427032850399300216584658562148600375462450509911563046509104711953873841036398417025238187811124490017464022311605107564793774825977615924792768230262821401233793557145780950005901764691503607657382025469558078993282151618380615194367639257169301768395021025807787623511008148493959949676866720593931904136822366177037917104323726092813455301319259332839355359166464, 60322951763511718456774013800499400191254443465233753345803345688200627090390017300944392166022611110331216913337933607186877659405992059404125976532457348783332594418436297463571304201710913227300846731357269140925475938373451727615862336732011320802660904332836859237377226992321036342228811473437571043006748113810363952337524300255333825049830312611800958583851834680822554557725740840161065384451626964920296354276045698959035604866416898163660978634826056700228905892515976316473639492650199004845826829930233710825064413735152841148071435459142615039, 80443689005506994711626507886259308767067116550530835253836755407779043331942066491790677187456704619548069682261348395943732489962385520979768118597364386987031746016906333555000649727059156034240060035617714178933270114123293779710166530923116227535524552913277512951418172576147383798999326362811676933811324836418140491547732500546216972855891440948942454991050764285527204598345574447578930206336577914125178862810998069618020597183428608812865629204974461567600859698307503475427200365205055856614254482790851401086904905547455169016952927333652627456, 80441545722666374905481439952158093311568274608459480849918504382569533401656338878548741722636326864369327140316934925737242199133268769976954632699481528842840244805462880203891033282355203076239109362218623182404447747322466663514211909491669199819776249359401930101182883949835289056125274682081924850528379042128055827117755023649632070797112626702393641826758219522750416688028393277817076926262366038133153871675122002861233146854966901579920494481143190034366528712047559908746172138994469136163182180691143594771899206497233521631656509772474089472, 80443687959567189268383188578800089992151186307438670091752241242407847238016876608160347884627039172843380675468159684509220500128438978060014207034926902524373755662739884370772347899093499047559942591696103501516366837921939132569482185746274529878775976529751936847233625572981141270808991676958902491416696088896920492302729022838197170364120257473382654054540232742015144791770089849210161078604215300688207065089009513236958782151521850620246428833230227355992702336683280721443150126614671621422439349371496661977484942215961952388333069846272016384, 76052100219884106244701745632534846594649503733812313946866109254764280386591862354007150223735381628495553679682631813707844356142087552823081277610409013133510265798265736847330661107723891846115709979244530082140704774788894282466512156149605123135026736539175158478435777950993174817398091775857785336510822548013017948136708009409837212023186579749614006436156725306482740790209739434906938976956506424225972198928640534090161229055030046274147407516826022498943441043186648292174424037359672134687714096705397157892497461562941609892744371162065141760, 80139126920739197499892013696277629897915997815137972625798669219503695859926146283465881266886695680544557674284574161164152188198356949416163472201457176807680452042068801364898744564546440000261631676064600118133928502428539860494216664240434310992474351926526699527821173934452885909696346786697673448364988398974908624442491190782957913111383738112597085692932845011691182199001197187220541280163322849855113682967034163146567907605966232736248755331675252404567398984972504252845250365939393050927075825954839290438059530314920032911940184274737561600, 80266937606677565777092331139324747003517476778501290498115338858191663796281918383189958753023778615604258669810481352343862572098641958920247132626593298175314345681944457042364265488104100853788947630112162408309724739888564613487504168426581292891360380267040215947217305638326654642665477080283503686993535158336838489691672044537804583996477515935925855950199404346542497028411368317231360831341640937152926977715604189716713555475017474440229015489109324161904267909489193871789507485947992833558980377958055364324843470039458273544774521902157791232, 80276666333542561653357543023179899713994682033373223744026940257457384350670937602678908437232158897936090160541994238936963133665074894957408063053783697668632079552799755607843166320271306271644185786352173700920900923147913857742982156786422053561985539452298635845389577439190368279819717571559263443153006310329669072075334725416523044812135858262512559894017385778357723387719204270227195056243869923091539501653661016411474786880647924646561953967180086620168184264786039535302570353668622281286715667206996989458513095789112919190510148735119392768, 80139126920739197499892013696277629897915997815137972625798669219503695859926146283465881266886695680544557674284574161164152188198356949416163472201457176807680452042068801364898744564546440000261631676064600118133928502428539860494216664240434310992474351926526699527821173934452885909696379031236927334183247208776234095426775788398072422395448739416017433510599443116617225894320835805093336753515263611993031942998426913133406354111535581772670564305793070724353429173585846330728060174636526009318586225649831258601055799815105616885097243682789130240, 80443540367206831508447074419349899369189389581870499874714439636380653291960243837504627613797759918948047339871583830289034046857460646733674365128336148323504685649833169455651853334835619797596712996119175072968932151657887127384564134527225598518925008230902612068688177151567511023683973756194665215554333085969153879827828746510191526705306957681680268007281567267887150160924038151697181669999920015373138263927856886000208463985621352480669496126070925463956431916718248360736924925853240737465152983883827294131687075861263138961568995408464576512, 80443688933971764943010730364374288400728696657191204274036242416369440157569140190117513052325080011929469397119207918704987799275470213737197512341756297281284414590718151847538476943602705200529477716731707265122107748545098864612110842723853708657244899824372075623783418740644740148192240482908728541879921069078404002021864974641836981117899745744463678034862098070035534447542609977373623546107120846216578513549737490657811330842448118777769473627331986582298627116279312729352480223577301721012215608964871375580832742527485023797809965272576032768, 80296320255379028343290571502337809325316812060101336073289450997390513501274197237702384021839621449699330518328655852204951855752236801376006849025902253524762554105503291138788161281953275832341369031929091413177531004743624685511280720874433502655868902483563705721360251748953258609558362368245074162054126294093576499215588221576893512386259939419688032902624161469815703482170648855396657343576167743716319340103531406036770507715035331930630461615480170048004516970353624703540931627488181606225347332003159584570660879441832481102069576766628823040, 80424054224228128648331740123807476897580760590344161254043670577842752087936932958978529720408004807814654200389223407840190109957568017375491842709754588336603028197307256091049160234424952062742344478685990029287753175400265579416633102390245630935910336286880633604212694206854634993616999702639903749787630182064612262560132975356131658074664051755462336129506598870433904770303012351093940697287796723177364126383837476293002041031701372211589016552515667888850122512596603076887723443883739889813905962510347820533643733792548590662063252861330915328, 80433859630713735329533032495417152979175027561510651609282654057102685218124092231428968663211130944588509978732413243293137769546199439608019558795484419550065138295716093955566318413052588656304816039113114711397342569956240236434715843367700900065023181455865228240498639085951757211162603665768083287276437067275120327366524032044731643703953734186211547678457046140205444022638876431171640764687547276139339811950531090898907201557036917082518766138811980983221597915169263847414334495238604652442571670720802330721584620610878297795009277910621093888, 80443688964462490594834433030951207078991582354505743993629046087215722052654711180884366699286066516889890434023311261982151542403848586831895850523320778370387150844222549420113123333278466780635726943421293950195799301451989921494866872442127965617125283792463449703345457769993476268339367090374393325656359340659928095102821549861116307690958338407686925589443153191800968899444563894998846303100857702492661993084178726144048015964027439475055591129319470081653741035016454361583730118721430892543049504934045780414718571885629207279878460734309400576, 80433874012825038827784203185337647515959715828584340676289191310320945106165371369965315405869518944827803921050394786308710581073750896028944637089952168971683570854517431031591966156070005263301931781721854255598879952619746889787203660762974652063694708538120659707774905992387633765551469866537178753712261121047598123364412186254560564347172595473619732130803982692261846364717539865173917046849595115258042379196770188572658318701963287958018937471899166673581789397600671395997761662466093253246199756481334986154124864879144012618548654293576056832, 80443607492365591614589847512712025997179704280942777064968702627221871190869187374612784362029149046545239628435904503818564000755262695249318640761122632167733751102446913914884974902664258656446791451472485973853735264449325420434599322785912550379982117434754389044099680124370479651673543401531197307993940124116145770028672650563117187490292972936065305249596159367612149795831123238937097173261190584355279674085476696246550543126694893676835796457086445554507977663990731526278412088629254640199094610186757217353377609756633686552257779848408203264, 80443689006549569014058392140605370173582404183852328213654865671269288123795622308511559405739113876166392417176485702822435749325503437756251505085876189879700525840811402938106081547222034504585624646248371912016173784498634385734351950055654699429173732209127068033922693406784983054457266504758613282146811927887934656698071147689287711676925837938626753197776091305287630371446001186213985813504330164159813990785073873133413827731796151924709897902660611673814232123135318504877341793326987395747552661352351294820593844943847487349904452093195845631, 80443684211786933684294000587431981308248799157019240850861136169580516522339914395725847427334816697504286217369314431065398684288769723648682777279340714667654704467148365102299015418851418805346105429910673524552120172881760635102949198779030827971463034081088140265192955438874344019371534046656134527534151489584211030822223766431278145277314236660879100405075209076905655172867655703194478470315863860394562821425659929611907640251330437827411886123359506381860047553621633258617006435484342342740353972839258231219078586328857866335200443792105668608, 60499784673045304421694875887795057313846546785095410029063636200624562652833810972721993678757986837376252638781927943936701868053429282098194488592203565476661763149693549839151454667925715677237394661946029065167206792501199503066325116148017452254494650331773539539357509177105042264523303761949837812168641717588652936370008310545597250007561687737152110123847905332986376943713487611519615514885388869263043185963911535020994236593453051221317761792006081762700180036921435054183812858572223000402869819965611090294719493931366272023025429299943440384, 80443689005817937924632508453344976204097991809591631399747419872328765462845758577479361357821633696083358918990424434837380830474192618965736847900955626446248750525790301616628585533072646104343123165104050695817644893007167293787555164699487350731876062527829134642691450718618246734837659387602868476297347302295096646066254553202922280925322752331830754456214458308964524565761491194189385387421697006240771795715546993473488753662766297109380586535863313353664465259481300543645832725501934542961076326531678753696933452074544487791913920520739880960, 80443689006019136474224626467341584545706205212513323023571967467037409194606971103513215820998940745606193130991591283533270933158303094133128378626808781390447988737421104480034896936963727914409811072418739030272240338167320744072924280672433371623632921690186066325280042457864099222733051344820698297905950074333127098990004116686672774382013600873699654110143907382953378662324731441996150504594421124668508399359666885379968149031749507183596147161732570391705674222784324897084693728888492585407016773730605730257471947137153238678995421547347312640, 80443689006458115127880156679697820927396852637069741111916434946401722791176889342132534649749428853656013229903228044324303884469089585407437172937761119450519053926433765272921394545453360954555311961105331759991357673062200999241002351886133780842011523498964826360018788070764141014504815615114145181415628849688829905369094073378492032832975452237777253355080887180747242145735437437210910760244001019419933716401383013175923193473167420072793733981810949383795483415077327311671442458442959567182197493955322575707959629852495520434797534737764188160, 60332766753857027548762402475233178202321002166885147473934004765292431067758085131785671432073344459911294439717154042194630421213252756842743271655529517333094162168476557641511234877510454794964485879848453180025814452676125592633742973660893426372496316163348437712775712240748272254891547739295909249424084181193779924065480365906160639095616803430418960463236150892080993624448871635537510933137200115683491827386972108090512178039918120202049682190192480084269728096610180466264504725690538873273022865949799145163682715819421566192141714471046348800, 60165748834568151401033870055672994919991350847214039106892099532605977616801753027832421953800048557684919134651796716104613923031020994003596289355928891717426942081444164012167859385149653007658233144093533127657124390270974957058476273187296390044619552413744870044899619434768576001312095738033065775875225258779891685299077639524848781455326494852751360975659671914181183256902635535652023792802649302890072166987972735206790421801891584145673822275444249886818655760303848602927228273547336702321034996802609193522746819821079837520848253204750663680, 60332766754899601851194286729579239608836289800206640433752115028782675859611640948506553650355753716529617174632291349073333680576370673619226658144041320225762941992381627024616666697673333265310050490479110913108718123051466198657928392793431898266145495459197992795280233071385871510349487881242845597759571272663574089215819013049231377916651200420103258669961477911841419397549298374172566540304952365718126955361047911605905408588285663313893950887878630190483100521437995495714646153812470412406321044511299038897371655215813884525093239230589566975, 60332766754167970761768403042318845639351877425945943619844669229842153198661777217474355602438273536446583676446230081088278761725059854828712000959120756792311166677360525703139170683523944865067549009334789696910189231559999106711131607437264549568847825777900059404048990383219135190729880764087100791910106647070736078584002418562865947165048114813307259928399844915518313591864788382147966114222319207799084760291521031945980334519255808498564639521081331870333333657783977534483137085987417559619844709690626497773711262346510884967102707658133602304, 80276671088413011832175626528480307393190702353641817328517187571914157863835325580934021852935849257570794871754174873808880748334086214512165107852525451671719851874937243890089762277146519447661311743295757775160166726192544419975290186518021237299540798207567745457235807834667896504278695713016067877810859790782766284676779557624001407470410389191662851728159184296596711647852868323767244344249926575088885787620579335714074063152491637202477703390618126330599024295588965043094255227609249450954162759718377012224047217037803527177511293660960915456, 73949639368887745074003424338358126432905913142188241939341389605488740935035544097937187317011274107122809816841945275384751831342590962390746552527968779282350364876425558437116295571259573395111702931449438697381338076486990888220746852445229040051102567374095577187423807426365890265974027159040896544816230451486124625132928548641237701418805975494824106549633313379535338465729103163620750455030005691929079264668979939288514455735576318758658426561937663302025474172349660056122984433518223094589805334801421640480314714514109511891285762724847419391, 60332766754369169311360521056315453980960090828867635243669216824550796930422989743508210065615580585969417888447396929784168864409170329996103531684973911736510404888991328566545482087415026675134236916649478031364784676720152556996500723410210570460604684940256991086637582122464987678625272721304930613518709419108766531507751982046616440621738963355176159582329293989507167688428028629954731231395043326226821363935640923852459729888239018572780200146950588908374542621087001887921998089373975602065785156889553474334249757409119635854184208684741033984, 60332766754808147965016051268671690362650738253424053332013684303915110526992907982127528894366068694019237987359033690575201815719956821270412325995926249796581470078003989359431979695904659715279737805336070761083902011615032812164578794623910979678983286749035751121376327735365029470397036991598377497028388194464469337886841938738435699072700814719253758827266273787301031171838734625169491487044623220978246680977357051648414774329656931461977786967028967900464351813380004302508746818928442583840965877114270319784737440124461917609986321875157909504, 80276671087772834628927978302127462669891841526163707616348172497841200535504194816280848561008054099998140560841371264321957694339189248070464782815719958667449548474293780233796953264765804597449122947294476710986453946137510714521842999331374807189405337236432053739908470482522002224611539485504791172692578243389033025373940037448431655562757689285716352829292755424813994067878922080745718971427622561909723866934743316011639623342090514239064555944670490300468006139992938267831639917337607717317175861149474762025198471479432691484282700941118930943, 79313861913800063421643629186167582313649365425645550812450938001338783576807487428142595141892860997785418454189044832014088551791125605821773203243519837417465628283957297094942705671612962525566486958275860686133301267767465315972949468513607750995886028880690455547075098239165879467094726445945475218162739818576210208272339117490725630358800323334535354557534610989953714753742201388691374284808178134164628616833037844708829153854463311508029414847591237131498232045693170374672067017564087631728942857777194639379219206867597985494942514912488849408, 60332766757286548280446232259266274934279185171232163789125156947826131040960571370999099781686532804050513962464316235874575353328772219923280727209844658427399358957637970085936997443835712921101211572712458880956418631542377586134352905017927873391079142794432500484172162341529848753108456100963463026843449613660208098902120652560998595743756267212275204564306305562345552088595012223152825430399543043429002116775379356496410962738495564648905829222054815959971642901704596957126660388242173684964553540813107748363828307768143239828767632615991672831, 80276671088504465718353861989387856639376253900424404430255618296781723196454058547313046608925534280081174059027432532307012613190500066860979440000640522100901323789314881555274449278915192997691624428438797927184982837628977806468639784687542155886703006917729987131139713170688738544231146602660535978542042868981871036005756631934797086314360774892512351570854388421137099873563432072770319397510255719828766062004270195671564697411120369054393867311467788620617741174959826009955056618029395882985751497921754701167835834164868947750653060738300510207, 80443689004263221859602505617916639018943615514287650670194097549580154808327298149035940505996988313406912735345044240369139127915157129035893201382999429150163727981370461308488906503005195753827807517672368111395770998587799723400611995817631734750118514455071026186325060006263932055645994263646910763867234972910315873473644289919395740578166195417389257130395988191777924728681907461137109481996101545662807131192802374196147971266077855626805799881419054423346278310176664107012209088359445198424067777074258043098727020328091979944910857422252277760, 100554611257742266746031320247093754507400760833585080484865462689418073724885938836621441381174048923251271723354391764080878493792566940149204691287135707387730750117352990525672061387927367993709635376302432150799548888763635640344027516470272907656390925408244934903045627062079884398802790680052040462878137192116771467535437910775365651217448546952902748512114684076031900216789885253240029820402062238902099654290645534873469075582162981275945025313194281707051779327978336679736030480739126714373519381134360137352739148912882232572866008111617409024, 100554611216112457757698538441977337643737696738151431773531796729702334316838692540889372454669426676526665676567505615731253611152981350968920697465155648024324734692652325333602538182827168019911301099190554949103254962899158108571290429704350766780153520542392524941987918105392587812447145713890161010043599995884288662585073684501172641451232975926210420117257766585247179873341266707040265576300235553308598754834566082223732361054364242283707208542428007290531824009675294338354139617026234961617880527805340107707864557346941381886443654963575914496, 100554529744015558777453952923738156561925818664588464844871453269708483455053168734617790117412509206182014870980098857567666069504395459386343487702957501821671334950876689828374389752212959895722365607241746972761190925896493607511022880048135351543010354184683464282742140459769591195781322025046964992381180779340506337510924785203173521336749677065537755786804521632418597424498986822015538377736195794110690836543733167879244270910627542620647198369038430040517482208951178139247957711728615319851461600696358487776580461646882173815527492298007904256, 100554611258199536176922497551631500738328518567498015993557616313755900387979603668516565161122474035803167659720680056571537818074636201893276352027711059533638109689241178851595496396770735743861198802017632910923629445945802572810775507317877500592201968959056143272565153742184094598565045128274380966534052583112295224180323282329344045437200475457150247725590704698733841345342703998255405086703707962601501026209099834660922246875306640535525844917442593157145331896145511287694939488377622982555017848999752520489899844977379270780020692488516796416, 100554611253571969536303783229709508881339610300299108645593021635457094557471715569737912508044411896777980783693842536566065456340095273043271145333088495817055630821732712993250334107275854112327376933779801218467934207262273216247285839940119020081794208224846714573027543739529487376971030112264295069536188826237594806934083322203082695933310958994165555685213375996990197124388178298699807391731053238763559142394342320811896153388692808828567950522309697235812176865507236448347959310199492074713228529171243175682446957642522909368680239954871189504, 100554606461095681360995278199224851170644793943030698826260060255457456271484331816427819429382240280875354265718112727262325012713707867656060721229429781334546607307510616787060443023122077163845674846018106631624283381556234127949623042901518113303138727850863828651895439172139899340696569895273518833203105342911489964282662798714965100632459000237655398959892596882117927568573926540756946035664535046589014385732146194378551992364661203830104751457145670621905394112058935356255325588536107747847740021023774440805434123011138762784974475505631756288, 100554611255913189022466611028942769583689729897933338450096848192066767072511279509040946261380348473043687977889238594118241196664289893172918048324834298804101311829800237221978321352553896993103381673441629110303226660034967910477035553079854535913146751205000101424967520341663043599753772887162678448254475628134676440955896424559452074338440832935912751658210601585224135702578610273178528755195479344104494166616828335723656390409588344237621746896201035906677409911873987116174904727873962181765299393915310299021949210056125582769722070284858556416, 80443689006092299583167214836067623942654646449939392704962712046931461460701957476616435625790688763614496480810197410331776425043434176012179844345300837733793166268923214612182646538378666754434061220533171151892093227316467453267603959208050106493362688658315859664403166726680772854695012056536272778490896536892410900053185776135309317457173909434379253984300070682585689242893182441198610547202684440460412618866619573345960656438652492665129078298412300223720647726281013670573334841224609731032287764293307881429516959184848629748054795249011130368, 80276671086218118563897975466699125484737465230859726886794850175092589880985734387837427709183408717321694377195991069853715991780153758140621136297763761371364525929873939925657274234698354246933807299862794126564580051718143144134899830449519191207647789163673945283542079770309500528787550615277522241275214161405386136355932508846361207225779960009320385078385329893253037114296112462031562889028863817563888399638541207495791088540171240492041329371466606045508829119142377605877007895695997916823010605332026610024076877079162831916942147043983360000, 80443689006549569014058392140605370173582404183852328213654865671269288123795622308511559405739113876166392417176485702822435749325503437756251505085876189879700525840811402938106081547222034504585624646248371912016173784498634385734351950055654699429173732209127068033922693406784983054457266504758613282146811927887934656698071147689287711676925837938626753197776091305287630371446001186213985813504330164159813990785073873133413827731796151924709897902660611673814200294448188278532243848863105999213786232158700264566677655249345667955209479625910517760, 80433864420848804018678709726668549987519724321144831624111788880492650989071912045436027988537365984225429302512746995044702472848392224865583079907397331045528480801870665933028222251928322724010513387212981406405700942889584630502628927266566291012326118849694727309690767051207789024654321107860476144891233748704143535996131453176479860599675819000974508430780599666843775000262696214635550412903358856066649097495187520571387295550888799472858883522980190353842595625357544027982591730439237401074214610211735019261730802196509738003677861210780336128, 60499784675331651576150762410483788468485335454660087572524404322313695968302135132197612578500112400135732320613369406389998489463775590818552792295080326206198561009134491468768629712142554427995211790522032865787609578412034165400065070386040416933549868085829581386955142577626093263334576003061540330448218672566271719594435168315489221106321330258389606191228008446496082586477581336596491846393617487760050045556183033958260093059171347519221859813247639013168133849880089452048945563539765197726354704243704342016586318547121779428019023970887008255, 60332766755000201125990345736577543779640396501667486245664388826136997725492247211523480881944407241291034280632874773421278731918425911202922423506967897697862561098197028456319822399618874170343394444136455080336015845631542923800612950779904908712023925040376458636574528941008797754297183859851760508563872658682589315677693794791106624644996624691037708496926202448835846445830918498075949098891314424931995257183107857559145106272777268351001731200813258709503689088745942559261527683274631487641068656535014496641961483152387732423774037945048104960, 60499784672995004784296846384295905228444493434364987123107499301947401719893507841213530062963660074995544085781636231762729342382401663306346605910740276740611953596785849123299876816952945224720722685117356981553557931211161140494982837154780947031555435541184306618710361242293579142549455772645380356766491024579145323139070919674659626643388975601684885210365543064489163419572677549567924235592207839656109035052881562044374387751207248702763871635538767503189885753267461522410372093841142462785496013953753361422424579963079348073685029942714171392, 80443689004313521497000535121415791104345668865018073576150234448257315741267601280544404121791315075787621288345335952543111653586184747827741084064462717886213537534278162024340484353977966206344479494501040195009419859877838085971954274810868239973057729245660259106972207941075395177619842252951368219269385665919823486704581680790333363942338907552856482043878350460275138252822717523088800761289282575269741282103832347172767820108323658145359690037886368682856572593830637638785649853090525736041441583086115771971021934296378903894251256779481546752, 80276671086218118563897975466699125484737465230859726886794850175092589880985734387837427709183408717321694377195991069853715991780153758140621136297763761371364525929873939925657274234698354246933807299862794126564580051718143144134899830449519191207647789163673945283542079770167687545419874361548833460262465914004252252781329774164905115215601132371274855503474285307627394230799338347693443066002027101331759202411998696734298840945402072756489769290226231370149787362001171612089923913061853685662266613643661449445969009549113440345659466067356942336, 80276671088504465718353861989387856639376253900424404430255618296781723196454058547313046608925534280081174059027432532307012613190500066860979440000640522100901323789314881555274449278915192997691624428438797927184982837628977806468639784687542155886703006917729987131139713170830551527598822856389224759554791116383004919580359366616253178324539602530557881145765433006762742757060206187108439220537092436060895259230812706433056945005889536789945427392708163295976782932101032003742140600663540114146495489610119861745943701694918339321935741714926927871, 80276671088047196287462684684850110408448496166511468921563464672443896533360393715417922828977109167529278122661144239816353288908430805116907779260065169954993964217426693229351014270071825247540061002723597167060902280446810874001891793839937562950891963366918778761620186490584528344468892154438195474886127477986347279360871260380818692094608846388264852357378367798435158745010613327754944131208609996129364690085815895884111526117976709794813047707219477170524156778105521175651049665927018218270486600862711287776758948405870090148803403894115794944, 100387593340154432881217967400413987204122368284070092210158368939268335460638039907318052364308894439717949301571626886056114681939632830998004286942475391754838907637744657468763864128463894236967198584208058926092438499076145993545063341949764957049731243667659062369782173506087850088338925226176303662929283524206231603488008766574853420074635412411035846098669001814583310847460134884811738670709633518270453097428296157199073116554630857665209814326249770103948872776657149019117752257543912866326983114762806957091058023892902550575464273600906788863, 80433864423135151173134596249357281142158512990709509167572557002181784304540236204911646888279491546984908984344188457497999094258738533585941383610274091775065278661311607562645397296145161474768330515788985207026103728800419292836368881504589255691381336603750769157288400451728840023465593348972178663170810703681762319220558310946371831698435461522212004498160702780353480643026789939712426744411587474563655957087459019508653152016607095770762981544221747604310549438316198425847724435406779598397699494489828270983597626812265245408671455881723903999, 80276671088504465718353861989387856639376253900424404430255618296781723196454058547313046608925534280081174059027432532307012613190500066860979440000640522100901323789314881555274449278915192997691624428438797927184982837628977806468639784687542155886703006917729987131139713170688738544231146602660535978542042868981871036005756631934797086314360774892512351570854388421137099873563432072770319397510255719828766062004270195671564697411120369054393867311467788620617709346272695783609958673565514486451985068728103670913919644470367128355958088271015182336, 60332766757236248643048202755767122848877131820501740883169020049148970108020268239490636165892206041669805409464024523700602827657744601131432844528381369691349549404730269370085419592862942468584539595883786797342769770252339223563010626024691368168139928003843267563525014406718385631134608111659005571441298920650700485671183261690060972379583555076807979650823943293848338564454202161201134151106362013822067965864349383519791113896249762130351939065587501700461348618050623425353219623511093147347179734801250019491533393799856315879427233258762403839, 80276671088554765355751891492887008724778307251154827336211755195458884129394361678821510224719861042461882612027724244480985138861527685652827322682103810836951133342222582271126027129887963450208296405267470010798631698919016169039982063680778661109642221708319220051786861105500201666204994591964993433944193561991378649236694022805734709678533487027979576484336750689634313397704242134722010676803436749435700212915300168648184546253366171572947757467935102880128035458613799541728497382760476420603125303933612430040130748133155871699993460095529779199, 96163022471991342838457028348098723390323375851370937235461013521588719313869508545907279759067166900684224858593114459947605749173289578704177785292819234933355209218583701086743510966115960835542847560728991841172240993418229402009683704259432517233866016839915442086597764966496496561268124847595893524553978594232902272263845515603871940003213145772385000177447359322630892892659260991963733516457529946367060606271120795405122819491684194144544174135856315432368157041738276135641126628976566782744210610605492827206796537049974070319405240868856135679, 100250049172398310051373942653394515387280667353461919115875262934477064657372000940108789497869024342432370835556094280763067443433131098788069752358103553504536183081936341044906628114272008594540237100348165132243865775019351386219975181319609204014218809547471998933854024803312268674431694245449199161812599114618045783483038677205375100762459890308511874503132460504045533686603993800495969269874213787423116480444368543727190472253059093825077294397508192547642840308694575296810959449625314874154630952276138270678121276522469786268862394485811707904, 100859173344101361577267111456866790260180476482994958683152243490389057984467812659941268055964577253935381589885849256727953244058196542582178717060245143034839655402361418089987520381215003798215504457344444856830690839452330484544260391302618807616063557951818753452570578550678846766646091989708477682059807437625559891339482669195188236840286484876723070775013673430416576052363034319918223462119564196993753873795891071547893719182045792283082175750311622285668475708278654794815996945519854959257685216134384288554100620757866241979249734140251078655]
def dec (l : List (List ℕ)) : List (List ℕ) := l.map (fun s => s.map (fun i => ELEM.getD i 0))
def F8 : List (List ℕ) := dec [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 7], [0, 1, 2, 3, 4, 5, 8], [1, 3, 4, 5, 9], [0, 1, 3, 4, 5, 9], [1, 2, 3, 4, 5, 9], [0, 1, 2, 3, 4, 5, 9], [0, 1, 2, 3, 4, 5, 10], [0, 1, 2, 3, 4, 5, 11], [0, 1, 2, 3, 4, 5, 12], [0, 1, 2, 3, 4, 5, 13], [0, 1, 2, 3, 4, 5, 14], [0, 1, 2, 3, 4, 5, 15], [0, 1, 2, 3, 4, 5, 16], [0, 1, 2, 3, 4, 5, 17], [0, 1, 2, 3, 4, 5, 18], [0, 1, 2, 3, 4, 5, 19], [0, 1, 2, 3, 4, 5, 20], [0, 1, 2, 3, 4, 5, 21], [0, 1, 2, 3, 4, 5, 22], [0, 1, 2, 3, 4, 5, 23], [0, 1, 2, 3, 4, 5, 24], [0, 1, 2, 3, 4, 5, 25], [0, 1, 2, 3, 4, 5, 26], [0, 1, 2, 3, 4, 5, 27], [0, 1, 2, 3, 4, 5, 28], [0, 1, 2, 3, 4, 5, 29], [0, 1, 2, 3, 4, 5, 30], [0, 1, 2, 3, 4, 5, 31], [0, 1, 2, 3, 4, 5, 32], [0, 1, 2, 3, 4, 5, 33], [0, 1, 2, 3, 4, 5, 34], [0, 1, 2, 3, 35], [0, 1, 2, 3, 4, 35], [0, 1, 2, 3, 5, 35], [0, 1, 2, 3, 4, 5, 35], [1, 2, 3, 4, 5, 36], [0, 1, 2, 3, 4, 5, 36], [0, 2, 3, 4, 5, 37], [0, 1, 2, 3, 4, 5, 37], [0, 1, 3, 4, 5, 38], [0, 1, 2, 3, 4, 5, 38], [0, 1, 2, 4, 5, 39], [0, 1, 2, 3, 4, 5, 39], [0, 1, 2, 3, 5, 40], [0, 1, 2, 3, 4, 5, 40], [0, 1, 2, 3, 4, 41], [0, 1, 2, 3, 4, 5, 41]]
def F7 : List (List ℕ) := dec [[0, 1, 3, 4, 5, 42], [0, 1, 2, 3, 5, 43], [0, 1, 2, 3, 4, 44], [1, 3, 4, 5, 9, 45], [1, 3, 4, 5, 9, 46], [1, 3, 4, 5, 9, 47], [1, 3, 4, 5, 9, 48], [1, 3, 4, 5, 9, 49], [1, 3, 4, 5, 9, 50], [1, 3, 4, 5, 9, 51], [1, 3, 4, 5, 9, 52], [1, 3, 4, 5, 53], [1, 3, 4, 5, 9, 53], [1, 3, 4, 5, 6, 9], [1, 3, 4, 5, 7, 9], [1, 3, 4, 5, 9, 54], [0, 1, 3, 4, 5, 53], [1, 3, 4, 5, 9, 55], [1, 3, 4, 5, 56], [1, 3, 4, 5, 9, 56], [1, 2, 3, 4, 5, 53], [1, 3, 4, 5, 8, 9], [1, 2, 3, 4, 5, 56], [0, 1, 3, 4, 5, 56], [1, 3, 4, 5, 10, 9], [0, 2, 3, 4, 5, 57], [0, 1, 3, 4, 5, 58], [0, 1, 2, 3, 5, 59], [0, 1, 2, 3, 4, 60], [1, 3, 4, 5, 9, 11], [1, 3, 4, 5, 12, 9], [0, 1, 3, 4, 5, 61], [0, 1, 2, 3, 4, 62], [1, 3, 4, 5, 9, 13], [1, 3, 4, 5, 14, 9], [0, 1, 3, 4, 5, 63], [0, 1, 2, 3, 5, 64], [1, 3, 4, 5, 9, 15], [1, 3, 4, 5, 16, 9], [1, 2, 3, 4, 5, 65], [0, 1, 2, 3, 5, 66], [0, 1, 2, 3, 4, 67], [1, 3, 4, 5, 17, 9], [1, 3, 4, 5, 18, 9], [1, 3, 4, 5, 9, 19], [1, 3, 4, 5, 20, 9], [0, 1, 2, 3, 4, 68], [1, 3, 4, 5, 9, 21], [1, 3, 4, 5, 22, 9], [0, 1, 2, 3, 5, 69], [1, 3, 4, 5, 9, 23], [1, 3, 4, 5, 24, 9], [1, 2, 3, 4, 5, 70], [0, 2, 3, 4, 5, 71], [0, 1, 2, 3, 5, 72], [0, 1, 2, 3, 4, 73], [1, 3, 4, 5, 9, 25], [1, 3, 4, 5, 26, 9], [1, 2, 3, 4, 5, 74], [0, 1, 2, 3, 4, 75], [1, 3, 4, 5, 9, 27], [1, 3, 4, 5, 28, 9], [1, 2, 3, 4, 5, 76], [0, 1, 2, 3, 5, 77], [1, 3, 4, 5, 9, 29], [1, 3, 4, 5, 9, 30], [0, 1, 2, 3, 4, 78], [1, 3, 4, 5, 9, 31], [1, 3, 4, 5, 9, 32], [0, 1, 2, 3, 5, 79], [1, 3, 4, 5, 9, 33], [1, 3, 4, 5, 9, 34], [0, 1, 2, 3, 6, 35], [0, 1, 2, 3, 7, 35], [0, 1, 2, 3, 8, 35], [1, 3, 9, 35], [0, 1, 3, 9, 35], [1, 2, 3, 9, 35], [0, 1, 2, 3, 9, 35], [0, 1, 2, 3, 10, 35], [0, 1, 2, 3, 11, 35], [0, 1, 2, 3, 35, 80], [0, 1, 2, 3, 35, 81], [0, 1, 2, 3, 16, 35], [0, 1, 2, 3, 17, 35], [0, 1, 2, 3, 18, 35], [0, 1, 2, 3, 19, 35], [0, 1, 2, 3, 35, 82], [0, 1, 2, 3, 35, 83], [0, 1, 2, 3, 24, 35], [0, 1, 2, 3, 25, 35], [0, 1, 2, 3, 35, 84], [0, 1, 2, 3, 35, 85], [0, 1, 2, 3, 35, 86], [0, 1, 2, 3, 35, 87], [0, 1, 2, 3, 88], [0, 1, 2, 3, 35, 88], [1, 3, 4, 9, 35], [0, 1, 3, 4, 9, 35], [1, 2, 3, 4, 9, 35], [0, 1, 2, 3, 12, 35], [0, 1, 2, 3, 13, 35], [0, 1, 2, 3, 20, 35], [0, 1, 2, 3, 21, 35], [0, 1, 2, 3, 26, 35], [0, 1, 2, 3, 27, 35], [0, 1, 2, 3, 30, 35], [0, 1, 2, 3, 31, 35], [0, 1, 2, 3, 35, 89], [0, 1, 2, 3, 4, 88], [1, 3, 5, 9, 35], [0, 1, 3, 5, 9, 35], [1, 2, 3, 5, 9, 35], [0, 1, 2, 3, 14, 35], [0, 1, 2, 3, 15, 35], [0, 1, 2, 3, 22, 35], [0, 1, 2, 3, 23, 35], [0, 1, 2, 3, 28, 35], [0, 1, 2, 3, 29, 35], [0, 1, 2, 3, 32, 35], [0, 1, 2, 3, 33, 35], [0, 1, 2, 3, 35, 90], [0, 1, 2, 3, 91], [0, 1, 2, 3, 35, 91], [0, 1, 2, 3, 5, 88], [1, 3, 4, 5, 9, 35], [0, 1, 2, 3, 34, 35], [0, 1, 2, 3, 5, 91], [0, 1, 2, 3, 4, 91], [1, 3, 4, 5, 36, 92], [1, 2, 3, 4, 5, 93], [1, 2, 3, 36, 35], [1, 2, 3, 4, 36, 35], [1, 2, 3, 5, 36, 35], [1, 2, 3, 4, 5, 54], [1, 3, 4, 5, 36, 9], [0, 1, 3, 4, 5, 92], [0, 1, 2, 3, 36, 35], [3, 4, 5, 37, 9], [0, 3, 4, 5, 37, 9], [2, 3, 4, 5, 37, 9], [0, 2, 3, 37, 35], [0, 2, 3, 4, 37, 35], [0, 2, 3, 5, 37, 35], [2, 3, 4, 5, 37, 36], [0, 2, 3, 4, 5, 94], [1, 3, 4, 5, 37, 9], [0, 1, 2, 3, 37, 35], [1, 3, 4, 5, 38, 95], [0, 1, 3, 4, 5, 96], [0, 1, 3, 38, 35], [0, 1, 3, 4, 38, 35], [0, 1, 3, 5, 38, 35], [1, 3, 4, 5, 38, 36], [0, 3, 4, 5, 38, 37], [0, 1, 3, 4, 5, 55], [1, 3, 4, 5, 38, 9], [1, 2, 3, 4, 5, 95], [0, 1, 2, 3, 38, 35], [1, 4, 5, 39, 9], [0, 1, 4, 5, 39, 9], [1, 2, 4, 5, 39, 9], [0, 1, 2, 39, 35], [0, 1, 2, 4, 39, 35], [0, 1, 2, 5, 39, 35], [1, 2, 4, 5, 39, 36], [0, 2, 4, 5, 39, 37], [0, 1, 4, 5, 39, 38], [0, 1, 2, 4, 5, 97], [1, 3, 4, 5, 39, 9], [0, 1, 2, 3, 39, 35], [1, 3, 5, 40, 9], [0, 1, 3, 5, 40, 9], [1, 2, 3, 5, 40, 9], [0, 1, 2, 3, 40, 98], [0, 1, 2, 3, 5, 99], [1, 2, 3, 5, 40, 36], [0, 2, 3, 5, 40, 37], [0, 1, 3, 5, 40, 38], [0, 1, 2, 5, 40, 39], [0, 1, 2, 3, 5, 89], [1, 3, 4, 5, 40, 9], [0, 1, 2, 3, 40, 35], [0, 1, 2, 3, 4, 98], [1, 3, 4, 41, 9], [0, 1, 3, 4, 41, 9], [1, 2, 3, 4, 41, 9], [0, 1, 2, 3, 41, 100], [0, 1, 2, 3, 4, 101], [1, 2, 3, 4, 41, 36], [0, 2, 3, 4, 41, 37], [0, 1, 3, 4, 41, 38], [0, 1, 2, 4, 41, 39], [0, 1, 2, 3, 41, 40], [0, 1, 2, 3, 4, 90], [1, 3, 4, 5, 41, 9], [0, 1, 2, 3, 41, 35], [0, 1, 2, 3, 5, 100]]
def F6 : List (List ℕ) := dec [[0, 1, 2, 3, 102], [1, 3, 5, 9, 103], [1, 3, 4, 9, 104], [3, 4, 5, 9, 105], [1, 4, 5, 9, 106], [1, 3, 5, 9, 107], [1, 3, 4, 9, 108], [3, 4, 5, 9, 109], [1, 3, 5, 9, 110], [1, 3, 4, 9, 111], [1, 4, 5, 9, 112], [1, 3, 5, 9, 113], [1, 3, 4, 9, 114], [1, 3, 4, 9, 115], [1, 3, 5, 9, 116], [1, 3, 5, 9, 117], [1, 3, 4, 5, 9, 118], [1, 3, 4, 9, 119], [1, 3, 5, 9, 43], [1, 3, 4, 9, 44], [1, 3, 4, 5, 120], [3, 4, 5, 9, 57], [1, 3, 5, 9, 59], [1, 3, 4, 9, 60], [0, 1, 2, 3, 121], [1, 3, 4, 9, 62], [1, 3, 5, 9, 64], [1, 3, 5, 9, 66], [1, 3, 4, 9, 67], [0, 1, 2, 3, 122], [1, 3, 4, 9, 68], [1, 3, 5, 9, 69], [3, 4, 5, 9, 71], [1, 3, 5, 9, 72], [1, 3, 4, 9, 73], [0, 1, 2, 3, 123], [1, 3, 4, 9, 75], [1, 3, 4, 5, 56], [1, 3, 5, 9, 77], [1, 3, 4, 9, 78], [1, 3, 5, 9, 79], [0, 1, 3, 35, 42], [0, 1, 2, 3, 124], [1, 3, 9, 35, 45], [1, 3, 9, 35, 46], [1, 3, 9, 35, 47], [1, 3, 9, 35, 48], [1, 3, 9, 35, 125], [1, 3, 9, 35, 126], [1, 3, 35, 53], [1, 3, 9, 35, 53], [1, 3, 6, 9, 35], [1, 3, 7, 9, 35], [1, 3, 9, 35, 54], [0, 1, 3, 9, 35, 125], [0, 1, 3, 9, 35, 126], [0, 1, 3, 35, 53], [1, 3, 9, 35, 55], [1, 3, 35, 56], [1, 3, 9, 35, 56], [1, 2, 3, 9, 35, 125], [1, 2, 3, 9, 35, 126], [1, 2, 3, 35, 53], [1, 3, 8, 9, 35], [1, 2, 3, 35, 56], [0, 1, 3, 35, 56], [0, 1, 2, 3, 35, 125], [0, 1, 2, 3, 35, 126], [1, 3, 10, 9, 35], [0, 2, 3, 35, 57], [0, 1, 3, 35, 58], [0, 1, 2, 3, 127], [1, 3, 9, 11, 35], [1, 3, 9, 35, 80], [0, 1, 3, 35, 128], [1, 3, 9, 35, 81], [1, 2, 3, 9, 35, 81], [1, 2, 3, 35, 129], [1, 3, 16, 9, 35], [1, 2, 3, 35, 65], [0, 1, 2, 3, 130], [1, 3, 17, 9, 35], [1, 3, 18, 9, 35], [1, 3, 9, 19, 35], [1, 3, 9, 35, 82], [1, 3, 9, 35, 83], [0, 2, 3, 35, 105], [1, 3, 24, 9, 35], [1, 2, 3, 35, 70], [0, 2, 3, 35, 71], [0, 1, 2, 3, 131], [1, 3, 9, 25, 35], [1, 3, 9, 35, 84], [1, 2, 3, 35, 132], [1, 3, 9, 35, 85], [0, 1, 3, 9, 35, 85], [0, 1, 2, 3, 35, 118], [0, 1, 3, 35, 133], [1, 3, 9, 35, 86], [1, 3, 9, 35, 87], [0, 1, 2, 35, 112], [1, 3, 9, 88], [0, 1, 3, 9, 88], [1, 2, 3, 9, 88], [1, 3, 9, 35, 88], [1, 3, 9, 35, 49], [1, 3, 9, 35, 50], [1, 3, 4, 9, 35, 125], [1, 3, 4, 9, 35, 126], [1, 3, 4, 35, 53], [1, 3, 4, 35, 56], [1, 3, 12, 9, 35], [0, 1, 3, 35, 61], [1, 3, 9, 13, 35], [1, 3, 20, 9, 35], [1, 3, 9, 21, 35], [1, 3, 26, 9, 35], [1, 2, 3, 35, 74], [1, 3, 9, 27, 35], [1, 3, 9, 30, 35], [1, 3, 9, 31, 35], [1, 3, 9, 35, 89], [1, 3, 4, 9, 88], [1, 3, 9, 35, 51], [1, 3, 9, 35, 52], [1, 3, 5, 9, 35, 125], [1, 3, 5, 9, 35, 126], [1, 3, 5, 35, 53], [1, 3, 5, 35, 56], [1, 3, 14, 9, 35], [0, 1, 3, 35, 63], [1, 3, 9, 15, 35], [1, 3, 22, 9, 35], [1, 3, 9, 23, 35], [1, 3, 28, 9, 35], [1, 2, 3, 35, 76], [1, 3, 9, 29, 35], [1, 3, 9, 32, 35], [1, 3, 9, 33, 35], [1, 3, 9, 35, 90], [1, 3, 9, 91], [0, 1, 3, 9, 91], [1, 2, 3, 9, 91], [0, 1, 2, 3, 134], [1, 3, 9, 35, 91], [1, 3, 5, 9, 88], [1, 3, 5, 9, 35, 50], [1, 3, 4, 9, 35, 52], [1, 3, 4, 5, 9, 125], [1, 3, 4, 5, 9, 126], [1, 3, 9, 34, 35], [0, 1, 2, 3, 91], [1, 3, 5, 9, 91], [1, 3, 4, 9, 91], [1, 3, 36, 35, 92], [1, 2, 3, 35, 93], [1, 2, 3, 36, 88], [1, 2, 3, 36, 91], [1, 2, 3, 35, 54], [1, 3, 36, 9, 35], [0, 1, 3, 35, 92], [3, 4, 5, 37, 53], [3, 4, 5, 37, 56], [3, 37, 9, 35], [0, 3, 37, 9, 35], [2, 3, 37, 9, 35], [0, 2, 3, 37, 88], [3, 4, 37, 9, 35], [3, 5, 37, 9, 35], [0, 2, 3, 37, 91], [2, 3, 37, 36, 35], [3, 4, 5, 9, 94], [0, 2, 3, 35, 94], [1, 3, 37, 9, 35], [1, 3, 38, 35, 95], [0, 1, 3, 35, 96], [0, 1, 3, 38, 88], [0, 1, 3, 38, 91], [1, 3, 38, 36, 35], [1, 3, 4, 5, 53], [0, 3, 38, 37, 35], [0, 1, 3, 35, 55], [1, 3, 4, 5, 135], [1, 3, 38, 9, 35], [1, 2, 3, 35, 95], [1, 4, 5, 39, 53], [1, 4, 5, 39, 56], [1, 39, 9, 35], [0, 1, 39, 9, 35], [1, 2, 39, 9, 35], [0, 1, 2, 39, 88], [1, 4, 39, 9, 35], [1, 5, 39, 9, 35], [0, 1, 2, 39, 91], [1, 2, 39, 36, 35], [4, 5, 39, 37, 9], [0, 2, 39, 37, 35], [0, 1, 39, 38, 35], [1, 4, 5, 9, 97], [0, 1, 2, 35, 97], [1, 3, 39, 9, 35], [1, 3, 5, 40, 53], [1, 3, 5, 40, 56], [1, 3, 40, 9, 98], [1, 3, 5, 9, 99], [3, 5, 40, 37, 9], [1, 5, 40, 39, 9], [1, 3, 5, 9, 89], [1, 3, 40, 9, 35], [1, 3, 4, 9, 98], [1, 3, 4, 41, 53], [1, 3, 4, 41, 56], [1, 3, 41, 9, 100], [1, 3, 4, 9, 101], [3, 4, 41, 37, 9], [1, 4, 41, 39, 9], [1, 3, 41, 40, 9], [0, 1, 2, 3, 88], [1, 3, 4, 9, 90], [1, 3, 41, 9, 35], [1, 3, 5, 9, 100], [0, 1, 2, 3, 136]]
def F5 : List (List ℕ) := dec [[1, 3, 9, 137], [1, 3, 9, 138], [1, 3, 9, 139], [1, 3, 9, 140], [1, 3, 9, 141], [1, 3, 9, 142], [1, 3, 9, 143], [1, 3, 9, 102], [1, 3, 9, 121], [1, 3, 9, 122], [1, 3, 9, 123], [1, 3, 9, 144], [1, 9, 35, 106], [1, 3, 9, 145], [3, 9, 35, 109], [1, 3, 9, 146], [1, 3, 9, 147], [1, 3, 35, 125, 46], [1, 3, 35, 125, 48], [1, 3, 35, 125, 135], [1, 3, 9, 125, 136], [1, 3, 9, 35, 148], [1, 3, 35, 45, 126], [1, 3, 35, 47, 126], [1, 3, 35, 126, 135], [1, 3, 9, 126, 136], [1, 3, 9, 35, 149], [1, 3, 35, 53, 150], [1, 3, 35, 53, 151], [1, 3, 35, 53, 125], [1, 3, 35, 53, 126], [1, 3, 9, 35, 150], [1, 3, 9, 35, 151], [1, 3, 9, 124], [1, 3, 35, 56, 152], [1, 3, 35, 56, 118], [1, 3, 35, 120], [1, 3, 35, 125, 56], [1, 3, 35, 56, 126], [3, 9, 35, 57], [1, 3, 9, 127], [1, 3, 9, 130], [3, 9, 35, 82, 46], [1, 3, 9, 82, 125], [1, 3, 9, 35, 153], [1, 3, 9, 83, 126], [1, 3, 9, 35, 154], [3, 9, 35, 105], [3, 9, 35, 71], [1, 3, 9, 131], [1, 3, 35, 155], [1, 3, 9, 125, 86], [1, 3, 9, 35, 156], [1, 9, 35, 47, 87], [1, 3, 9, 126, 87], [1, 3, 9, 35, 157], [1, 9, 35, 112], [1, 3, 9, 88, 158], [1, 3, 9, 88, 159], [1, 3, 88, 53], [1, 3, 88, 56], [1, 3, 9, 88, 125], [1, 3, 9, 88, 126], [1, 3, 9, 35, 158], [1, 3, 9, 35, 159], [1, 3, 35, 56], [1, 3, 9, 91, 152], [1, 3, 9, 91, 118], [1, 3, 53, 91], [1, 3, 56, 91], [1, 3, 9, 134], [1, 3, 9, 125, 91], [1, 3, 9, 91, 126], [1, 3, 9, 35, 152], [1, 3, 9, 35, 118], [1, 3, 9, 35, 125], [1, 3, 9, 35, 126], [1, 3, 9, 91], [3, 37, 9, 35, 125], [3, 37, 9, 35, 126], [3, 37, 35, 53], [3, 37, 35, 56], [3, 37, 9, 88], [3, 37, 9, 91], [3, 9, 35, 94], [1, 3, 35, 53], [1, 3, 35, 135], [1, 39, 9, 35, 125], [1, 39, 9, 35, 126], [1, 39, 35, 53], [1, 39, 35, 56], [1, 39, 9, 88], [1, 39, 9, 91], [39, 37, 9, 35], [1, 9, 35, 97], [1, 3, 9, 88], [1, 3, 9, 136]]
def F4 : List (List ℕ) := dec [[1, 3, 150, 151], [3, 82, 125, 46], [1, 47, 126, 87], [3, 9, 88, 160], [1, 9, 88, 161], [1, 3, 158, 159], [3, 9, 35, 160], [1, 9, 35, 161], [1, 39, 9, 35, 148]]
def F3 : List (List ℕ) := dec [[1, 9, 88, 162], [3, 159, 160], [1, 158, 161]]
def F2 : List (List ℕ) := dec [[160, 161], [1, 158, 162]]
def F1 : List (List ℕ) := dec [[160, 162]]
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
theorem sp6 : F7 = C6_0 ++ C6_1 ++ C6_2 ++ C6_3 ++ C6_4 := by decide +kernel
theorem lvc6_0 : lv 6 C6_0 F6 = true := by decide +kernel
theorem lvc6_1 : lv 6 C6_1 F6 = true := by decide +kernel
theorem lvc6_2 : lv 6 C6_2 F6 = true := by decide +kernel
theorem lvc6_3 : lv 6 C6_3 F6 = true := by decide +kernel
theorem lvc6_4 : lv 6 C6_4 F6 = true := by decide +kernel
theorem lvl6 : lv 6 F7 F6 = true := by
  rw [sp6]; simp only [lv_append, lvc6_0, lvc6_1, lvc6_2, lvc6_3, lvc6_4, Bool.and_true]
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
end PEqualNP.Outside.L_meta_135944

theorem PEqualNP.Outside.L_meta_135944 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 9 ∧ C.depth 6 ≤ 5 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (345656545701003518 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, hfan, _, hsz, hdep, hev⟩
  exact PEqualNP.Outside.L_meta_135944.refute_core C
    (fun g hg => ⟨(hfan g hg).1, (hfan g hg).2, by simp [PEqualNP.Outside.L_meta_135944.NT]⟩)
    (le_of_eq hsz) hdep hev
