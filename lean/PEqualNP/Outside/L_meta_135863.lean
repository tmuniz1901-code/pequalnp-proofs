import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135863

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

def P : ℕ := 960
def M60 : ℕ := 9745314011399999080353382387875188310876226857595007526867906457212948690766426102465615065882010259225304916231408668183459169865203094046577987296312653419531277699956473029870789655490053648352799593479218378873685597925394874945746363615468965612827738803104277547081828589991914110975
def P60 : ℕ := 9745314011399999080353382387875188310876226857595007526867906457212948690766426102465615065882010259225304916231408668183459169865203094046577987296312653419531277699956473029870789655490053648352799593479218378873685597925394874945746363615468965612827738803104277547081828589991914110976
def M2 : ℕ := 94971145180789141405469863695884969990692470634685116742800956330585166286696033875105787408321105016172948848387979899381078776548058719274153038481919330076987462588432197778346974895637755344856609332899271782077461008182119361693275785914457910967149403472811089067095457018656127063791202559391107981952290497413671516189054715030212151457729925746607341068107450556036691253445520158175442766273106804460580598760425795931407058821363012979657287013264796313022267140908229491284859997425339970007394059640858536497878915778164024704513828250590897948604589281308443672575
def NGOAL : ℕ := 94971145180789141405469863695884969990692470634685116742800956330585166286696033875105787408321105016172948848387979899381078776548058719274153038481919330076987462588432197778346974895637755344856609332899271782077461008182119361693275785914457910967149403472811089067095457018656127063781457245379707982871937115025796327878178488172617143930862019289394392377341024453571076187563509898950137850041698136277121428895222701884829071525050359560126009313308323283151477485418175842932060403946121591133708461715463661552132552162695059091686089447486620401522760691316529561600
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

def SH : ℕ := 1920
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
def GoalE : ℕ := 9019518416950528558373478086511232658951474842525520401496114928154304263954966638953020103274038169821978036310387105187439981983038679543190552246151273693942430142430214083685203206060500793611640634047888641084801170845605063334103743639179436252101154643375533557849579891726251950146428978850105516362034204960607121369958942503226437204196452448471269253300696978879636095437453409277681885696982308658433120767281076066105051771156066244607221345945266065486445664418226651139092674586681359212098059833861221228710626721320869724746184863955622162546234638825771342548760480564050127334476094739539074446166239974166526542399399965077775430821343102110564018803736051190490590363990925778556803629998502318122482386683924013780146490997726092541222314480800033292754209832194818490468756153623656873093627368695662380361349315686394575734034179676882222651946823348443545508351791783292238369704936064453617290440015794851367662988742236399174544236152914612309874888140047677097525723837844815891042774349480428368389084803041096033488275717657163447015367318486688319594894416351760165780204958715270056704348496023058365253061254172854164914175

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
def rows2P : List (Fin 6 → Bool) := [pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 2, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 3, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 10, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 17, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 18, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 19, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 20, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 34, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 42, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 50, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60, pt 0, pt 1, pt 4, pt 5, pt 8, pt 9, pt 12, pt 13, pt 16, pt 21, pt 24, pt 28, pt 32, pt 33, pt 36, pt 37, pt 40, pt 41, pt 44, pt 45, pt 48, pt 52, pt 56, pt 60]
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

def f (x : Fin 6 → Bool) : Bool := (17216923606036958412 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def INP2P : List ℕ := [0xaa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aa0aa2aaffffff000000ffffffffffff000000ffffffffffff000000ffffffffffff000000ffffffffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffffffffff000000ffffffffffff000000000000ffffff000000ffffffffffff000000ffffff000000ffffff000000ffffff000000, 0xffffffffffff000000ffffffffffff000000ffffffffffff000000ffffffffffff000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000ffffffffffff000000ffffffffffff000000ffffffffffff000000ffffffffffffffffffffffffffffffffffffffffffffffff, 0xaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccaccffffffffffffffffff000000000000000000ffffffffffffffffff000000000000000000ffffffffffff000000000000ffffffffffff000000000000ffffffffffffffffff000000000000000000ffffffffffffffffff000000000000000000ffffffffffff000000000000ffffffffffff000000000000, 0xcf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0ffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000ffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000, 0xf00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000, 0xfff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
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

def ELEM : List ℕ := [3945534353186771054546020059691624375884354668955294173673386921746578444167265484945891438786152936496467244010648892907935594162174712754859684168556863394927013535861727868177370212887496926687519139395272590275057837526964609998675978661175230385968414216504722309509872033762299516092110787255846969200819261775448713357259502994479508345396595170596015615009899192438795936692565005063208530532523932650163169072300919944853676636691340924278350171396055494737248286151682020244914726095222628736683206694935955841561642930441600076642784603986606601044539821701201920000, 9745314011399964458045053531429852048973087429912916655565130102396847995976599005180658561797830812852925151299332366469445206795522901048449541569588135724907921807344465579366713578133509602638209110315449147489782995298332253585146594797766324985156697634443807869587638141473318240255, 64102623999927029754510061845036888169541877615206266832015102148409621395953073902513405713455319722759958636616453343562711047223158559236571183971678883597751732990091964507778031406970147929959381732877554873177558541298016585035461360749099307915311587594346727761038301147635051331949170912602245631475475662066129984857893583200910491360849145802513522171315445280313778867192341791183619275145383058582407569979457717125450883026905496485381195071849870541607665049203123675287759016061984014181282198575653662034963680708734933073000714573193046914612672584164384440320, 76811827311055833048819582066122349355109514711129940574397256988253497128580528496788856629147619002091527859795113413125795581911396942182172127827134754875453596115479228093256454421087239487708202713202048386383528903320922912314561514761583541177826330720866990718002479522781219251595627217966856125886667356738409361188172234437134319074658662681878718865621804776729953331489943255489308951063629860674218776862387935005361880636767435911599644532658429045046767062270076430785243494422899120088543380435765864174155696147277997202226715672492411781699998386555830927360, 89057191085282125273993718337533158672590741694063699216692471870438837250528148981784181599011732176338003315704479319566139805114663121370634351103924353478786778104903452861746613821550422594444293000813969143633076989357591782393694509868502656438059513879266076194785483504673877393152796796858305653348543497576900316284552757891257970333830093043604759857796837311675102811067663359274001409117988859745711724883775946079129548735393141558059189342867694847914600667436468686813428943802185650933597663968347708452901400978976624209747578921901382202065546447150655733760, 94947964525387435488602529094055366629698891803678359330854946822083681013011216683532659317667377629056479981205068505702928647483731636355121026512555913106014314562415982938762316127052049278138313846120433785547786255678291653769992096437788529002061009671621728293586280680599340115520814114859650889449758904268681085061918230166123155327895690447781518663328992898127594090597689181875967506851568679457828067291327620998069289267706957084079962634520066318908157760998049194914409147933026153375920383038109916396425075485567359615417296521915894465383236875939584409600, 2201493389541256665456060065050337480827794689413112131192607988321773069063941088345867733286316370471559198513640982471916031726394600816009409872138460750291049583214599483447694216758726090703353828178640136950158938453894328370540332838462151879936820757475111925274488623804308506259581023973223448485117499645007065420295814499694788112449333338416970082472184423357238117318057397667964658114737775605554134083601145149807739987228391562476774201690272707995103218256948066970079384976975617443871802156234725147285166748881106313537382159461205898519805150285074889632336837591086834087616778237710050764438732105020533914927488683839616056424985552196839146197991935615069736980746954501084151681371374155316304264818325725909045716591970634037317195564321466222593258368312899266529451943276438182380241479869821509602108163661411176201304850128153503961350884989713733887539329413260906664815189784160198631449312823438700780964064312320983050952948126574580675564779994946072224555648125927693374928530960671944804727780122683580381096419854685968600389746191402856588313638017746457586758486178263967074756375360371428968974396054438936575, 561654992996919360777835631760772729678296968215874896796461369152465833286573014147257662108639739512723907022991138418265493383559185173019191898111984076179565246964518825723987012831606276525266999189795263364255017964744637643515617735773078447933038933836571686752537941975627410814921460581359120745567577775732956408271733275052169586974298965887925088916136164477687859666222882529202635076625549657021498934079425974157528074121847502120912458458070907533883046270665834834320396962986107345952603865635601622886400454929032298522996900991213824827672771029996658302630579837306460905659201026946195909067506754179867183824593389686930119878969017105150824568425148209704729712704826690419908954936150680871285584328799327570598518412855988649580729328176571734996429960159109318902157516922495584482815432436831797516059112176581950868566537902198536115619528322781874456011398225902847169985840513577181595842309297822059839225227949078974026556617118246153881148564177247962084816981842379673571608636853181445719976974952032310905134160150089110549416390971732475639274267083136708181768107493421206347232917964766550984575696569453569376255, 1724611213790540625447236469288960969953358925933451153692663733515218617503477137558049997768882023680246349800008083849026985565987615648917753945967386398621959170091051923693654239400579272624643373982783102800830113985862946175971485047491452646006154843898178944028381210066338284972876484843938006054036915287838842618340263391956223973473339646802312720343709175163371801126517653598930956527709894236500061282408605693043341271998066064040312537154097678904765465846776475153766933198810956996111036176217701989850594471355966548825364971256483696377419547665464664232167575905533988076095749424770318878147755535649187139088372132918537321428559516913126013974506052589416939177369029253242117241831076045997684066134987156033559791376266506629003818500736835486920687779975957233093862626154487665134837022433928876626806341756529103810318459120594029202840680025862219508632209320228534952280314454628556350307217564060720438962909827619470397921933917564000457292047482059189578087126534786065998918167914554188472340634717516817385717316151993699929233660832731603841322464215525348089688947855778622173362575717902538860183393415372583469055, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202400512612840155832454211638603069320927648385639758326204997245024084585333922142994329536652296592755980821889149269831588714947116600197955019745888765722724670149268716741247077322999585838297555236734097996443111593718994475323774534193899744646113192046780323966077484697766538723166072288453006875093875735841381693777803902803067253958767734102447070117443305657565701856869861549985539186405567264754454458421586607193117379424976418990683726481656611665177623701346354081370021999293545185615765261831798304825833684148352101683434654909910180088389023935489355217371135, 9019518416950528558373478086511232658951474842525520401496114928154304263954966638953020103274038169821978036310387105187439981983038679543190552246151273693942430142430214083685203206060500793611640634047888641084801170845605063334103743639179436252101154643375533557849579891726251950145503455218296471731646666839464497491059816630362608960952711557746015324974536702156274615602747383994378344632350404861477003976451440943244645922015508764535826952101972246067165771712906837449044979367272090495929966854791198031799604083890227095060178142091771115481530639083239939604171881556791282216075726589703598799135261207053211621995961760160803132765106569845997207549444221600619589930655595944011025695191964484720802629033016298224048339346817394028859051589800170448665398868491621001347971328978688674958745189961966595049139236844964260560664712490296537696707099193687892363790171307295257269098356599568110854069950233896712157587251564515638147759400035536732147110280684525769198786213318988748005692037958351519673967271765799611816294486130814976310598459731344455034389276304015108255056230099233874256502714329179358439275332530235653488640, 8644806501078236744371962878340239905639647112584050808903804756462911718733060639817672972178548772300264311162058706636795191275990940945398075884808110954046371011392425983767740504114404187342429638944550782053168770254581557921912448628416604314465080420762183628145020888119695017915969757380571938262561427254078290019902124618463432206701179955754574164711109476019781521661839615560666019997104579326187989514792145564102856117456465485332129189998142517653253747001621077563894494053794530272320130254606572951734612892533507256684850424651841985567766554328558059171008385273670812771079925071801253418278693621071353379564967204194374442607624879295933864973487144489638971471359242451705963890039694407690903570465503005559058923360054555774919604235107821993285605359945271571438729575022919487655628449937284952843421724328868392462021634110817438349697468109958708176960063435275548191299602243756065118042319264516117115476504271425101154550701800226956092972841842316283702817140450332056295400482844795182102311940980862820562688438935977076152539166626351538551461891845644555228527083203102214761314826684798053047521010724326946635775, 94969701696753137740316952749983492858322907117735978002862926434451374163426283354018816062016660453605256647867432303437750746533063992498975220886757505576963493663735217367090787353271612476233125731158465020388799943007888332262155556166826484251374668327682081253360453363905338132946526355885486111723195123481565884946705556632082067449645009995398407072205495317265795093121662551592691559642461573233302968595683418737755989116811996148694112724065135128347861786577443265153768056635226339049828152804846871669180703399514949840103635986815884145692063716000378388480, 89035453913916423022279294681605032443966726380006080544684492258071144100113082311298024854662449351789226649042115521831317706065330765226780156729722761007837599003584218433418142595330859396349481115775937908792063302027995103901531050139464701188745855223205723235011310821367879375727084555832470431075107278364015516399765431425299058212080773495987871448920334892536901808543689989557277356327095965970236823579420148339442848886288102493445039253322626038474896641857074616574070035099985465259689894201610753180145773065029033985061239457001392521756719607089861754880, 94966712835690353680706219497293375501887105012053055435461829237750816355244211686826969509668634065229799856201357281249212707913780793529195269160304786612207981537303822633195622559666422536495089096965735725598160561000068788969483080454083765404594040262473782721391504619950763405550490922744433768660597643339794224962547299243012717032904478557601084915984976234634292455274616213256642002383713800339175169666334496548549068316800478945758598901722307263610269523492381212883003337059595921865744394412310704029379912177719634264246214312499074167136323762022493716480, 76793079000752914856715891662884340482921301502755244469790374572586361786347533493494546437146362565918207984798824637579511521481347785008097885179385881369259929140591388398823147988472866229351427462356746446333154597999145777115070530745288304775293300130014936290197255583429795961565950410082073246675828617667296221287543165360244757369649874572059152612965821440223254966813016224108634455531484739792871674487381059454882101587673914049921008265456188100344655299775744412816649305296329351598719369061565076541200859455125722553397797881909232079946911500472921620480, 94623265528112258103618325733628981089627663049942680417735751362341264578686158293145692948949965437359128522936009277039023542934329566456298998047919625571210951736459918665605777185397324006597061313364842215110144301192441268793300416735284072465438233496720205956959576223715994730224237514536237256740305379776214386782907541080861905509265229705254248055736238012250716615395836971732401968287605831356270255952978831758978243499126471902175413485903766536600789598561785126795682809763853291560759734256241418461154962878863899541803897534248743119647088501816641454080, 71245752868225700219194974670026526938072593355250959373353977496351069800422519185427345279209385741070402652563583455652911844091730497096507480883139482783029422483922762289397291057240338075555434400651175314906461591486073425914955607894802125150447611103412860955828386803739101914524186500288924522494905474539095290689817451247530383899223526020229230667682404076154339527161769643030908391894012889063660245793185049325513185873034105567483420389622357356360578131144759990802989628461231479461381310147872154165902134247390721870170397060145050864118456331889845207040, 94963610760193373255201140288061965821343886159942749437477357147235843478570394880726340890943788495476484852729749114280805804195282321871166076838153101019999609103053056886652913645091339038433641984205100018126057566037407596309663920055252307207556570225098503184423732059937303271813696571681371867148659349556288789978989107861933163948863169413826591465968225368569778353872757513619984507350013460289966772292692054579447945971333980030590679252114528435206004712096546453649520665686992184583970692003071704350361118801292660350130821562895342408349321236492488540160, 64086977765121091987911450651030288977896883258941876725392691823257458930393895705319724140178908856339953765091772734984833890511607873720526133646081695683766438449454890559887433888930858169664053594792888640599287230938900642495789537131635529709816027040869952870200849768297088175656288455780524653776575216778522279940822705505100482739881666836468449368676212809871594603917273459439602274646938277750268864978093283544072226323278473538870478454255408425309818098104626416552647498308017982973231889610691874081027637393009632338287189532213598971646588223611480309760, 93788354361687738179174634624214607727072124846560833237579259438555900479462456896441466246459230448205959741851279783418090982261379599693449301006320334757347325691726448795026902680820288794774146066482211254388584204417213845833359530705266860061331425554102086492633462315859677129663521406884547516231541097446317276208154323602421315232949959206006824826045327907164377484076597324199486734127925287000250209464932121934400418510963195595893646622485782330536950195375246176622562430896689462701629400561773487469553698403969590485598279253994950425344643938334749491200, 59371460723521416849329145558355439115060494462709132811128314580292558167018765987856121066007821450892002210469652879710759870076442080913756234069282902319191185403268968574497742547700281729629528667209312762422051326238394521595796339912335104292039675919510717463190322336449251595438446302576003768592478062196713024934292017489747146461729279640111457203066954684824504194183407826258133950135446631327869085398301541270180013251335442447546737792231783058985315521264346185478625528967480202413250461982227883018311383283741966797150014241099478691333575092980290682880, 88964423177901623060166641547598228298973459671465716196675083878907130128392182159928156409846094955320984562250620486941591742817668680619206606988191098943913041877710845098348961098819640904241746862271454592441792534160344290953701078087389632837603201885641840698749248626023175437534939451563673459958680799540245081776246844838097904747572840765818064431765563095725520366779538522469055614141514053660679823012539367827738199225552697172302272553048182365577174527847641727029535231679958561405389139130875186518580170741101989198928557498819986011673988910282367303680, 51950028133081239743163002363561009225677932654870491209737275257755988396141420239374105932756843769530501934160946269746914886316886820799536704810622539529292287227860347502685524729237746513425837583808148667119294910458595206396321797423293216255534716429571877780291532044393095146009858679005428297403462219264294264269818972799946905687934967718574176605171686961318211831902746524203872612067498865595946523829306284303074564438120235224678567051460117221077257583625558379043467278804924572864436439880544339690539206114910941076298872746865472684638682060437848064000, 94947964525387435488602529094055366629698891803678359330854946822083681013011216683532659317667377629056479981205068505702928647483731636355121026512555913106014314562415982938762316127052049278138313846120433785547786255678291653769992096437788529002061009671621728293586280680599340115520814114859650889449758904268681085061918230166123155327895690447781518663328992898127594090597689181875967506851568679457828067291327620998069292389455507400061103338001868821426396103269092043317743521402127039449754858448212509271377752698986707128826668393778994805876249322996331708415, 9745314011399964458045053531429852048973087429912916655565130102396847995976599005180658561797830812852925151299332366469445206795522901048449538447839585408926781103862663076848475235862466754234874736846348261415948519888229660710193917584346977471747325762580707529094625694416570941440, 89057191085282125273993718337533158672590741694063699216692471870438837250528148981784181599011732176338003315704479319566139805114663121370634351103924353478786778104903452861746613821550422594444293000813969143633076989357591782393694509868502656438059513879266076194785483504673877393152796796858305653348543497576900316284552757891257970333830093043604759857796837311675122406600905988643749200519594466304129813810906433542974479275847056523532224162252922701983530447677061032201178580329793936859873752501067759038588610332135394651185390446168654187337604183314374066175, 9745314011399964458045053531429852048973087429912916655565130102396847995976599005180638966264588183483177359897726759911027117868392413584604611029134220759434886987959237725297783797892917257250459473787840861563506906765612202999459385444607554543718886110176535884315580405309599907840, 76811827311055833048819582066122349355109514711129940574397256988253497128580528496788856629147619002091527859795113413125795581911396942182172127827134754875453596115479228093256454421087239487708202713202048386383528903320922912314561514761583541177826330720866990718002479522781219251595627217966856125886667356738409361188172234874129312947871239869976122402793957333101906791998060612465773691195946369015517676264958867730453327531190927975867186930556351353466660850982358393451978728407354576144370341693791687040898093542486996317693092025612488861613359553997413810175, 9745314011399964458045053531429852048973086992917922782352552914299444458804446448808705101289713455876460411167015858128146307392951968323358094675164643660640379409446543270946819789421227639971473876330993691433956034040306430718404197402557325869690321281323730789674276974031735357440, 64102623999927029754510061845036888169541877615206266832015102148409621395953073902513405713455319722759958636616453343562711047223158559236571183971678883597751732990091964507778031406970147929959381732877554873177558541298016585035461360749099307915311587594346727761038301147635051331949170912602245631475477725716642233542930587625065731435512151362952629406785442940939261816355209917208355636150840699941856640111527597984476167887448534679874425893745266100453420938779435243654097785024889735848432542080001452487595506742106286964704713793870066555890063274386848219135, 9745314011399964458042989880917603363936083005757676580902124541957740760506601344555175612634962686828188790293874725109996136663453020189424256709045097530414690985449070020520957688557198034271870341352543425822632651793984463132514768764394971093452698413766788228310247451250854461440, 94951825137593531565599726212113434881761802856852134313748030701155234848579725920322127781116911714041445003773748742696456947366972435024420130825890675102156851059056534470043570652125419616966611165286042457985695457438391897189694044233414540845819320922515780564046172808207332471740693216000176832572280649451802812541455979293671066282852210221603059781780496713193284997816790702226698184977451219446076474241736645492461565089470197716494903706722618030502010662471430895513302925745415104460056304942618836375472123387823645668768668768564694483423257030195224248320, 3941673740980674977548822941633556123821443615781519190780303042675024608598756248156422975336618851511502221441968655914407294278933914085560579855222101398784477039221176336896115687814126587859221820229663917837148635766864366578974030865549218542210102965610670039049979906154307159872231686115321026078297516592326985877721753866931597390440075396774474496558395377373105029473463484712477852406641392661914762121891895450461400814928100291863409099193503783143395384678300319646020948282833677652547284790427035862514595028185314023291412357337806583004519667445562081280, 92999827148953469361644481909767699551325227654477977567431461510536389941306738910665252138551314069561300337493479706109432452736926853306313476022587671210920567760589282806146854537608644428052503888870837569262666335240610168593415360565806159457452773608296084776325465847328710506911733971880173872417708164134747782887554062650560757749763314845606480664670579474582834971162814116936384277224261194086206540492941441605660143258436730275584931925823509491243779423209656775611782226606171031670163695716989144528333273861392167288318120749773368318760172698570357473280, 2898289515426966895256487457083497149868708541015822934397281649025753388675556064820899246571043273170222221648506364642946539910980819180559249893545662793223880175897923777129496829275093079308251338404164645468491643946223798955127963871727366575154487474713727969889691107466402333173612233978750131654595217601246754258198235176720929463373368594294808136157029531063776597414247400825662426251598309668353463135424418323082113647752206752607588440240851408069530378493931446561443291237248000117174946294519766129770048026056998072242776114620484349913570281500180480, 77046645369022515550282530528416758786302588476165913947375124248731790687309121107493740501308283097907244965651409001051808684193794024879922047366361436875431160563636645425527715724743468806293876310896738929007208532957987864713500222178237827545542265192402293186062956410515440542963698880006881305664448931058432087443575327702490639149486006436388408864092937329049590660176052734071455883588078791993883240916222153461152443194608879057552101615926217936521991814653656595498184238652610251375683066237128583416383172439730463197362998718167545428872256967425266810880, 3710716295220088553083071597397214944691280903919320800695519661268284885438672874241007566625488840680750138154353304981922491879777630057109764629330181394949449087704310535906108909231267608101845541700582047651378207889899657599737271244520944018252479744969419841449395146028078224724039125215821789423037687455425987101856409729123188270569251416086325616538766640119158608006455526481061598008075001330498705018466701489063114078849897778325893088128266603262023533768101855531973981865511497449543520893573236599334166637989134081506501558311472953872281240831766036480, 64891151212661298572040214559483796345288774807289122502162900076429131934108791888289619821363236101404618040974253420871369576747611305623707008955411547144178490921229130496658079550181792296681023910488928558303476410474620262275405530888560008519190239540152729477346297616166017954700958347606619275289310659028088723722470830737622627734463859726881592044005004164463347108712952800467814540444556978235980125965728566184983052654026294040002312011530096714262928341269383051125729049816558833337179229720917677572121079979743879106087663470078246723706453369780143390720, 3157007140452502237015867345244716200137457476872438503525588993727067906011547499169677330878236557851807839652848815599277064637721966367723859184824199848500255604724561879297322069675852559965876961783898905149139968350360932758731808521714529782089762270698720593201875565231332893340323352251473325386984264813489974492682255457767371971781881246227945742320340308289227695171953995779013265233350012996590613086030070885321507009570543369657233231715829322081984994085422644406944692340647809580786175549671940304404243659432654043555835707101406791950759036085442969600, 3945534353186771054546020059691624375884354668955294173673386921746578444167265484945891438786152936496467244010648892907935594162174712754859684168556863394927013535861727868177370212887496926687519139395272590275057837526964609998675978661175230385968414216504722309509872033762299516092110787836712914452642878174107294898515841812358983225701037532230254618823701921258421097448282821541997167105869279457823013338796775337491266556970822890097575428357433972733067221241666141777681610984957935578643198616301418202348511524118060109693855300437492015699894734714375766015, 9745313430534019206221437132771270507716748612033441775260687740762608992162796276361033401042112996374136514725987019661785362529027045655811951649308653759088696550383087101370894643043525481105442225425713840647823003376966791224359726204089864952105626937992922454932283228460144394240, 94947964525387435488602529094055366629698891803678359330854946822083681013011216683532659317667377629056479981205068505702928647483731636355121026512555913106014314562415982938762316127052049278138313846120433785547786255678291653769992096437788529002061009671621728293586280680599340115520814114859650889449758904268681085061918230166123155327895690447781518663328992898127594090597689181875967506851568679457828067291327620998069292389455321329358774341414371414567886582992973407488997406755438409917163960098714174112299052402466896160216826045708282490293734029010896158720, 89057191085282125273993718337533158672590741694063699216692471870438837250528148981784181599011732176338003315704479319566139805114663121370634351103924353478786778104903452861746613821550422594444293000813969143633076989357591782393694509868502656438059513879266076194785483504673877393152796796858305653348543497576900316284552757891257970333830093043604759857796837311675122406599738003915255233388586301981906017193261866680038423561426092638168223358482260417217954961055544469555994615209140342905150157623795292888806403564039747252765828880158539144582182633240977735680, 76811827311055833048819582066122349355109514711129940574397256988253497128580528496788856629147619002091527859795113413125795581911396942182172127827134754875453596115479228093256454421087239487708202713202048386383528903320922912314561514761583541177826330720866990718002479522781219251595627217966856125886667356738409361188172234874129286900941413951137664981792396873333605745885736947097592724324936705594194083603619421350822383668961161595454269563656799544729710710807513619596936937701826121427747432433754026562058076944835705569710329719660533115909105987189452308480, 64102623999927029754510061845036888169541877615206266832015102148409621395953073902513405713455319722759958636616453343562711047223158559236571183971678883597751732990091964507778031406970147929959381732877554873177558541298016585035461360749099307915311587594346727761038301147635051331949170912602245631475477725716519230394539010819627474056160136385557656185713841168726524708318582080608988409468586962301243100962032772229413164349657680538628103902843507966467578182751669162050005260839336854050115117494604273423404440212310193049286328748007023795161651567165639229440, 8644806501078236744371962878340239905639647112584050808903804756462911718733060639817672972178548772300264311162058706636795191275990940945398075884808110954046371011392425983767740504114404187342429638944550782053168770254581557921912448628416604314465080420762183628145020888119695017915969757325406434245474169552903052127787843751790141108193707396763360620459167790687805621048437533754963364824703753573507804418770749951848742526364102005706308049853481228281254838047895754387838912842220809826952539421866376584838768551304408447827420155614568290898916108828329997357693164716913982812950739533708850278272778633998632215619836307560018384176869388505502642699101669078971361578493859490794763067706841983203781977186188794338744753668763429282313810871987002453452617031462645602991801148321051542150270807596605646606058502564526766896744375047831950038864269789809341322173531948345529283945812369979147703305204026576023699265108914326739946186556980241830492312859580186571648213242296870743341706919356057057511302070802343666663701209799063788059268772804225812844662266245427203136775568200269457771210833899113088648143735261496470405120, 2898289515426966895256487457083497149868708541015822934397281649025753388675556064820899246571043273170222221648506364642946539910980819180559249893545662793223880175897923777129496829275093079308251338404164645468491643946223798955127963871727366575154487474713727969889691107466402333173612814844695383478211616259828295514537053056195809767815730228533811949959758350688937351964079151120331868588780795104401111986712948024616319506270287207832041630957044638312978846961490334144363060318960887353571990387515977134431873606869632703751906555390856249846933221277696000, 64875312513317226983421215239357000202661171982098180563548752431792463852113646954951008735246232626642254209380166466167715349367394656537638249617126115963523333857299125827266657026493683487235897958838821424166716958092273515811584343304745373418258047633992086878010845749527949607628785730317482048226530830549533601306420065255395274579085058660675328041912177662185043357394703454512764045728692833240204403609065148977784253323125802182696505488047957177286915925160235410032565890221683127946313258537466005837555592181372141523245410843253315078584414640219420098560, 59371460723521416849329145558355439115060494462709132811128314580292558167018765987856121066007821450892002210469652879710759870076442080913756234069282902319191185403268968574497742547700281729629528667209312762422051326238394521595796339912335104292039675919510717463190322336449251595438446302576003768592480125847102270478269004074598725352157349204079182914381765136392529922791403612868486091822521844282132789826920477066282092507603403097452487749328892426454529817786967311861266418417021745395835259853790757855271427179248507964572853864928565102148345371330556723200, 52692171392125257453779616683040452214616188835654355369876379190009645373229154814222307446081941537666651961791816930743299384692842346810958657736488575808282177045401209609866746511084000035046206692148265076649570552036575137916269251672197405059185212378565761748581411073598710790952717441362485844522365867207925385880243263810079009268421055504002630125661785236366468103963998497041492512986730648231464948093168299096041519420898577095013823148845809585003715861349600454992183152467379824867392544662428217049273158807103833992749934707390666639277592792331714560000, 94948870240861006415757296746385705222558225775097426775521945972599001560945177794802915848681931080079345675649333663941879568277453817861114951278147646125637197024970951039942669094811197744725597674663685086999495159317024848707165573926498443804115745448957576333576871209070423366246885458235727357044485413402551285057117702102204776666301912095598889013698847165591685799036188072280831009051189216698472854845675779237222904753095175027229111632360958664227345584194152048571613480606265151018027161168197664390195111461166618526587157548379170258247401924292604067840, 64844767258971047465126676164516331158480133795990130992154206080663278373040808477361607226780417490896108664247324004559095545599114085247993136897544919876741622807632826614959253188816401451579750841217671282707834182875996516555408814998003496718962083543340611729328180176840666976892029674959303178594379310009761106468317874211042594941335233587941975691805543555362035139253593764021239176064614841217925994243319731918417838009683838355716451169235562905534123326927165751236474889724439266184238303357537539393697633400927825989451776533718240869251583316058250936320, 9019243163076182984890519966180755058758511758061300740101445669231222274257442649249178080250975265308746915844052798915638853531697064394077537150216100338166081176035438534250398512668808371692607638404414290962672115564411316350922860452265323279753773043319898085980046182770113291792584064434811352092939812437900260958749946801831545264684045933013190890655200252338240715109288105977477662713645827244477338336161367511132042656107555539670769562413775885468976432246962082291924991547326168981797172503914679288514709985928654135719182605740309841361717722741416121393041865750577781665976591842087437961711490805362983161891284377224267259200319362614715848217575627917143214942996754188399724174858704158613350968736789715658196516840317822252741373127361275024864475019853667289289237750696076127628399208568228975996188081128129530911229797487304661733468980487986601828973327936924256831989390672449181025730660065002843809707693913934287635267960241981633992834561635669647504116359958583702838585934554659136409272824849989386961656149419428477964715548243199465337043927035463100880824163242344506859682271697206274926654460595831167778815, 2898289515426966895256487457083497149868708541015822934397281649025753388675556064820899246571043273170222221648506364642946539910980819180559249893545662793223880175897923777129496829275093079308251338404164645468491643946223798955127963871727366575154487474713727969889691107466402333173612814844695383478211616259828295514537053056195809767815730228533811949959758350708532885206708520868123270194387353522490039117200411869546859960185252680866861016184898707242759087553835721893999587927246813629660523107566562821641226765640074141563430822662841521904669384996028415, 92977127654897097999828117623238588567788169995787599735464795300746168708711838559454447829999068203300728870484084177745725000344264679312340736584944862406622076042805394770314258283144985984208702936005601826629211937794859470480505081005013919730955958188816393274061290727522186535589570928517257403324875028967125895507867297252515122955957384797183636258526106896264036528422935676164492753346271479492546552412090725736872730272964346656995332310145333225354471828076405221285028690710561758691211988059577746034353137490694030422047001058724213028873396387901488496640, 74956469163445788772278046267423741882763874259170280174049497157619354685861192059668352845834874581751152790717936760634834335971508127153617245512469664177978871571627072825303399966471605683657279942351757362557839799375973083514692879139323069168700090848382280797277781949767180139238480312074212258089413396005304671022053973373933007349513617127995556132975337876538088595223798276397930728009951158891162417202384480334035620139760193688860487003607711369750477927360067661013324134769267776960699186260910914317006053572497764430330413695362210877720740625645148569600, 62525569574458492119449756416143071818048083231040555491719506292370600319641637930960977497639486965470639827900853188945393988174253066462299534004213556504898217127817632530017935120546859196516097377654807502925722802944809230555573020470177906707554283702734724328422308210573118086445596042593498343847809795442990998216693061297189376394475857081712833848565948415150693841365943361246673694629620258969055049449815123533280517403526194260357113392604480897128445281493896024821649667466432306976504260457168178393545900790655105010056446795915351409749190837134499512320, 77043690472289990400440101062689029127099011394411206409149039520175557399674572981974528568873302463945145637526993922297231305104275407716616867818618407898911506529551061995426814167429246934052862820274381558021008234836620816230971751871321730503838689718844088955593654811378531437469891122242431830136653695009180559959237050511024349532935708310384238096011287781447991461395450104125588707661816789246279621520161287205913782858233856368286309541564558570247326736376377748556494793513460297933653922462707411431106160513073436055181487497982021203696401861522646630400, 64890958748123164750019826433363599394306166338362570670171162756944626317672825152144690308522643493062259080904847074745592506078945342053683299942723303877508628397936199775157254544532973247531226096923487656744988268451389458351256166922209151623753608187468861768848297128865912763921668187139203025925431275837141306223490942951205283200052537626720400844551410132627227620669771786256781046227137614072343108610429582559162910026752825129207222105642419293584762876258732668767677407975649159154363567502427793791491635497097442257958935884232763021550499000772324229120, 94947964525387435488602529094055366629698891803678359330854946822083681013011216683532659317667377629056479981205068505702928647483731636355121026512555913106014314562415982938762316127052049278138313846120433785547786255678291653769992096437788529002061009671621728293586280680599340115520814114859650889449758904268681085061918230166123155327895690447781518663328992898127594090597689181875967506851568679457828067291327620998069292389455507400061103337340812852636149852859759509118200371054319116179726170093271906174339063716240378802484970060297761278338456559926189752320, 89057191085282125273993718337533158672590741694063699216692471870438837250528148981784181599011732176338003315704479319566139805114663121370634351103924353478786778104903452861746613821550422594444293000813969143633076989357591782393694509868502656438059513879266076194785483504673877393152796796858305653348543497576900316284552757891257970333830093043604759857796837311675122406600905988574131881525115416475089581505316632023654354874550430430993596341676283441705960840790311409355617297220252636183613154849940865502121454047146686442935529010457155416331055859939493806080, 76811827311055833048819582066122349355109514711129940574397256988253497128580528496788856629147619002091527859795113413125795581911396942182172127827134754875453596115479228093256454421087239487708202713202048386383528903320922912314561514761583541177826330720866990718002479522781219251595627217966856125886667356738409361188172234874129312947871239869883585113395006790920372240230043569201344206220435473582929638241937640839237301960265761913956685543759229520845055193741619055084884009232102942085847878174803747584251104501497551682786672779138941510605985589841971118080, 3945534353186771054546020059691624375884354668955294173673386921746578444167265484945891438786152936496467244010648892907935594162174712754859684168556863394927013535861727868177370212887496926687519139395272590275057837526964609998675978661175230385968414216504722309509872033762299516092110787836712914452642878173984291750124265006920725846349022554835281397752100149045683989411654984942629940423615541817209474189301949582428263019179968748851253437455675838747224465213900060173589086799405053780325774030904239138157444994321966194275470254574449254971483027493166776320, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433121645100254821910706116050511429385693384760821945061013834297888349260449304529816706537521430654172163529425554699193269557466436748321207672801234195422723807307678960779156798437592648465900172671661756715140983493033858838682852332282110533872401136889182528506111993742839671855043269935745512159520303037514137864462515453096470914818112282797768456310951448953233058960258338403620340199773745113015810931191993557497326624294280750101595110738647964840722539431742816623053910651488467039594448200882810534236356393692824223806267149824020445255867701604746111179425482571673543314527169920442463279726752026147676437029393483205101253415256801670437059859873258258709253694614957811461186663054753219609322316765414233525285908131527695450418561815614719771360462635565957366955052381223820215504257502294016122598834400391299208314880, 64086977765121091987911450651030288977896883258941876725392691823257458930393895705319724140178908856339953765091772734984833890511607873720526133646081695683766438449454890559887433888930858169664053594792888640599287230938900642495789537131635529709816027040869952870200849768297088175656288455780524653776577280429034528625859709929255722814544672396907556604146210470497077553080141585464338635652395919109717935110163164403097511183821511733363709275489748015365327737271605450719443116923115781370353544760099061436620774443634657903649490419409385085386186150763802132480, 59371460723521416849329145558355439115060494462709132811128314580292558167018765987856121066007821450892002210469652879710759870076442080913756234069282902319191185403268968574497742547700281729629528667209312762422051326238394521595796339912335104292039675919510717463190322336449251595438446302576003768592480125847225273619329021913902386536392285200550564438536952345449987143346275952213252992146425222858277923224781620609885173710581854549501340793550539357553501803953908130999403014820844623404140207835448779934476053032124612480604152026064999561604417459827874201600, 51950028133081239743163002363561009225677932654870491209737275257755988396141420239374105932756843769530501934160946269746914886316886820799536704810622539529292287227860347502685524729237746513425837583808148667119294910458595206396321797423293216255534716429571877780291532044393095146009858679005428297403464282914806512954855977224102145762597973278920746551242734079762160229297597606964179488097445611522807555938354938270883823727738107357261296486558390947301407815961130609042711328592578660473064319865904190686524043107292850333096452721068944974908698786504869150720, 94947964525387435488602529094055366629698891803678359330854946822083681013011216683532659317667377629056479981205068505702928647483731636355121026512555913106014314562415982938762316127052049278138313846120433785547786255678291653769992096437788529002061009671621728293586280680599340115520814114859650889449758904268681085061918230166123155327895690447781518663328992898127594090597689181875967506851568679457828067291327620998069292389455507400061103338001868821426396103268952059271357409136290406074231128083371438432117822166105116197931744870549484471694220240099811000320, 89057191085282125273993718337533158672590741694063699216692471870438837250528148981784181599011732176338003315704479319566139805114663121370634351103924353478786778104903452861746613821550422594444293000813969143633076989357591782393694509868502656438059513879266076194785483504673877393152796796858305653348543497576900316284552757891257970333830093043604759857796837311675122406600905988643749200519594218973728340706372373040453462750405571708175354332010238432093743299050097165305159123085692319186622974595261863205352322459072247726906544306557219579631102527233987706880, 64102623999927029754510061845036888169541877615206266832015102148409621395953073902513405713455319722759958636616453343562711047223158559236571183971678883597751732990091964507778031406970147929959381732877554873177558541298016585035461360749099307915311587594346727761038301147635051331949170912602245631475477725716642233542930587625065731435512151362860092117386492398757727264587192873943926151175329804509268602088506371093260142316523368617963924506948144267831815281538695905287003065849638101789910078561013513030948517701116842329798294547396519204882689310231405527040, 3945534353186771054546020059691624375884354668955294173673386921746578444167265484945891438786152936496467244010648892907935594162174712754859684168556863394927013535861727868177370212887496926687519139395272590275057837526964609998675978661175230385968414216504722309509872033762299516092110787836712914452642878174107294898515841812358957178771211613391797197822141461490120051335959156173816200234859616036499420677457328957860322694741056509684658061457882163996117081066821367922639820279429480862020289356263757723508494926466769361711092994485536269995641167906414264320, 1724611213790540625447236469288960969953358925933451153692663733515218617503477137558049997768882023680246349800008083849026985565987615648917753945967386398621959170091051923693654239400579272624643373982783102800830113985862946175971485047491452646006154843898178944028381210066338284972876484843938006054036915287838842618340263350454308967062406622021156593103503535076181520243679357921108408766602227745211614525140848430806883479870913476044775685869871084984510312010438832650753009220858001871668023830691822948095610787440851154120551408559125523327693128693246152924135881988980581732370645160520262432448115186486628967933846403054839217761590098727202246556712926246266665295291455892028164958112016053698223591556529636296022463799943795711328404792900668477822984470588012802203917949807064981552827054479947111836419835251846477285999308396589942053252029198909818525086219914791165523303909409722560015447276298570461929435822552008640231699326868428292225712611523641458053262224328810820118553443852324302735670742718714460234104161884520406448821691927501101870109755767352008286476208070415805958637358921968335159257223918774963404800, 94966712835690353680706219497293375501887105012053055435461829237750816355244211686826969509668634065229799856201357281249212707913780793529195269160304786612207981537303822633195622559666422536495089096965735725598160561000068788969483080454083765404594040262473782721391504619950763405550490922744433768660597643339794224962547299243012717032904478557601084915984976234634292455274616213256642002383713800339175169666334496548549068316800478945758598901722307263610269523492521196929389449325432555241268124777151774868639842710601225195141137835728584501318352844919014424575, 71245752868225700219194974670026526938072593355250959373353977496351069800422519185427345279209385741070402652563583455652911844091730497096507480883139482783029422483922762289397291057240338075555434400651175314906461591486073425914955607894802125150447611103412860955828386803739101914524186500288924522494905474539095290689817451684525377772436103208326634204854556632526292987669887000007373132026329150074557672091221921548083616242016112816394092957277595394890684771230078086573705405201585317843957493500092081199408243769536574061357927273653693336325315843251041730560, 88964423177901623060166641547598228298973459671465716196675083878907130128392182159928156409846094955320984562250620486941591742817668680619206606988191098943913041877710845098348961098819640904241746862271454592441792534160344290953701078087389632837603201885641840698749248626023175437534939451563673459958680799540245081776246844838097904747572840765910601721164513637907054918547555565733485099117024949093267861035560594718954224796477863234212773939845304198198780185088381065396629950855210195463911602649863125975227159782091433833834976745293533362681362874437809995775, 51950028133081239743163002363561009225677932654870491209737275257755988396141420239374105932756843769530501934160946269746914886316886820799536704810622539529292287227860347502685524729237746513425837583808148667119294910458595206396321797423293216255534716429571877780291532044393095146009858679005428297403462219264294264269818973236941899561147544906579042852944888975508630740642846837915907867224304478504657385208855990136949985761618561227035608062560917696875545715097101003343107793614128394861740937619582223100634614469130495556858829853512002413544669263723988254720, 94947964525387435488602529094055366629698891803678359330854946822083681013011216683532659317667377629056479981205068505702928647483731636355121026512555913106014314562415982938762316127052049278138313846120433785547786255678291653769992096437788529002061009671621728293586280680599340115520814114859650889449758904268681085061918230166123155327895690447781518663328992898127594090597689181875967506851568679457828067291327620998069292389455507400061103338001868821426396103269092043317743521402127039449754858448212509265100650963600026364990878970571328389773893878532297195520, 76811827311055833048819582066122349355109514711129940574397256988253497128580528496788856629147619002091527859795113413125795581911396942182172127827134754875453596115479228093256454421087239487708202713202048386383528903320922912314561514761583541177826330720866990718002479522781219251595627217966856125886667356738409361188172234874129312947871239869976122402793957333101906791998060612465773691195946121685116203160424807227932311005749443160510317100313667083576873702355394526555959271163252958471119563787985791207661805669423849393414245886001054253906857897917027450880, 64102623999927029754510061845036888169541877615206266832015102148409621395953073902513405713455319722759958636616453343562711047223158559236571183971678883597751732990091964507778031406970147929959381732877554873177558541298016585035461360749099307915311587594346727761038301147635051331949170912602245631475477725716642233542930587625065731435512151362952629406785442940939261816355209917138738317156361650112816407805937796465156043486151908587335798073168626840175851331892685620808536501915348435172171944428874558951128350457117578756454852358158567784883514951011967959040, 3945534353186771054546020059691624375884354668955294173673386921746578444167265484945891438786152936496467244010648892907935594162174712754859684168556863394927013535861727868177370212887496926687519139395272590275057837526964609998675978661175230385968414216504722309509872033762299516092110787836712914452642878174107294898515841812358983225701037532230254618823701921258421097447114836813503199974861115135599216721152208474555210842549859004733574624586771687967491734620149579132497645864304341623919603739028952052566304756022412711274293734427376972944473184640979435520, 561654992996919360777835631760772729678296968215874896796461369152465833286573014147257662108639739512723907022991138418265493383559185173019191898111984076179565246964518825723987012831606276525266999189795263364255017964744637643515617735773078447933038933836571686752537941975627410814921460581359120745567577775732956408271733275052169586974298965887925088916136164477685998655990401795516741659462898656231647929629070177798310011396055519223009032309688728067744921863159920267248878267898149647683566499430703902187975967502648581617613959574400200260937748726826357854683511143638684023676720169639192590174499076870248621598113021899954258328919407466351312164130296785047938018881610835001901577861687977249877650858064873242487758816743958735995625021025677378989738541475613829075369182968583518592609062980330816184654116368924418320095264020342031315546346176141502059991015387077667248784014989418721662946874799710400329660980389903693584906947202267284593648882286165057550516361754182292636557066037062554036151985296134336862044221235289425844784670794424589386477430593825514712066522077552871607240933380791659042950063564188863692800, 89035453913916423022279294681605032443966726380006080544684492258071144100113082311298024854662449351789226649042115521831317706065330765226780156729722761007837599003584218433418142595330859396349481115775937908792063302027995103901531050139464701188745855223205723235011310821367879375727084555832470431075107278364015516399765431425299058212080773495987871448920334892536921404076932618927025147728701572528654912506550635803287779426742017458918074072707853892543826422097666961961819671627593751185965982734330803759555880682801123662663261558060998090926421898789545574400, 71245752868225700219194974670026526938072593355250959373353977496351069800422519185427345279209385741070402652563583455652911844091730497096507480883139482783029422483922762289397291057240338075555434400651175314906461591486073425914955607894802125150447611103412860955828386803739101914524186500288924522494905474539095290689817451247530383899223526020229230667682404076154359122695012272400656183295618248291676861615781476286837099888046535717599585378764900940539720762758388469294719807744738147714406620774786308918353055727486345387329362444800888241684012411973177180160, 59371460723521416849329145558355439115060494462709132811128314580292558167018765987856121066007821450892002210469652879710759870076442080913756234069282902319191185403268968574497742547700281729629528667209312762422051326238394521595796339912335104292039675919510717463190322336449251595438446302576003768592478062196713024934292017489747146461729279640111457203066954684824523789716650455558264422542573188057246942019842227214704819390492731320481144791040371652776675694618188908020813882385547187663265952863821040067531436351912029030337964329655251905599084505769128755200, 2898289515426966895256487457083497149868708541015822934397281649025753388675556064820899246571043273170222221648506364642946539910980819180559249893545662793223880175897923777129496829275093079308251338404164645468491643946223798955127963871727366575154487474713727969889691107466402333173612233978750131654595217601246754258198235176720929463373368594294808136157029531083372129488892042079486696849040545862645772621345019231956939680703286861641604054806420711423823997569714189127114698191939971669668601742104202034772633089180041090492734371777426866549756371822182400, 89057191085282125273993718337533158672590741694063699216692471870438837250528148981784181599011732176338003315704479319566139805114663121370634351103924353478786778104903452861746613821550422594444293000813969143633076989357591782393694509868502656438059513879266076194785483504673877393152796796858305653348543497576900316284552757891257970333830093043604759857796837311675122406600905988643749200519594466304129813810906433542974479275847056523532224162252922701983530447677061032201178580329793936859873752501067759032311508596748713887349601022960987771235248738850339553280, 76811827311055833048819582066122349355109514711129940574397256988253497128580528496788856629147619002091527859795113413125795581911396942182172127827134754875453596115479228093256454421087239487708202713202048386383528903320922912314561514761583541177826330720866990718002479522781219251595627217966856125886667356738409361188172234874129312947871239869976122402793957333101906791998060612465773691195946369015517676264958867730453327531190927975867186930556351353466660850982218409405592616141517942768846611328950616201638163009605405386798168502382978527431330471100893102080, 64102623999927029754510061845036888169541877615206266832015102148409621395953073902513405713455319722759958636616453343562711047223158559236571183971678883597751732990091964507778031406970147929959381732877554873177558541298016585035461360749099307915311587594346727761038301147635051331949170912602245631475477725716642233542930587625065731435512151362952629406785442940939261816355209917208355636150840699941856640111527597984476167887448534679874425893084210131663174688370102709454554634677081812578403853725060849390556817759359958638363015460388833028352270511316706263040, 3945534353186771054546020059691624375884354668955294173673386921746578444167265484945891438786152936496467244010648892907935594162174712754859684168556863394927013535861727868177370212887496926687519139395272590275057837526964609998675978661175230385968414216504722309509872033762299516092110787836712914452642878174107294898515841812358983225701037532230254618823701921258421097448282821541997167105869279457823013338796775337491266556970636819395246431769936565874557700965547505948935496338269306046052300266803083043269811227598249141084012952366779700117379440728940216320, 2201493389541256665456060065050337480827794689413112131192607988321773069063941088345867733286316370471559198513640982471916031726394600816009409872138460750291049583214599483447694216758726090703353828178640136950158938453894328370540332838462151879936820757475111925274488623804308506259581023973223448485117499645007065420295814499694788112449333338416970082472184423357238117318057397667964658114737775605554134083601145149807443511193601585395947789449812949985754159201062175418728292653175273818326053039184442029667639171296866982770321255610010608213746435166571087385025271709190501716456859526027412986133784701888732087509428401485266795611284837290480503503528164631854646480459795192674179961832428267573453258807129720010958749060507069114658397280242991201801012866198560616207283199253452545098742736046344605613920012805731314797724775337073059203707656408589024109185967700713862640965486737990072367112367343746747087312982756676077979056590405359768433143706973705886143524922764204847080052847904990292194256946683707152618727191492687256804280877180150106883728680880002428854283816084479762744312919820678243359061206731398840320, 89035453913916423022279294681605032443966726380006080544684492258071144100113082311298024854662449351789226649042115521831317706065330765226780156729722761007837599003584218433418142595330859396349481115775937908792063302027995103901531050139464701188745855223205723235011310821367879375727084555832470431075107278364015516399765431425299058212080773495987871448920334892536901808543689989557277356327095965970236823579420148339442852008036652809426179956804428540993134984128117464977404408569086351333524369611713346048821348543061700734634821905656826446147376609682574540800, 94963610760193373255201140288061965821343886159942749437477357147235843478570394880726340890943788495476484852729749114280805804195282321871166076838153101019999609103053056886652913645091339038433641984205100018126057566037407596309663920055252307207556570225098503184423732059937303271813696571681371867148659349556288789978989107861933163948863169413826591465968225368569778353872757513619984507350013460289966772292692054579447945971333980030590679252775584403996250962505878987849063816034800107853999380358012307447399807784038988676472519896376575935887113999562630496255, 64086977765121091987911450651030288977896883258941876725392691823257458930393895705319724140178908856339953765091772734984833890511607873720526133646081695683766438449454890559887433888930858169664053594792888640599287230938900642495789537131635529709816027040869952870200849768297088175656288455780524653776575216778522279940822705505100482739881666836468449368676212809871594603917273459439602274646938277750268864978093283544072229445027023854851619157076154959037810189966336730756438721429310945777037676665853863858941625623682651525354863070595465784601807907598085652480, 4085764752977589859776019987906797700208787749178227190421317018736565179398403691149658679260889085474913127559406124572088196966675641160590592043128354750247425620075225183207827093343645658644589347047334170747815914998436481681260670195525727533003087146144472466376305421038387635535997291680083015619717281375427437013165090080480836022735959754877509080756421777526001158975522537524138023716556636432017967658919024140221662388707304128623742777623303974709012150493750333098349748870907073631343821141391293965456253784998836519306389456726352944942206828881090816116842400102923242234314011464371489310690011892319669239559313419136825334443128699555638933288273529044213993206578996900323819602960614712200716061839496472704670525891104808993832437092684182141791071164812393401647324751641465566200093607793788184927110000941509810190869907686407067918936281413055845767860322221031981662095197200428933552176035199026018417909655351497206828799317796708230817984449604021058711507400951268224492297634796851408770587877572845290415284113785536411651139718158288843391063601427468799953920290968409389708687191402424380455086697353281353547775, 94960644542017428468769276226680106929729567403545303556192934929298168684086672241316250751871125943376599703424780721048241538595842177439035973230840175380734669038185536355287257675680127810360287445725952005871710906620556382890420781279727336230827310554323600853454548079194505625685812922124721435775930032142863884994710837271265854065582793517224703568506952642624878008736673647544056537646256200826855093052201836346219865480413459170101646595092479569443697238883339871592576996162971422626309871019732728501941754735075646924511219412274140324405830349777115545600, 51950028133081239743163002363561009225677932654870491209737275257755988396141420239374105932756843769530501934160946269746914886316886820799536704810622539529292287227860347502685524729237746513425837583808148667119294910458595206396321797423293216255534716429571877780291532044393095146009858679005428297403464282914806512954855977661097139635810550467018150088414886636134113689805714963940644228229762119864106455340925870995975270622161599421528838884456313255721301604673412571709446562577034116528891281123930013553266440502501849448562829074189022054822059953946452033535, 570465267396871037025331092651137792104623195168280777530523508276426081651852590839763664651520362877629380074332175883650050142516976312988120398474525002864734897897295591617696613032886374980565305059439110632713920207328867253609980366922460070645714054367341438701597360673284311376724150159105930482752951544764061606832858502896125188338601694773386795990376881148465967540572123835974284403031345084861833811436237489782622296411998243149984509593830750967493098413832068940064577575126814914728478881981830204756479407297995619313573417930342837442287874233972822317725688415450901674235949599001898888385392028969276225734055958805796572319352960351816617338529116301183767859939302184507012585987061531751987750184256406053559414753878438882248704407638491642684853349261560274558131593507497422709277608539885337812888387595343259696933249200725684449976687065813248834647622940578247067989020057266876756898916467481772138496560133687965425992477670841308825713165142792585325001312190710958886045509536693463428234413756336704594134548720538658300093236219628376215520694586361373969452805239470915899330294225658246794120631551446447292415, 88942708649422760081631087082978360535170927706693574210783779245302319991675464517223756078772175967047779537949363318162743416788179379013002260733129299798454434837955484872549998696794056417811617072947004640137071569421715942334966955295569425458340911624014883939974840705928954501377378994122240149375112743055707036891339505170541033159283676759396610281648307033273921656966527625012453148905611673316221041397042274044030339685538654450134603628823892555112755292140103127003997373029368030957904306773335423037205969982732701124480037557615604225977411137484085002240, 83120045012929983589060803781697614761084692247792785935579640412409581433826272382998569492410950031248803094657514031595063818107018913279258727696996063246867659564576556004296839566780394421481340134093037867390871856733752330234114875877269146008855546287315004448466451271028952233609926698001845276397330823230965307752974322489013772813365947271086101823929192360121126852011618360856222416583496254100592723077350792809938963820710969989419362572288007927027883476924125679881334392458221603786218267193172665645291053313300374353669018142817449269418942515259260272640, 3380942800981455759976383116677592706102689592985756731696345888819745310176037555749178475830439216282475283452123127341323656250052349963076312014125080615433853545453083911711059077241237782220724877475826389271103735591698112873711659703575197715989077503682892310451551925225835590591782125460338236644887379852939021128275071811462472907180660975558923227535998415093245985324601809924669001827289077837416328418319670042121573004521681661160123693833784315982740827635683519375963526918500456607681906876639315526475188704947328849260198762558831184784441484608418831551214332231286732001423535611613746135477111573998866786802475690472149710812373142515818912119775993215820497867227344288216374517310491332949419199871794444596943329005198808176590943773568550161516643849491016918445565365741638450748609364016686101503374495594303519624985029036840160803148707579024281646975854369577967030418977791637905592267113754257333402346792018337433681760691605287341297612415929158420537524021318107476099234132434942258342277004629097210855660123586683160787185724864290446808210881445030840340907840995991455453774417933690480815110695079648235094015, 94962455972964570323078811531340784115448235346383438445526933230328809779954594463856763813900232845422331092313311037526143380183286540451023822762023641419980433963295472557647963611198424743534855102812454608775128713898022772764767736257147165834936782108995296933435729136136672127137955608876874370965383050410604284985109781143429096742395236812859444269246661177553061425613671428353783542045497275308144668160898152824527090207693166565820139820754799487466480428631917472744647113054901279817917966534262372486147128551296086606580708397777711456002838287596168151040, 59356969275944282014852863121070021629311150920004053696456328172047429400075388207532016569774966234526151099361410347887545137376887176817853437819815174005225066002389478955612095063553906264232987410517291939194708868018663402601020700092976467459163903482137148823340873880911919583821304808558780287076853916054789825011100466512441205047229733275033531597149286405399036859167425579780317914941518035477552484528731009443722212311349232965806560605997049890426992853630477907648387563845605075971252878486075426928589330218013239805986602365237661700713973681323706941440, 88686119455760116418685411177793437178121613603671767136622919904312008761984281694360080842349183292269928301889043989067947555926685358364923374640991335339291833196133021808156002930627295833634108446643910938867939168568601816633720782744050562036234265904769134210640543990071069570681367415679776879789092705430279378251329105678617707988801083932735590021868593060696740656339791973314622975753113225711151254146553678489787658584444300333535586715324079615714072408049442119863588258419889244413380337481066375653544615213187649685725336755164810187000484569925245992960, 47497168578817133479463316446684351292048395570167306248902651664234046533615012790284896852806257160713601768375722303768607896061153664731004987255426321855352948322615174859598194038160225383703622933767450209937641060990715617276637071929868083433631740735608573970552257869159401276352706104863083014690052713504843007871135146248263757547586858389254586046820166400857716869333559108432819925445963266290936608114135797785754235303658578025610795609566132488318010175484980496400280764970490078088413504936927371538922464217832314313651393158427080286033088909610875617280, 59371460723521416849329145558355439115060494462709132811128314580292558167018765987856121066007821450892002210469652879710759870076442080913756234069282902319191185403268968574497742547700281729629528667209312762422051326238394521595796339912335104292039675919510717463190322336449251595438446302576003768592480125847225273619329021913902386536392285200550564438536952345450006738879518581583000783548030829416696012151912108073730104251035769514974375612935767211622431584194500476387152651348452909330416296368168830520163262385283382922041963550332271546876475195991592534015, 93765462403093232995337882211565299792552458718943903573620855909281173630431589809085732425066391973603029314772477908928606459200051462129452852555989282686378971450649630037693481420707811301780547300051534610196641664948232343796299887178123763439397978781938527281871286708753047967562068203054214797774828579087747971329487670417958335904732707057422789220447261297009459553293537869216561716032516208242953204028782422439792862898217343066508957101580984573357721886331223125478329969562398372261668905326227200332584080240025426517361826623977329792689334149377635123200, 75698612422489806482894660586903184871702130439954144334188601089873011662948926634516554359159972349887302818348807421631218834347463653165039198438335700456968761389167934932484621748317859205277649050691873772088115440953953015034640333388227257972350586797376164765567660978972795784181339074431269805208314980298546547088501277799213532039571635349548821226033924636614834489730957058801961078515548488368670161508355535842833515007495762766551191831516342089119825539285337873446176142295665974237404245091489122317518876144469348632817876648583443262724049482716817653760, 3157007140452502237015867345244716200137457476872438503525588993727067906011547499169677330878236557851807839652848815599277064637721966367723859184824199848500255604724561879297322069675852559965876961783898905149139968350360932758731808521714529782089762270698720593201875565231332893340323352251473325386986328463879220036659242042618950862209950810195671453635150759857253423779949782389365406920425225950854317514649006681423586265838504019562983188812938689551199290608043770789585581790189352563370973421234815141364287554939195210978675330930493202765529314435709009920, 2933104747421207703203521338990537192151751169700367642569461620965348072304506307598207017307093573255442284726206823120887665917244502356200750927598030767314085221153264981283822928957667319954040965543058740567130793089471771238414714594313391706799214213163979578720207453588238450391933230975778898439547570323199737693677635772929200337562835956046967650983786215561439502717114763718972378286634896855904465859889775244700642799674179306448819467630658434107138553804898019542838310264599255027805838356395147127317113313285181029373917463803715346470111195199447552991870986911881903856900364998323573356113390432582241598958297186180311223166845520767119816476032313070607034540007953802810398031035386322026740500032726399335894788967111006984207772008131624310228466379036914561268048612105720120460309344549767245822913098693717626611992106110889672127656151915483723176980528087399135732127889592631940739250020856599698460385798036394552184556052868892506097406168093804548469306424174823734295675827728460016765305963568467232326667825169497230359668162101755141709377404105856592148380076988427104991823725737280344748364839182274717024255, 88961456959725678273734777486216369407359140915068270315390661660969455333908459520518066270773432403221099412945652093709027477218228536187076503380878173304648101812843324566983305129408429676168392323792306580187445874743493077534457939311864661860873942214866938367780064645280377791407055802007023028585951482126820176791968574247430594864292464869216176534304290369780620021643454656393127644437756794197568143772049149594510118734632176311813239896026133499814867054634435144972591562155937799447728318147536210670160806674884975773308955348198783927730498023566994309120, 64086977765121091987911450651030288977896883258941876725392691823257458930393895705319724140178908856339953765091772734984833890511607873720526133646081695683766438449454890559887433888930858169664053594792888640599287230938900642495789537131635529709816027040869952870200849768297088175656288455780524653776577280429034528625859709929255722814544672396907556604146210470497077553080141585464338635652395919109717935110163164403097514305570062049344849978971550517883566079542648299122777490392216667444188020170201654311573451657054005417058862291272485425879198597820549431295, 715552552253824816049332343487667689128643402102283820907780520746344311336777921511196569720167787325432306037034468295511657686894069276216977909601047926407176311418469331494232235044167137173666409110078149519087068884525848854991253481805402723368964207130494254588606680899520054171307043445265057370864808797925373400345232991231688150835180140032475501775452373013060789780301439876937963357928200080828462140481837410108353434285392847072056634068885372596332474164855408779162367600652139599297292916509778192310574404565666734217821755957945435483765400436496100161862538549338809641463418517206015578696685162537261161627547527612978223501607779406559322462271620988857086122062983279401067762585250083595550120857649114684406018197704896906868187018535453549363613429394781110074558832031641496605090829847221799881056250267750641693896505777204542377487422512865650782747083395818952340828400219473418149162558670810357838471685483470655364761629219607669674963950944852061339718080495310777124077221491338905980420823320628877414617604438825630931521189621876912472741330465980142890829849852842409905940548260115069628070703134939283455, 89049945361493557856755577118890449929716069922711159659356478666316272867056460091622129350895304568155077760150358053654532438764885669322682952979190489321803718404463708052303790079477234861746022372467958732019405760247726222896306689958823338021621627660579291874860759276905211387344226049849693912590731424505938716322956982402604999626580319861065797054838003171962369143559672236035093391521024561820553424448990680165900649826274311975185216439557359207033219309490942894404308000221860591701687477697763209269867826130757760976224651332863209512376321018746445496320, 76805759017382907836882638795509080782951977102622188695128362679800849457422989051278137871350110880238327707018536852924824412593458326092012831897670143643980283616360941815348089537100944761573401061962264666657079248941410506235499215587227112004059601012716808850065522982024961471730949217347143793001999745541479021220335772465387456107336977641502337518143781184720538884952000689776723486326172261161898700248255274803032677800380416135942692226028601350880194777661035089494817153526274620849108857043187888646717538704634009862491720772267477938969504974310452756480, 2253227677787641200296964122710864715532932543077803997736392080952833519420251739108410150341719425574574732880470331772100391103455084047053463967719841999732138226057657877316230251477385179942541726161413938908364248540916722781633242916454350008766662075744364060971946331925752318681037859508746590285159341429705154532007777062593560055331503379402712804029484388789431072636505806610750253859661132248021173824964032623061547985416096739121167749093270852054461999670850499145966964227110992429019786776061693109275532069855882120192948284405679178177942960724394032713393566187785559695184138928876690102663959372177899340863142484946003565142422867124497120445538399994091076005473715032241462168286089717050228918539098129445518074733067342675046369580612098011130775817134044093234237574289604089395947679431704623433656693205814337887814984117198059157206684044846354775136330684910020691604733857234766803983890434462732979792864784877699968647379851933098374135101815271187465807895081720555572922507425546880142413276577368633663733467192347692420765167207172375967933958048395597191152026199688257027197553206630884232870417952712159133695, 94965354262479997289974068018797867612598104054924454268461330511977835533343270019921584713146803888695501314534959543890786326723197521270204382011917187082773657843471370481425093108027699836614163354150858773420597205541968996563722864221018893201511936596470010661405618827244138529461383907680319067268507879638988924969748091338890285025295146085875029390430194833438154892616867877649346749084282994478207988334812259189818649771340698398969728982475567325093182131181053000053740333963018386846858835037240901837294706307497759052810986921777838373021013717887033016320, 87851208289335596494241720068379063815566075400289919956466427980526644662760580297655854139858448303116759520804314495447014995253735391602073677599392044525428207151399551937577128426050260621811193199761279978146379071793374393673779896714033349632127457962151014746314430082214751970120651308028087139280328423100382267676575888200177117712485813433488166792177682955610401525020552325781707741593432681355131207658506968665209833596281024027253819851906095409650233004862903169690467879552725415554250003786598444661943350738293340629519718474911017492698040006443354030080, 71245752868225700219194974670026526938072593355250959373353977496351069800422519185427345279209385741070402652563583455652911844091730497096507480883139482783029422483922762289397291057240338075555434400651175314906461591486073425914955607894802125150447611103412860955828386803739101914524186500288924522494905474539095290689817451684525377772436103208326634204854556632526312583203129629377120923427934756632975761018352409011928546782470027781867127776662823248959614551470670431961455041729193603770233582032812131785095453122695344502795738797920965321597373579414760062975, 94600169783536199461171750599205346971714646778756460578727273024200590606370149955754151408078852436276053314607247741945775062694413938053453916525330433570827448941308232085506776507539038108621323685511934028091567258404744797895376740773181245013042471174656080937199517747703371836709418258446287333074779396862524286905321006710780561379906577685911304121304954191916378050214115266408382662197282131719828173317100796660561125104561652290772393477111957788643998180671062843727060897965075570867966405114434660996314129094694434105682330678627517645222951617620386775040, 63824320277785523113028831475232097048690031547412317771962938173814500029545173436945330145958408059708902376254876845689066860332175236982287951624479119993130524308514141217585073238777802859351743317250011219603705175706274110715481065405760237113942651613474021272929596511682945465095598876718349051305887567956164281332975844041430294602077388969431047761418475245284999156752595242029186636756982230632879001113472027787500342385797099646614509234125767791744562929404924068121812042801914697189273396925844851169928125180820593559797493829537871089939168243807263129600, 3713614584735515519978328084854298441841149612460336623629916942917310638827348430305828465872059883953920360376001811346565438419688610876290323879223727057742672967880208459683238406060542701181153793038986212296846699533845881398692399208392671384827634232444133569419284837135544627047467424019266485726162516683810627086494720361579344379753464476360620273429090829914812844659442880767847998542189868137170524872334855426845516380373840328129674202425594864797969326593801601656895949599273545499435051059333279917233689373133099558232259411331780497952197864036803543040, 88958354884228697848229698276984959726815922062957964317406189570454482457234642714417437652048586833467784409474043926740620573499730064529047311058726487712439729378592558820440596214833346178106945211031670872715342879780831884874638778913033203663836472177491658830812292085266917657670261450943961127074013188343314741808410382866351041780251155725441683084287539503716105920241595956756470149404056454148359746398406707625408996389165677396645320246418354671410602243238600385739108890783334062165954615738297210991142013298458001859193562598595052168943495498036989132800, 420944889868328197570719177273361232597842061492177484425839329635152213205632691617781302848152800507748681913597286758366362110321604991193008041485815572033673217010264077054833839248371801958663259453937784427832588231843530919202217487793862007812095397583153269228308813782362285812271536452022945094956532899155197124320298596644937507215586814158849224560615483147427947706969216696951484079081728522380680583018240940732412275766688654588595263199267062055970436362085495142083479260116297903199134200317854099790151928521574065989128135311733628687055474192170419467921033227193065659305098664437190779379524574057686493096336792414257620634338793071898812087921476083137402812632223385576246372381590603302245828408549733983434980256394725702071533490404549498752406663568115485454006404859155758515936354340907726208969969645589140154715548392024675852124138473654359311150439367724480108945854740046113028485647609586059117252595223280496301207306026365538541665973900811580013403739503539419498764392877734446792966768116730978862419724726006143512454266329320746102262048504176305349865245301850667528755271389400564192044789173705506815, 94971060269963494131049104228479000747611908074864579169863425160224354985327225020924200858538490630139555189533830040796177127723647264757966108035145105106397817357567669518861316804910335176114051473973341972566363298465988124667915772399891356454456771993685853313346339156611963009035633370949600813115284887182371184939504764536204499457254342467124462597760276718461932655779410887199986812941892379094270149927205656096486407662271776695482982643311875066864949178888771477983031059731803874068713712179916673861265909269736825051538863377537119939807373760135839088640, 89052843651008984823650833606347533426865938631252175482290875947965298620445135647686950250141875611428247982372006560019175385304796650141863512229084034984596942284639605976080919576306509954825330623806362896664874251891672446695261817922695065388196782148054005602830648968012677789667654348653138608893856253734323356307595292598066187909480229134081382176021536827847462610562868685330656598559810280990616744622904786531192209389921843808334805601278127044659921012040078421713401221129977698730628346200741738621015403886959433422454929856863336429394496449037310361600, 94969679053866298467138083558675234393501423768450501316746251455688491149727934326237059648741296617329685005506325674481776973513220937961325372767617712251472921602171343164561278529077633764568443635444883737852507220416920002388726219229608736381323299933248685052360688600693561051678374572301084200033326960753219129946825569833680026916184854454202972813446248960579192800410700079332569972087471059802286848906824714781777148807720999806247631558744356129372576996705587794939947006583616683823405215395649679877799276243936647689865816463120276251079814648737866711040, 64099657781751084968078197783655029277927558858808820950730679930471946601469351263103315574382657170660073487311484950330146781623718414804441080364365957958486792925224443976412375437558936701886027194398406860923211881881165371616218221973574336938582327923571825430069117166892253685821287263045595200102746344652705079873615312610243181477568769905911634273854172554368878522056257925107691305441625799119295890738967498892222802535984975624892162414827821675845357575989917093230815346537963252223621377592314686186544316642517919647381112422571844830669181697449011445760, 9745314011399964458045053531429852048973087429912916655565130102396847995976599005180658561797830812852925151299332366469445206795522901048449541569588135724907921807344465579366713578133369618591822998049612514114259264933491182745886664264884734054261774111214297535405609058576797532160, 94969667732422878830548648963021105161090682093807762973687913966307049642878759812346181442103614699191899184325772360003790087003299410692500448708047815588727635571389406063296524116980644408736102587588093096584360859121435837452011550760999862446297615736031986951860806219087672511044298680508883244188392879389045752446885576434479006649454776683605255684066625782235891654055218843202509178309975803086778789062395362803787728653175501635024390976083966629884934601769660059824692782198745875307773538186731876014656924104376661406427725532684598392312178867925113896960, 3942579456454245904703590593963894716680777587200586635447302193190345156532717359426679506351172302534367915886233814153358215072656095591554504620813834418407359501776144438076468655573275054446505648772915219288857539405597561516147508354259133344264838742946518079040570434625390410598303029491397493673024025726197185872921225803013218728846297044591844846928249644837196737911962375117341354606261929902559549676240053689615016300316318235012558097034396128462583207874403173303225280956072675294654062920514783856284631003784572934461273383801082375868684715798581739520, 563719397054511161900021534239354731125520101697522357256480811075580756018002936926072834781611523361957310520498435456773956768621298791366805117625784244502182494925335446485022213269299440918014466515852889280222932573697740017372241637628925740538400934253837725774040759146667348461816891871238773503121387592249886110643878800736865065936888816930543200055743780640249958413598057231777722814637904494219381199007638037008629856088232336075573023474428085604810113139920303057437108303474945753328698375504936004771643136866248391970530227712015468982934686629300350565863495589460597505193090069114353181948302053518291723943353227871572910210276313789529810116659740423563094767511870908339621185124998768321501288310205163727808388805555822094576117894478964103235913100156871503969877556942565688855742755481196189994478512849721671770478258091027187036559288594503073842734943902371351216930372708281448957443609655088350653586022894312351681523264156288724527649150113803108040338909250902284106576356688465593486066063431190068025157739239567167921531136374825951493648335764837276156426311028453557886546913525426007303465166645769342550015, 94618918093839117653275441002443355843902859987131156683334155439867725948603144959048461600080108872449373189603536517492059123124463095227528159173079307077021115916196071779940082940153411366978098936357235968141941563726521933094867724789476481415575501765508135365004741687054795126739095066331070212285618135933637426805950075787670123084915365795730870373960937528423076414891042297789057157729427252601175275692107672211040904153655174152451029744314198733346109943165394861695655087091645339357790416488635448629268965786846708754511248469210697346976038503703296081920, 93781108637899170761936493405571898984197453075208293680243266234433336095990768006279413998342802840023034186297158517506483615911602147645497902881586470600364265991286703985584078938747101062075875438136200842774912975307348286335971710795587541644893539335415302172708738088091011123854950659875935775473729024375355676246558548113768344525700186023467862023086493767451643816568606200960578716530960989075091909030146856021171519601844366013019673719175446689655568837429720384213441487316364403469719214291188988286520123555750727252075351664956777735655418509930539253760, 89035453913916423022279294681605032443966726380006080544684492258071144100113082311298024854662449351789226649042115521831317706065330765226780156729722761007837599003584218433418142595330859396349481115775937908792063302027995103901531050139464701188745855223205723235011310821367879375727084555832470431075107278364015516399765431425299058212080773495987871448920334892536921404076932618927025147728701572528654912506550635803287782548490567774899214776189656395062064764368709810365154045096694637259800458144433396634508557896220471176072633429924098431419434345846292873215, 76810468737845476658087430587626841465820513754001339407396758262480516306679586829883471832625788825557229318128715675767369200720813669923181240678747155346019272421646775941485924969448516787827276970387171434205965547862823119908801298528518668974744227054863218658016593730074594375506520202902741424494577593037604061195373026533011887067049330210152663340067023375533815768832194919882013697764199054813251595530865697646631462091307655364810774613411689106529679669958748217955980491326321585069657821060696061982070490277056121990791488281771175987584688342420370227200, 64101469212698226822387733088315706463646226801646955840064678231502587697337273485643828636411764072705804876200015266808048623211162777816428929895549423997732557850334380178773081373077233635060594851484909463826629689158631761490565176950994166542691799478243521510050298223834420187273429949797748135292199362920445479864014256482406424154381213201546374974593881089297061938933255705917418309840866873600585465847663815370530027263264683020610655640490141593868140765738494694382885463429893109415229473106844330170749690458738359329450601408075415962266189635268064051200, 3944572030496101944444079429090639620971312324322535013714700324324050361987431804221243874583189894784672443663617162279050240818844894904741139105115647061577700919397074260673245184643401680938530071568068082482617127410810590377929158829420945908785257453085383767019869597261773562195659984918765722381422345820711625862360064062392785673339984669790059617741929033258198496476659934008041059445427111831978082295806001815752963500323996370302900645262948038287644716597824536157520098901813541431639268804261512620337134473691053435058004377837440991466590351093126922240, 8644806501078236744371962878340239905639647112584050808903804756462911718733060639817672972178548772300264311162058706636795191275990940945398075884808110954046371011392425983767740504114404187342429638944550782053168770254581557921912448628416604314465080420762183628145020888119695017915969757380571938262561427254078290019902124618463432206701179955754574164711109476019781521661839615560666019997104579326187989514792145564102856117456465485332129189998142517653253747001621077563894494053794530272320130254606572951734612892533507256684850424651841985567766554328558059171006413955638977099036099690015136147839326378091146240389597709374325666262235584331493329703717353543027322960464742258434317566228562541723064008006171346692992028532211640802719483877078711076481499915916837358623934902081410294555768024588633201333725094464353388171251642939490021792817999522447774067425481101996624457998101591376413724334352653615116255073067400343647298268419094185717034483792996705909328758872965977730548484919918512478029956853539575998784200721237404360479461395807182600214231527921775163258981441286330357345119119183980523417676594141588860436480, 8644806501078236744371962878340239905639647112584050808903804756462911718733060639817672972178548772300264311162058706636795191275990940945398075884808110954046371011392425983767740504114404187342429638944550782053168770254581557921912448628416604314465080420762183628145020888119695017915969757380571938262561427254078290019902124618463432206701179955754574164711109476019781521661839615560666019997104579326187989514792145564102856117456465485332129189998142517653253747001621077563894494053794530272320130254606572951734612892533507256684850424651841985567766554328558059171008385273670812771079925071801253418278693621071353379564967204194374442607624879295933864973487144489638971471359242451705963890039694407690903570465503005559058923360054555774919604235107821993285605359945271571438729575022919487655628449937284952843421724328868392462021634110817438349707213423389242196166284872408319461807318992368098559817579952256879724468667067701462187951743913223330229487567829335945488179669477377712107352132153448941191008491363949921933583081979502557257981392052065379199284895222611346452886809407192079713420453622790975502453293952787091030015, 9019518416950528558373478086511232658951474842525520401496114928154304263954966638953020103274038169821978036310387105187439981983038679543190552246151273693942430142430214083685203206060500793611640634047888641084801170845605063334103743639179436252101154643375533557849579891726251950145503455218296471731646666839464497491059816630362608960952711557746015324974536702156274615602747383994378344632350404861477003976451440943244645922015508764535826952101972246067165771712906837449044979367272090495929966854791198031799604083890227095060178142091771115481530639083239939604171858376135880510158859255101769195774267628222204864584015750652301647491421752654424079458790494213503121063472684550332875566127637401801770617063652881253075191320801179189274392821214464381947103381712783004818296576474860967035461500485297213084050843043774899787155536152239750748436710749156435271287639714150266837971220114704021857940115998597886335182473106857729050596552204560432671850859146400766446254744220813814667925606050845940077783596502872120220423448491677528343481983708131524476750075111369081028555067020056556680815554472367455296546992571923541524480, 9019518416950528558373478086511232658951474842525520401496114928154304263954966638953020103274038169821978036310387105187439981983038679543190552246151273693942430142430214083685203206060500793611640634047888641084801170845605063334103743639179436252101154643375533557849579891726251950145503455218296471731646666839464497491059816630362608960952711557746015324974536702156274615602747383994378344632350404861477003976451440943244645922015508764535826952101972246067165771712906837449044979367272090495929966854791198031799604083890227095060178142091771115481530639083239939604165967602695775199944250444345246987817159478112590204469853275700656803728938684952675601740134848760784644397972095364196086723758568886817283941655021321625847654863288649112258690515712837698253082536406318362903587310154161095659163913916011340520049347251419247688354738976314288026068693431155090035186424307458486069193854642429156672946050401193709576376940951271276578912555421367200453544527172187612748001263799626359573112492442395063548904420753926000777557792899646517226917042635798421886868969164224330795765924653205244203174276524757114678008347432241583882240, 9019518416950528558373478086511232658951474842525520401496114928154304263954966638953020103274038169821978036310387105187439981983038679543190552246151273693942430142430214083685203206060500793611640634047888641084801170845605063334103743639179436252101154643375533557849579891726251950145503455218296471731646666839464497491059816630362608960952711557746015324974536702156274615602747383994378344632350404861477003976451440943244645922015508764535826952101972246067165771712906837449044979367272090495929966854791198031799604083890227095060178142091771115481530639083239939604153722238921548907719076308073836178499678251129656445827558060818471463606991064467680276770270735586538168942062729457755742500555302707628821718378231723022514472873864424343768531115249654591516992248794397605654039224117492225580030918809092225259816164093020162211571734994421629884511523852263640507724548166619995114097474119412028015560091548020080938921938071292703363297952575991022478035203524090324135863717852060547051960747786266515883867189057354652260688196204943878477717190713359061171365558356948258798075407863556845869681978104200949352284102802924623626240, 9019518416950528558373478086511232658951474842525520401496114928154304263954966638953020103274038169821978036310387105187439981983038679543190552246151273693942430142430214083685203206060500793611640634047888641084801170845605063334103743639179436252101154643375533557849579891726251950145503455218296471731646666839464497491059816630362608960952711557746015324974536702156274615602747383994378344632350404861477003976451440943244645922015508764535826952101972246067165771712906837449044979367272090495929966854791198031799604083890227095060178142091771115481530639083239939604141013035610420104424766787852750717314110614033732772085175905978627587874363609873404825854578436307206599718884069388192657965867064324683220774522775851744812609748477160758290108101132563033768171268469904092448068862094585898300930764796607991997301420966499899254607556619275461964865067546899030013313358535598227986452232472162964434047732459513057445925929556900540718322309725295765059980158418421250474827564420790801074801104043873219891106152246269399247448284002020728679836247330894220875427758743158024244772821063176136516693599872458527046560806523314058035200, 9019518416950528558373478086511232658951474842525520401496114928154304263954966638953020103274038169821978036310387105187439981983038679543190552246151273693942430142430214083685203206060500793611640634047888641084801170845605063334103743639179436252101154643375533557849579891726251950145503455218296471731646666839464497491059816630362608960952711557746015324974536702156274615602747383994378344632350404861477003976451440943244645922015508764535826952101972246067165771712906837449044979367272090495929966854791198031799604083890227095060178142091771115481530639083239939604080855945963679845724802746067405453520453091087481799426834190751964544922577801455837311579909269520943108326278264937537882512806080478201509274719653831541987890294246924118689446907049912030496308674987621809545568158323533923264145382708683914467958247588657893803079127505402710149008007422133497296290523688055693047807817726350257685837921345682335071137967815880859877603402798200098701511113447000766441200791689968154089899773566161430114255686858437271527094566464251626803420073290962420605638415279457989959525825845187909661682741379025952506370637983641585582080, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202464599590605276924442123089254099609905545268898700202930389936847342044264316038699649260792475501612320775654241042566573548837628208071675545879534847418408436587718171631806964756888516696467219290328890885083710880949933375966270323731031380175823008073821193918947685547534835811341728576908787399747652311058160216057744725508572354441507615769283538566811981870375573451473778823444978788680214203032204727286564700476661451651299697464222596960110867073602933519444458707786574646791853203598738493721408996699914711785745111315772942099442393687360670523712966697680895, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202399329822021054429227916409531398958664028039851634042699775548132055319526688566015665215490434718188013832782612569715625727152829921078374316008413166727405030012372010992263757250784768371747472773467680935915422716915229569807914617938690553595207374068861614963503022703063742273231944607300500314628154986441414339537823002411639463122542954135906469601201243534916829543100492627151563230373422083236994128032291113519120372784666019173299962841265832651195138384400821098055359701727016535108459497172719219776805358930977907249215739360913584140865763990146381523189760, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202452462640973237072197374640966630330153326318294628817414734520281840573730063563233703642585053436525511323823310216101335629833433487018754556450699388262253962436496577088749762847728823584810981074317906145110230888629453070530170855991323037862368726763209895843857776229810931818312082147132012303391279198060645988042073721775867200864455669070165644294048477344527020068701764296509743059017634763620050404945415913477420453989414539225908405048708071782398700958929979639749065466572350110188629698271678849165524223354467012624510953782657045561073662617549793065435135, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202400512612840155832454211638603069320927648385639758326204997245024084585333922142994329536652296592755980821889149269831588714947116600197955019745888765722724670149268716741247077322999585838297555236734097996443111593718994475323774534193899744646113192046780323966077484697766538723166082033767018275058333778831262611381167838886073011635348636226989027858203812258910257032482496512672367375195861139479564454558250060213306803681685464088214141172642060735198144659034911279404293869634897729041587894483592289288966198917116496654528107608323946876617334182940606071832575, 1724611213790540625447236469288960969953358925933451153692663733515218617503477137558049997768882023680246349800008083849026985565987615648917753945967386398621959170091051923693654239400579272624643373982783102800830113985862946175971485047491452646006154843898178944028381210066338284972876484843938006054036915287838842618340263391956223973473339646802312720343709175163371801126517653598930956527709894236500061282408605693043341271998066064040312537154097678904765465846776475153766933198810956996111036176217701989850594471355966548825364971256483696377419547665464664232244368984534740990952465316433203218630676837151942383558162507491123683214907050406620560411652415155335147162167853890821628763312423831005781951314373037402819720516857895027826966489209701716272115242332703679427017224153633442249907553179217181402099641886544040100515714704023825164406630435944292755308037937895831173567857619988801107676867438632779591575875649059693652888746933788109091747578966798982449761613915845520881019755588468238393348900173704917730372615927738112745882966129060955440041833277090424630889807310904344726760373599811770940130304915845505089535, 1724611213790540625447236469288960969953358925933451153692663733515218617503477137558049997768882023680246349800008083849026985565987615648917753945967386398621959170091051923693654239400579272624643373982783102800830113985862946175971485047491452646006154843898178944028381210066338284972876484843938006054036915287838842618340263391956223973473339646802312720343709175163371801126517653598930956527709894236500061282408605693043341271998066064040312537154097678904765465846776475153766933198810956996111036176217701989850594471355966548825364971256483696377419547665464664232167571473188889288370985780571727283658950170026555077781033005825702971497107694724847196075853581638473790185182406635110251173196798120252726296813372612568780310325138131483852466164765502678559167544042421176614562178972437092411044316973554731064250978546191797464614506721888665544599968389215545295340516466154657661053807038841356915882392116871714182810787353298067999123763013619081656528158089055068172658032443486683140927663352020154573652523175027767973719698736145421527377000466987555699672798986977515621189944255334231733094961779810715078715127896086633512960, 1724611213790540625447236469288960969953358925933451153692663733515218617503477137558049997768882023680246349800008083849026985565987615648917753945967386398621959170091051923693654239400579272624643373982783102800830113985862946175971485047491452646006154843898178944028381210066338284972876484843938006054036915287838842618340263391956223973473339646802312720343709175163371801126517653598930956527709894236500061282408605693043341271998066064040312537154097678904765465846776475153766933198810956996111036176217701989850594471355966548825364971256483696377419547665464664232167228025881311192793897886808062889246690728064444702763306927950293419720549641331165919515134913010603118851917058630900062008217346893179830025700987451527783280524294227516262620790496404148661139760441527666126545919164809572234861653254755038125095171780438220700182578325653896869273714981007348783420224202591077822874167280679206104358752868019367345950538615075684423283884234377557416494061981086085267744319087821893570102845678013110990467107356487040964239773805549335440056473171244925394688138830908230052964994956478497010652645001560384031225892635880781250560, 1724611213790540625447236469288960969953358925933451153692663733515218617503477137558049997768882023680246349800008083849026985565987615648917753945967386398621959170091051923693654239400579272624643373982783102800830113985862946175971485047491452646006154843898178944028381210066338284972876484843938006054036915287838842618340263391956223973473339646802312720343709175163371801126517653598930956527709894236500061282408605693043341271998066064040312537154097678904765465846776475153766933198810956996111036176217701989850594471355966548825364971256483696377419547665464664232161569183531100557750446202622032136456036524685967738542246260466859285270255665197948382976031042528564974891231669840802630208100686007342737634641258924900485370665545153949005804703918721046305825309348140043458194152132712594395262314606860598497260140169359855441972250727961077576584416918034784986638599622355108517867506584436442103597060479079931162326567940159159227035267935928294070139915889308389677311378648357962330058572104238381117326174500902869940624703091405935673908895087350195239317543705541998110390202818716586667777304966131626923252793044346507100160, 1724611213790540625447236469288960969953358925933451153692663733515218617503477137558049997768882023680246349800008083849026985565987615648917753945967386398621959170091051923693654239400579272624643373982783102800830113985862946175971485047491452646006154843898178944028381210066338284972876484843938006054036915287838842618340263391956223973473339646802312720343709175163371801126517653598930956527709894236500061282408605693043341271998066064040312537154097678904765465846776475153766933198810956996111036176217701989850594471355966548825364971256483696377419547665464664232167575905533988076095749424770318878147755535649187139088372132918537321428559516913126013974506052589416939177369029253242117241831076045997684066134987156033559791376266506629003818500736835486920687779975957233093862626154487665134837022433928876626806341756529103810318459120594029202850425339873619473090254373759964804329287541621474273089570116975019883421714274068279103023223631019876917703214497917317724394519486754389357012843079197849112720044164060088332537105573221339900707537163725295275278498255831778808093145258335948043052896999226269649857670389404318826495, 561654992996919360777835631760772729678296968215874896796461369152465833286573014147257662108639739512723907022991138418265493383559185173019191898111984076179565246964518825723987012831606276525266999189795263364255017964744637643515617735773078447933038933836571686752537941975627410814921460581359120745567577775732956408271733275052169586974298965887925088916136164477687859666222882529202635076625549657021498934079425974157528074121847502120912458458070907533883046270665834834320396962986107345952603865635601622886400454929032298522996900991213824827672771029996658302719615291220377328681480321627800941511473480559873264369277881945001263979082099416448849423087597561493956361746942212251226661001481446098065741058522088578436117416440207082998871923507431131345911075935047227694220818950490688384346482576296498704804967399787674103577848723566415491346612878614344887086505504266862686385605945002480654054390071318047710674148283971510928365160808235711158504891273213932321640561262528013014457523141283939165016228274658349380030802007163727123486426071717940898964161284747461361913880558450240332294157421767943506332416176543431131135, 561654992996919360777835631760772729678296968215874896796461369152465833286573014147257662108639739512723907022991138418265493383559185173019191898111984076179565246964518825723987012831606276525266999189795263364255017964744637643515617735773078447933038933836571686752537941975627410814921460581359120745567577775732956408271733275052169586974298965887925088916136164477687859666222882529202635076625549657021498934079425974157528074121847502120912458458070907533883046270665834834320396962986107345952603865635601622886400454929032298522996900991213824827672771029996658302701825590174686605878396001616222436005579347535118143197947367183281189679391536290578169847634533950775132365268410146072820799027881177967793065211938810353627940896778750938978020385416909810551864360810284633808619108408569010397771040331633922666506723279994811824394924705937638030143714823070798978506303700441942460675657964824711979741532823842289069892910353155128366083778887889184789540458190137025745062775027428999084794509887287013203397364574389667265712291294849101352406019432963955100655577231008862347670241740811928217403315024911601848694152901343414583295, 561654992996919360777835631760772729678296968215874896796461369152465833286573014147257662108639739512723907022991138418265493383559185173019191898111984076179565246964518825723987012831606276525266999189795263364255017964744637643515617735773078447933038933836571686752537941975627410814921460581359120745567577775732956408271733275052169586974298965887925088916136164477687859666222882529202635076625549657021498934079425974157528074121847502120912458458070907533883046270665834834320396962986107345952603865635601622886400454929032298522996900991213824827672771029996658302689951298029982322508530172504551348182567248642576316635721704267222678045987783093006945634432969660596731923174479570130668825012592761785041818398082229889789703816124957224078471875876853464625958627368422081324208843160890106078611772349166901808098788096092668331756860238647787711057974625357878224603876288099560194920132531066928742304038577462171296428294903763798530750800526072412015098699623879289953902380143920943751621888188623893266714767183815369890449681414435296028041919939212678052524729065364591200079490777163173144382932205866029675909271662433860059135, 561654992996919360777835631760772729678296968215874896796461369152465833286573014147257662108639739512723907022991138418265493383559185173019191898111984076179565246964518825723987012831606276525266999189795263364255017964744637643515617735773078447933038933836571686752537941975627410814921460581359120745567577775732956408271733275052169586974298965887925088916136164477687859666222882529202635076625549657021498934079425974157528074121847502120912458458070907533883046270665834834320396962986107345952603865635601622886400454929032298522996900991213824827672771029996658302630579837306460905659201026946195909067506754179867183824593389686930119878969017105150824568425148209704729712704826690419908954936150680871285584328799327570598518412855988649580729328176571734996429960159109318902157516922495584482815432436831797516059112176581950868566537902198536115629273636793274420469443279434277022034813601007094512497874427924456687221204548084154665522881706429637058508461904007873111934850234793258176219665987402205154863962911270036202917958043006367799875864759573337202781173848748911181227492938028760890951804074943086868891276974763169284095, 561654992996919360777835631760772729678296968215874896796461369152465833286573014147257662108639739512723907022991138418265493383559185173019191898111984076179565246964518825723987012831606276525266999189795263364255017964744637643515617735773078447933038933836571686752537941975627410814921460581359120745567577775732956408271733275052169586974298965887925088916136164477687859666222882529202635076625549657021498934079425974157528074121847502120912458458070907533883046270665834834320396962986107345952603865635601622886400454929032298522996900991213824827672771029996658302630582735595976332626096283433652992564656622888408199647527786968579145632357692661215645467671719252977899934926475196784551901476061661690466143578692873233391742293031886573357858825005846828075738211497513483547626008566441808281770560400703524882634266664056664596536427593306002517952701935015853206143052821120448416740098711812358316771772671190654134033364106108505090333214532493554706810990428846271753170444977804091894690750500933652472584563392273162313203690528583041995977834262969723639391442029431227947897877541447263345305160740881171468925610139735069556735, 2201493389541256665456060065050337480827794689413112131192607988321773069063941088345867733286316370471559198513640982471916031726394600816009409872138460750291049583214599483447694216758726090703353828178640136950158938453894328370540332838462151879936820757475111925274488623804308506259581023973223448485117499645007065420295814499694788112449333338416970082472184423357238117318057397667964658114737775605554134083601145149807739987228391562476774201690272707995103218256948066970079384976975617443871802156234725147285166748881106313537382159461205898519805150285074889632335394107050830422463867291808573632069168588071395174989458787705823933155235031109867799893547373047377536460199358557756121666376647380138486669656501225885076791894990222781129653198178597599109656627506137577868386769045408751260011732238394793827373018532403362466301195377364573116674681484091863658443955481155275422466031386030114623364397072229766785062109073550086890629090519991829468934134763718794594390905748734042305223979943840981630438580461498905975742089068459837508448956077771899022406802006081628888546107529189102664564111585357626056448830746373652480, 2201493389541256665456060065050337480827794689413112131192607988321773069063941088345867733286316370471559198513640982471916031726394600816009409872138460750291049583214599483447694216758726090703353828178640136950158938453894328370540332838462151879936820757475111925274488623804308506259581023973223448485117499645007065420295814499694788112449333338416970082472184423357238117318057397667964658114737775605554134083601145149807739987228391562476774201690272707995103218256948066970079384976975617443871802156234725147285166748881106313537382159461205898519805150285074889709129916591839748944332669900594391247360033607775778384717863256425977842772519045691385583344354501533277721779571592080595673162719159163414189444204207095168974857183359032860465184037187695574020720725059345599684049942422215297450772225158126284895408293676347466398560433557949465527301295071786980563367947080557127952358355144404956001099187395497853393929885752544238017765964350683215131096264734738943899043029185382575476516204874721865812993236310783925036396195599098785249695042520754455307682699582822998787617941303986520472554257269603508915885896527360557055, 2201493389541256665456060065050337480827794689413112131192607988321773069063941088345867733286316370471559198513640982471916031726394600816009409872138460750291049583214599483447694216758726090703353828178640136950158938453894328370540332838462151879936820757475111925274488623804308506259581023973223448485117499645007065420295814499694788112449333338416970082472184423357238117318057397667964658114737775605554134083601145149807739987228391562476774201690272707995103218256948066970079384976975617443871802156234725147285166748881106313537382159461205898519805150285074889632332405245988046362853134039118456275633366482388472607588361591005266124973163363918021247545520984671920744794124336369218083047093448410358534943203782261129564665463595488885964859592988657861073022434776842787229004761225865458587536019495675947046744953324104830497352451422789845720639248343039520595846475339383615438307773996960764206623865634432444628841589990918584252782044181655779911675386990824666795461556826544835384423968426638046116616237633634168383479004006407566743729380447354714938648409469913989087754885733873526807142437268547647500708876768488980480, 2201493389541256665456060065050337480827794689413112131192607988321773069063941088345867733286316370471559198513640982471916031726394600816009409872138460750291049583214599483447694216758726090703353828178640136950158938453894328370540332838462151879936820757475111925274488623804308506259581023973223448485117499645007065420295814499694788112449333338416970082472184423357238117318057397667964658114737775605554134083601145149807739987228391562476774201690272707995103218256948066970079384976975617443871802156234725147285166748881106313537382159461205898519805150285074889632329303170491065937348054829887046595090147630278166609603889500490293248299346557817392628820675414918605741322516169400811179328594976752329342621052096668921192231212829742343255945017905159799625909674141135315126009798564672798768375620664217750009274915948825293529579891409329711983844897279977619083908181555878180454749582615881211122582556490657951178824839124854070151380185482019122416641686650775458398087914384575734262078501927722878196966629854805764118667608171648333261058007843617433164946000230914310068961509306899612691749687664815888713706351238483804160, 2201493389541256665456060065050337480827794689413112131192607988321773069063941088345867733286316370471559198513640982471916031726394600816009409872138460750291049583214599483447694216758726090703353828178640136950158938453894328370540332838462151879936820757475111925274488623804308506259581023973223448485117499645007065420295814499694788112449333338416970082472184423357238117318057397667964658114737775605554134083601145149807739987228391562476774201690272707995103218256948066970079384976975617443871802156234725147285166748881106313537382159461205898519805150285074889632336837591086834087616778237710050764438732105020533914927488683839616056424985552196839146197991935615069736980746954501084151681371374155316304264818325725909045716591970634037317195564321466222593258368312899266529451943276438182380241479869821509602108163661411176201304850128153503971096199001113698345584382944690758713788277214073115287014442925835548776940663317501641612750778939427505826864112361415517431351171026976142913376370546080871585831642785760428856332282321440203475126592539664272536833526247407167780676070525241438822082137941078958063600090471009878015, 2201493389541256665456060065050337480827794689413112131192607988321773069063941088345867733286316370471559198513640982471916031726394600816009409872138460750291049583214599483447694216758726090703353828178640136950158938453894328370540332838462151879936820757475111925274488623804308506259581023973223448485117499645007065420295814499694788112449333338416970082472184423357238117318057397667964658114737775605554134083601145149807739987228391562476774201690272707995103218256948066970079384976975617443871802156234725147285166748881106313537382159461205898519805150285074889727280369771375481851455663133173822905332258286066831938443308413088947137984380047450680565212898613728400725999192842072146730530825084765479561455759695367143879227879578427648280986645037935999386868555210628335015260439517519228579632457284204949107754624945833124083633132022129961241453363202690410045605379608064700500226004163083919534519556082213963292170582889046178343379733363531747418526955670282494862752884447542904673691675383722126079250757699953076541240002055602481152877313473508090859031447579830385512830371301233142224438959184442112883945752708073390080, 2201493389541256665456060065050337480827794689413112131192607988321773069063941088345867733286316370471559198513640982471916031726394600816009409872138460750291049583214599483447694216758726090703353828178640136950158938453894328370540332838462151879936820757475111925274488623804308506259581023973223448485117499645007065420295814499694788112449333338416970082472184423357238117318057397667964658114737775605554134083601145149807739987228391562476774201690272707995103218256948066970079384976975617443871802156234725147285166748881106313537382159461205898519805150285074889632329303170491065937348054829887046595090147630278166609603889500490293248299346557817392628820675414918605741322516169400811179328594976752329342621052096668921192231212829742343255945017905159799625909674141135315126009798564672798768375620664217750009274915948825293529579891409329711983844897279977619083908181555878180454749582615881211122582556490657951178824839124854070151380185482019122416641686650775458398087914384575734262078501927722878196967290910774554364918017504182532804208355651540703193634355171517407107650492053227939033448021146049416251499114308625760255, 2201493389541256665456060065050337480827794689413112131192607988321773069063941088345867733286316370471559198513640982471916031726394600816009409872138460750291049583214599483447694216758726090703353828178640136950158938453894328370540332838462151879936820757475111925274488623804308506259581023973223448485117499645007065420295814499694788112449333338416970082472184423357238117318057397667964658114737775605554134083601145149807739987228391562476774201690272707995103218256948066970079384976975617443871802156234725147285166748881106313537382159461205898519805150285074889632329303170491065937348054829887046595090147630278166609603889500490293248299346557817392628820675414918605741322516169400811179328594976752329342621052096668921192231212829742343255945017905159799625909674141135315126009798564672798768375620664217750009274915948825293529579891409329711993590211291377583541951171436795783818685665621638887703484681032615691939331440469409245764015148168847311206935561375885454534751367404765158515665798474937311747249258178292557084264303659368401340176239094080451991810739053387664669742043028851519076774563049737304068734118502732922880, 2201493389541256665456060065050337480827794689413112131192607988321773069063941088345867733286316370471559198513640982471916031726394600816009409872138460750291049583214599483447694216758726090703353828178640136950158938453894328370540332838462151879936820757475111925274488623804308506259581023973223448485117499645007065420295814499694788112449333338416970082472184423357238117318057397667964658114737775605554134083601145149807739987228391562476774201690272707995103218256948066970079384976975617443871802156234725147285166748881106313537382159461205898519805150285074889632335371464163991149284998100500315167247685238785918488872783808942940919456886003328111386618183536771805894099092729601782348646533592842488638550516707900394504730331116020251620829004199885934427560913924855041575664178077078877830674795020646923776004624099007161466536432165587491848522897899689951968575792752808520422586044587628074089904241531034332526302862716863484597918128047731707881379144250287778474702047044778063464914888947498535149273259682499930690952217212989623687398904468116672599469392808889837507118951950886952426744587889749731444199763483861975040, 2201493389541256665456060065050337480827794689413112131192607988321773069063941088345867733286316370471559198513640982471916031726394600816009409872138460750291049583214599483447694216758726090703353828178640136950158938453894328370540332838462151879936820757475111925274488623804308506259581023973223448485117499645007065420295814499694788112449333338416970082472184423357238117318057397667964658114737775605554134083601145149807739987228391562476774201690272707995103218256948066970079384976975617443871802156234725147285166748881106313537382159461205898519805150285074889709128450464916906006000889763384655650168986741541162958663158381529302705804419496822657823764546102690013878897917367181293870127881377850586523729902589269654433870922504419074768817477066115285855023270671301374730262177222855992901205540308951699069304754113943451663792015595383453414473307981763198644404410420104741710129209947872831459554116103093485139268684157086739564731144271840342336910628990080650149189428104232945566502562861548456157538715870600275346251992957402440336704200797468271318838454373966378707978407076609505824542469798981811391111263956783595520, 2201493389541256665456060065050337480827794689413112131192607988321773069063941088345867733286316370471559198513640982471916031726394600816009409872138460750291049583214599483447694216758726090703353828178640136950158938453894328370540332838462151879936820757475111925274488623804308506259581023973223448485117499645007065420295814499694788112449333338416970082472184423357238117318057397667964658114737775605554134083601145149807739987228391562476774201690272707995103218256948066970079384976975617443871802156234725147285166748881106313537382159461205898519805150285074889632326336952315121150916190768505187703475828873880720728319467282552618453815623918407302489748012862818720592017547776168246913729154832320199239013739171029656252166345309210977599975606693931726271371194993123060779350381713459379525236845139246773280015245173922962560395910666532065855961247723327187711178864142453275470471312025213901239302180594056063281363566398909169806244101615943194446937929391312346718847424166342506181587581406862389164309607805940001811194394965066276317388483822855475504125016891938461649597443089886187072147537043613804770215464523110809600, 2201493389541256665456060065050337480827794689413112131192607988321773069063941088345867733286316370471559198513640982471916031726394600816009409872138460750291049583214599483447694216758726090703353828178640136950158938453894328370540332838462151879936820757475111925274488623804308506259581023973223448485117499645007065420295814499694788112449333338416970082472184423357238117318057397667964658114737775605554134083601145149807739987228391562476774201690272707995103218256948066970079384976975617443871802156234725147285166748881106313537382159461205898519805150285074889632329303170491065937348054829887046595090147630278166609603889500490293248299346557817392628820675414918605741322516169400811179328594976752329342621052096668921192231212829742343255945017905159799625909674141135315126009798564672798768375620664217750009274915948825293529579891409329711993590211291377583541953235087308032503722670045794127778147686593054799174801438130034728713178016294872047567941019017244903604883437285624183800526341513131804978071153573851402840153879970936767678945201999802119142154243401178117301568076400205410780773783726756945346124808725196701695, 2201493389541256665456060065050337480827794689413112131192607988321773069063941088345867733286316370471559198513640982471916031726394600816009409872138460750291049583214599483447694216758726090703353828178640136950158938453894328370540332838462151879936820757475111925274488623804308506259581023973223448485117499645007065420295814499694788112449333338416970082472184423357238117318057397667964658114737775605554134083601145149807739987228391562476774201690272707995103218256948066970079384976975617443871802156234725147285166748881106313537382159461205898519805150285074889684266651286942312700344310060823315520737404685281713594003176651031793973365311239407907127373770870128987953263750223802413174533371256467951100713390373923493124983303623828503839125627573141003489893876771582110496269314895150074661488202018626776777690462818830513952844537207259347828704769020335370161199272945989644791775948310685418072830421139788942878818566341674998065143947540554905997914497995002377896156346453530658250303915660861535080057517558776305836773348439350698560488582822921047211897899152441895091488374709553379896699544172042714329794937838800732160, 2201493389541256665456060065050337480827794689413112131192607988321773069063941088345867733286316370471559198513640982471916031726394600816009409872138460750291049583214599483447694216758726090703353828178640136950158938453894328370540332838462151879936820757475111925274488623804308506259581023973223448485117499645007065420295814499694788112449333338416970082472184423357238117318057397667964658114737775605554134083601145149807739987228391562476774201690272707995103218256948066970079384976975617443871802156234725147285166748881106313537382159461205898519805150285074889632328148383262263005225726073165864889194496816718855617653465583583259549683546140947815551777119764864451980906078092646148755316599195332187088544922637068902017091455245413338305911124990864900839028281495725964197157659179849253872191822559076377389486799845619042541576967608698567308103934475480122900631882410193675460870255897377143916114623889690803982103274933837353223121099396752921451337170465793636293956120482820813406314861114258107657535270125858024594384143542667428387505375752712667112220531421582445854971259310325869141636522547184936367223402342163415040, 561654992996919360777835631760772729678296968215874896796461369152465833286573014147257662108639739512723907022991138418265493383559185173019191898111984076179565246964518825723987012831606276525266999189795263364255017964744637643515617735773078447933038933836571686752537941975627410814921460581359120745567577775732956408271733275052169586974298965887925088916136164477687859666222882529202635076625549657021498934079425974157528074121847502120912458458070907533883046270665834834320396962986107345952603865635601622886400454929032298522996900991213824827672771029996658302719632680957469890482851860552543442494372692811119359306884265634895418499414152752837774818567023821132977695076833250439084340240947331013149096557883362555195460697495594625661648904483081689821760583965472215567031768814168031178077250359526862904255894324635956471397186870211213905287182671435013064905254479637170526293435806175247783751789526956141221401249485906821489167179986931484537747123987528952701561604747166204763818026775025254054782576230159355565055172190167532262817612101710174369902613283878446802783511380380639769687847821629887413970193018490879737855, 1724611213790540625447236469288960969953358925933451153692663733515218617503477137558049997768882023680246349800008083849026985565987615648917753945967386398621959170091051923693654239400579272624643373982783102800830113985862946175971485047491452646006154843898178944028381210066338284972876484843938006054036915287838842618340263391956223973473339646802312720343709175163371801126517653598930956527709894236500061282408605693043341271998066064040312537154097678904765465846776475153766933198810956996111036176217701989850594471355966548825364971256483696377419547665464664232244383300499945121419805362637849633014059684737685018355430262813956468625688223221636052705001200640565318044977520048236046755108195062434898424640507367444233906440617359577108920585852742166267370257244469562998091082293360004725605831735138272242077309267058788182616986244669884796195595607182401421227183822893067022241979273278491234957050779553592901676409158074797952455252956874570965479221718915742391434894831421688502808300119456066173297055833456813020486761006221852312620494889886675788216179422743379795345640402612228935321677452303126860415126282642464440320, 1724611213790540625447236469288960969953358925933451153692663733515218617503477137558049997768882023680246349800008083849026985565987615648917753945967386398621959170091051923693654239400579272624643373982783102800830113985862946175971485047491452646006154843898178944028381210066338284972876484843938006054036915287838842618340263391956223973473339646802312720343709175163371801126517653598930956527709894236500061282408605693043341271998066064040312537154097678904765465846776475153766933198810956996111036176217701989850594471355966548825364971256483696377419547665464664232161569183531100557750446202622032136456036524685967738542246260466859285270255665197948382976031042528564974891231669840802630208100686007342737634641258924900485370665545153949005804703918721046305825309348140043458194152132712594395262314606860598497260140169359855441972250727961077576584416918034784986638599622355108517867506584436442103597060479080023699615966890701340761587035952971558499624891400203822265349401669584853546084143029404443027827561298024702562230360332145274041003614262601829297840007224529937567037191859706031302683724212605174274260167008501949792255, 1724611213790540625447236469288960969953358925933451153692663733515218617503477137558049997768882023680246349800008083849026985565987615648917753945967386398621959170091051923693654239400579272624643373982783102800830113985862946175971485047491452646006154843898178944028381210066338284972876484843938006054036915287838842618340263391956223973473339646802312720343709175163371801126517653598930956527709894236500061282408605693043341271998066064040312537154097678904765465846776475153766933198810956996111036176217701989850594471355966548825364971256483696377419547665464664232161569183531100557750446202622032136456036524685967738542246260466859285270255665197948382976031042528564974891231669840802630208100686007342737634641258924900485370665545153949005804703918721046305825309348140043458194152132712594395262314606860598497260140169359855441972250727961077576594162232046184951096642612236026121231442667005204786304750026433884036839301339489523983739162798301410223675052958420590962586662551672317878893957651009909174976148849172414663294260177061345646138721630689799064645697760488577832809563228892003280670046273251885422657053292311221370880, 1724611213790540625447236469288960969953358925933451153692663733515218617503477137558049997768882023680246349800008083849026985565987615648917753945967386398621959170091051923693654239400579272624643373982783102800830113985862946175971485047491452646006154843898178944028381210066338284972876484843938006054036915287838842618340263391956223973473339646802312720343709175163371801126517653598930956527709894236500061282408605693043341271998066064040312537154097678904765465846776475153766933198810956996111036176217701989850594471355966548825364971256483696377419547665464664232167574439407065233157417644633109142550564488782952523662317428043640646291591417364257286214926244190573675334487375028342815438796238264684856400420685538208045250390005652015218122134176713906632522082521569188868908838389288305830287455749079702040980238216966699795583690702631463190727852038772195726713245783568082566038085309432024225765672492768316070708248626024012899468899097485157584497861846314531284337272933704916369008154272541015062685180197076633736027171949352003584320669991008317657333619970316491469609308321551245158714563930431917162658618782802006507520, 1724611213790540625447236469288960969953358925933451153692663733515218617503477137558049997768882023680246349800008083849026985565987615648917753945967386398621959170091051923693654239400579272624643373982783102800830113985862946175971485047491452646006154843898178944028381210066338284972876484843938006054036915287838842618340263391956223973473339646802312720343709175163371801126517653598930956527709894236500061282408605693043341271998066064040312537154097678904765465846776475153766933198810956996111036176217701989850594471355966548825364971256483696377419547665464664232244367518407818148014133536295993483033485790285707768132107802616227008077938950857751832652072606756491883319286199665922326960277586049692954285600071419577305179530597040414041270122649580135983949544878315635202063436388434082945357986494368006816273538346981636085780946286061259152293802448854268973389074401235378787325628474792268983135322367340375223321214447464236154435712113709266218953393331054324156011760314764371251109741946455064983693445653264734080682471725096416400969975287337669256052989031881568010810167776676967712112361812341149242605530283274928128000, 1724611213790540625447236469288960969953358925933451153692663733515218617503477137558049997768882023680246349800008083849026985565987615648917753945967386398621959170091051923693654239400579272624643373982783102800830113985862946175971485047491452646006154843898178944028381210066338284972876484843938006054036915287838842618340263391956223973473339646802312720343709175163371801126517653598930956527709894236500061282408605693043341271998066064040312537154097678904765465846776475153766933198810956996111036176217701989850594471355966548825364971256483696377419547665464664232161566217312924612964014338560650277564422205929570292660961838248921610475771942558538292836958379976465089741926701447570065942501245862910607531033945999261220430600677633417640148734507509818232470770868992031203847492715861380976019175831335627520530880498584953111003066747218279930456533268478134555265870304941683612883228313845774793713780103183329274429106667433214326690131852062218142170212132048926565632138158139729101978081183717520628293517478854004178317229878199353616965225563329433281656722722203022261970838752499573242157702815510424839309302157631134105600, 1724611213790540625447236469288960969953358925933451153692663733515218617503477137558049997768882023680246349800008083849026985565987615648917753945967386398621959170091051923693654239400579272624643373982783102800830113985862946175971485047491452646006154843898178944028381210066338284972876484843938006054036915287838842618340263391956223973473339646802312720343709175163371801126517653598930956527709894236500061282408605693043341271998066064040312537154097678904765465846776475153766933198810956996111036176217701989850594471355966548825364971256483696377419547665464664232161569183531100557750446202622032136456036524685967738542246260466859285270255665197948382976031042528564974891231669840802630208100686007342737634641258924900485370665545153949005804703918721046305825309348140043458194152132712594395262314606860598497260140169359855441972250727961077576594162232046184951096644675886538369916479671429360026379413031994323144074771337150149466688325666427434960036058416061950411656794621553176904178818194048103668206970744567973509050149753372914012477490593595520731796041264836368285441389262263357172374045493928905063934443982533685149695, 1724611213790540625447236469288960969953358925933451153692663733515218617503477137558049997768882023680246349800008083849026985565987615648917753945967386398621959170091051923693654239400579272624643373982783102800830113985862946175971485047491452646006154843898178944028381210066338284972876484843938006054036915287838842618340263391956223973473339646802312720343709175163371801126517653598930956527709894236500061282408605693043341271998066064040312537154097678904765465846776475153766933198810956996111036176217701989850594471355966548825364971256483696377419547665464664232161290879808959051108964972252227345335184678618173789482194096492264163903847764732380307408534130865513918630870093342928986021209702685088454402294059161295864161983967330658812846535726375975698186893720596389884340786540970120075282019263521527695891204188487148953863546092008971709730844882150888406469011528245142814342588845276961906838288722246848687916670970124130447324828189379139637501527488480440148742512662668624379517930995841542350640336776800120077522583293206328507961921827280878247308742055733187245354647290802247154574084222476451098579288703989385789440, 1724611213790540625447236469288960969953358925933451153692663733515218617503477137558049997768882023680246349800008083849026985565987615648917753945967386398621959170091051923693654239400579272624643373982783102800830113985862946175971485047491452646006154843898178944028381210066338284972876484843938006054036915287838842618340263391956223973473339646802312720343709175163371801126517653598930956527709894236500061282408605693043341271998066064040312537154097678904765465846776475153766933198810956996111036176217701989850594471355966548825364971256483696377419547665464664232213506531647551804513442457852968405381683781740971285526645547617400785995321629879538897474584137983775357103172903895204232203305462287058359392733597202155057303417635948035166387884528389027509689293550770490253564411649043071671155427188215007524028555716229860662395515373759007212429276789775142737715890713745219982204532950131246310547308343729062154026561667375980154949031697986829853721188700652616596809447080426917254046797517971519774209265388606840482342808831673638039208325662329498853364495604463525695412729684119240434982254822638853748868881630946824028160, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202464612270621906917422289836386724350205575944498567147155727924954556531935391494257432852226679249926640895376460754781918861728740318612759460826253131680683156942193941185223489698437144774999441263928496403304034805600875640695390752415873318983051774374703895791507553814933430976851893575716052470293978482186034398857677518115677497140245302872352981751717159830120070735391917807910646877711008890553573754312325574692009602227512403966308618644071439486853469058922343998463252814640083148867988883209390619512020228464994619603082036022332751933219693117186804228816895, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202448009781418972965933674955049753672219696781209925632453899896688318631867537155784614433505102849916694423657524992135357322843177753862686024733144192044580023097591331916106675517037746063681258859667865446653049234779985190941051171265829612729546823787515932540048036955635698124442424994557869958108565788554886536785675037949315517716315320960836324703490125823966559573739195109093972006331013228020745395029700742990903133660280077568709337277266177797665941711521839061866422280058515675693853675336735232197372606612569933997748306303068607168675057024398966092988415, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202446826990599871562707379725978083309956076435421801348948678199796289366060303578805950112343240975348727434550988292019394335048891074743105320995668593049260382960694626167123355444822928597131176396401448386125360357976220285425191255010620421678641005809597223537473574960932901674508297313405363397642845039154919182545694137557887726880090540994295724187248063701317687259969826186259996050298868046503285064640405249316906127019969677751325573636875398783683456394576306078551759982491987025186547910677656147148344281395195739563529390754072011221151797079055992398807040, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202452462640973237072197374640966630330153326318294628817414734520281840573730063563233703642585053436525511323823310216101335629833433487018754556450699388262253962436496577088749762847728823584810981074317906145110230888629453070530170855991323037862368726763209895843857776229810931818312082147132012303391279198060645988042073721776304195858328881647353649160296250546541210487610504396823455094272791569232959115806795463183254329410738037551910762089719172582874499247061451182373365107087159314010627002769417887048934318762821232178991513739763692090802568604753079205625855, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202459869582116100114469064501724139342556959536559762379901453573196132014733997531201861553222071558990506972988510680179476260084493487374772873183708580896729895215271106220202689418063139744561788224144615288382306302587013138726375554893992721113572355950262461114900825571647450642749893593261565655380952589757436483602815003269579695163814963835722103649040454943971100893729028975565319504320508782789932010906115338202561101637287768223649533042262608715068050694199984559277670386857390790691736514710284380252762273478570114923240641512275417750089737909170678924312575, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202464599301908469723709092507064919314479071356195310375182402330868115285839662088595431866523214612699807237214136933047384883231625209126320510316015815053508431793933232235724713519380043467893494593608542723731373148736898529760384099685081853890479853126792168117384938546803885653555559641668086275373606491983373794931496255676892728424705998786133296780012801479327819272241714051923662238438888073985959271760531752001222721437358787260856404325253027141365998638373592550541348428403695180872546980540041794366950227563616458814652082020343736304510104481096554952785920, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202452393065042701695537004333374179132373113356777680330149721479288191793388461588117311623693179208609748559758219821976867218786710741188190985642612588321352807134326182632927214608186775498543329164713999259196837425288055134911590860917487203094668384529214677667235749053651943791845368754123041329246236801037118496616192492341077330815265976130957373675446003102018262873774154359872454450858037663474895623171474452202585975714733411081669689861018434855372142583507431394991742236357948692827175072747944040858352534957095626838861447072684358582069378621110658384527360, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202458686791296998711242769272652468980293339190771638096396231876304102748926763954223197232060209684422539983881973980063513272290206808255192169446232981901410255078374400471219369345848322278011705760878198227854617425783248233210515638638783530062666537972343752112326363576944654192815765912109059094915231840357469129362834102878151904327590183869181503132798392821322228579959660052731343548288363601272471680516819844528564094996977368406265769401871829701085565377254451575963008089290862140184430750051205295203733948261195920489021725963278821802566477963827705230131200, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202464599590605276924442123089254099609905545268898700202930389936847342044264316038699649260792475501612320775654241042566573548837628208071675545879534847418408436587718171631806964756888516696467219290328890885083710880949933375966270323731031380175823008073821193918947685547534835811341728576908787399747652311058160216057744725508572354441507615769283538566811981870375573451473778823444978788680214203032204727286564700476661451654421446014538578100813687820136661511536320418100778438014974496561542299508464158689692625773975784334960009772980775554173625743396953303023615, 9019518416950528558373478086511232658951474842525520401496114928154304263954966638953020103274038169821978036310387105187439981983038679543190552246151273693942430142430214083685203206060500793611640634047888641084801170845605063334103743639179436252101154643375533557849579891726251950145503455218296471731646666839464497491059816630362608960952711557746015324974536702156274615602747383994378344632350404861477003976451440943244645922015508764535826952101972246067165771712906837449044979367272090495929966854791198031799604083890227095060178142091771115481530639083239939604171877124446183428350962945505007204646455841430579560688622633067968782833654747657718389650791750649676440938468973325879159626557686558975844859711401754759268858295689018883707699253828837640303878632558084944868670881796638102234952484501592449486583873634626954214960760091591174038466387557041218150498478453221379977871849183780911419645124786707705901435129090194235748961229131591813346346391291521647793357119227689365147701533395817485775279160223310562404296868715106681955127911631437040268263341440308346625817157031671074747130023914317044991989096093846224240640, 9019518416950528558373478086511232658951474842525520401496114928154304263954966638953020103274038169821978036310387105187439981983038679543190552246151273693942430142430214083685203206060500793611640634047888641084801170845605063334103743639179436252101154643375533557849579891726251950145503455218296471731646666839464497491059816630362608960952711557746015324974536702156274615602747383994378344632350404861477003976451440943244645922015508764535826952101972246067165771712906837449044979367272090495929966854791198031799604083890227095060178142091771115481530639083239939604171877124446183428350962945505007204646455841430579560688622633067968782833654747657718389650791750649676440938468973325879159626557686558975844859711401754759268858295689018883707699253828837640303878632558084944868670881796638102234952484501592449486583873634626954214960760091591174038476132871052618114956523506752809829920822271210824336300689916810102749431105689199416407523026962404666271497690623888117238563914750590413597239981235402894702060264085973639252772104577573436190002648477785301684211861328538007336011074616018052218877349676897752521083721788262795182080, 9019518416950528558373478086511232658951474842525520401496114928154304263954966638953020103274038169821978036310387105187439981983038679543190552246151273693942430142430214083685203206060500793611640634047888641084801170845605063334103743639179436252101154643375533557849579891726251950145503455218296471731646666839464497491059816630362608960952711557746015324974536702156274615602747383994378344632350404861477003976451440943244645922015508764535826952101972246067165771712906837449044979367272090495929966854791198031799604083890227095060178142091771115481530639083239939604171877124446183428350962945505007204646455841430579560688622633067968782833654747657718389650791750649676440938468973325879159626557686558975844859711401754759268858295689018883707699253828837640303878632558084944868670881796638102234952484501592449486583873634626954214960760091591174038476132871052618114956523506752809829920822270773829342427477339622005345893933536643044454062518845047689806757558307379775939664512179657688505796208560461146415658569669853833351116658136334321926601787962430731702219375480614777344221354434228400616820345195640775781663373067877959598080, 93499906626242237153560006548310024366195738298873328797256704978189188976194191984646517531599320133698807703713933513268196482480707844572034111284493161332949833429532982771613991273725480898388928771170253024555591118071659588217036287488376743476949448867067881956630143761031438854677950325188594499001016101037005332737002498758826959484028519917369802492005990076537770639125663202510582871103774441955500019990247060317929419397088437341103398720391632070956013614033880605632013994687103201270993869626794691682355609168361134035632500669139267866579048285839860695040, 88683221166244689451790154690336353680971744895130751313688522622662983008595606138295259943102612248996758079667395482703304609386774377545742815391097789676498609315957123884378873433798020740554800195305506774222470676924655592834765654780178834669659111417294420482670654298963603168357939116876332183485967876201894738266690795483156519705901174659720004900685059404811647189336595524019059768714327506541087933972639572124496099020796768500385997554264367746877619304451801948448107739050697359206663794466480889914415656353712395982485706503002476142597618686191688744960, 33451409811337146152545158834585384388167977767851544844736910099473915916084397152660544070396694388242204642030349902893780523104139498553004520262288508733909640590076196253618040842339002085918140476375952439914466331481481512625184647181350543693604102073839777613273383550421364636139172174526467065955913597170030435078648709551772600908653203496048627458282474084141007905709764457898355292276782612939962844509641456709541657801886835835362535359430348820532598391836103405271074823093944845648947853386816572698553070440834001826126148984499733186930916943692557524699938894929247047642371889817933864324913118952626868233198277160029223277269131980397569679697579982836475207188767710295377275965195734463212075516775884465864011725479351253715964636901438456395883770398294314717999791676383683572894639487575235697597071283683985624526693434712213599394209053084980267932550508718012917095276177573938751141813681237735359103803901563465605021002126673346525753111666993808801013144835645072808561762373889902393176331281164904020806568589726831342331556746617240443115309881098417841727408410015921086388848528765688695649656696751244967935, 94900120105496051261651927859705230461904574763466121566320716696111873068399720980681358066823591578773599672186761521730346256555357398300991950770172616344435548477949792993910170605175031530665045603323183786361263420962210631213803148096687279583519592233855555581083336014114367395916095401018411488758331059271987770315506125142611508126587031901828929905041441219336949592333985296239053003156613799720767164732007467914283004358411102824367304743098013352045665166561234640277082579720906541556515761153029745233433480174236301970954099465028207216052408727793974640640, 63821421988270096146133574987775013551540162838871301949028540892165474276156497880880509246711837016435732154033228339324423913792264256163107392374585574330337300428338243293807943741948527766272435065911607054958236684062327886916525937441888509747367497125999307544959706820575479062772170577914904355002762738727779641348337533845969106319177479696415462640234941589399905689749398792733623429718196511462815680939557921422208782822149567813464920073066055922908109825807283896706331523432722811982556853911259365430799166321345339856557863577375537045536302360073705881600, 94618918093839117653275441002443355843902859987131156683334155439867725948603144959048461600080108872449373189603536517492059123124463095227528159173079307077021115916196071779940082940153411366978098936357235968141941563726521933094867724789476481415575501765508135365004741687054795126739095066331070212285618135933637426805950075787670123084915365795730870373960937528423076414891042297789057157729427499931576748796641732713561920679096658967807899574556883003235897091792498712638060656601583590406564924759282415301765184192791446609685018131972414126350304905086659198975, 563719397054511161900021534239354731125520101697522357256480811075580756018002936926072834781611523361957310520498435456773956768621298791366805117625784244502182494925335446485022213269299440918014466515852889280222932573697740017372241637628925740538400934253837725774040759146667348461816891871238773503121387592249886110643878800736865065936888816930543200055743780640249958413598057231777722814637904494219381199007638037008629856088232336075573023474428085604810113139920303057437108303474945753328698375504936004771643136866248391970530227712015468982934686629300350565862305552917707534549556698824040110941807035958814900880795537775421080019571047920703436706681438247413180105421049526465026024488542196692846152709872304251185192208410328301813221937588309820455179205393800564667329524067794613498438680362325820672222648712325884876091539160462071096623036694987901636256382429333035376987876541365005150511579915365211174541001937523766634086387242331509663599407967987722551649178971962373871037137169818626848452769341840444658459435761058060850112626265850384955973490415167727945067518806040260434108436939791887090515995874391438131200, 420944889868328197570719177273361232597842061492177484425839329635152213205632691617781302848152800507748681913597286758366362110321604991193008041485815572033673217010264077054833839248371801958663259453937784427832588231843530919202217487793862007812095397583153269228308813782362285812271536452022945094956532899155197124320298596644937507215586814158849224560615483147427947706969216696951484079081728522380680583018240940732412275766688654588595263199267062055970436362085495142083479260116297903199134200317854099790151928521574065989128135311733628687055474192170419467919567100270222720973318527227455182188477707823071067041631917517582483666239244203171052508113077239873559930977998486274443337543809290474580114106931908468893993995540111916375166930282969210586709209180071260500218639659796453966369669491733140382866430083185125419947130429458663739296151383630577392186902707272093866716709543513988486940576317181690862591393627822997848172485947522665747480338156153286263550138422389789588750750864561037137512247676547329172275522084309798599463424606034562113417803295319685270225711074473652880743483918778866667270156603128545280, 94969656410979459193959214367366975928679940419165024630629576476925608136029585298455303235465932781054113363145219045525803200493377883423675524648477918925982349540607468962031769704883655052903761539731302455316214497825951672515296882292390988511271931538815288851360923837481783970410222788716682288343458798024872374946945583035277986382724698913007538554687002603892590507699737607072448384532480546371270729217966010825798308498630003463801150393423577130397292206833732324717782257172941032873176413952619731994541155525338130003582935620422577917992873675622774210560, 64888173673041934149018915902447808221263714376248938277820140369110015632775894734988651475652891631166947070488731713160818424638249633922751981288528724842168264825579672864027669168673591712775328324152989904780983389762284883919447723644426163607435295672161129045877231253817331767938998806257767888071647260250490441238252566747754297584453406059681987017164108260175145617221387698261825776963304462057360386880808995973765552008560275008290038771847658349012978473120248733961874855266733228944921284503466557703585947334488334277623271407195024165443657290762430709760, 92995423107463230728354424200311428143546716218452762117738178141155643776977853007113629756493047913962615898258240374172533600377452745733418016849897869403004301786415750414157388231879785009271836272579278115953731791297270008211409326276954198732461620891000523681871219402638068200256212064714002048738350513471303935410896630361363873991763062083094517335997163099038689038880613262342735497778606331753571261009923522167775703140237941669744345270931994190550887793133627834977201878804939015508074146308755266272038605763756843399042161769339727824108590441872113008640, 64891139891217878935450779963829667112878033132646384159104562587047690427259617374398741614725554183266832219793700106393382690237689778354882084895841650481433204890447193395393325138084802940848682862632137917035330049179136097338690862419951134584164555342936031376846415234560129414066882455814418319444376577663915346222530837338421607467733781956283874914625380986120045962357471564337753746667061721520472066121299214206993632499480795868779071428869707214775285946333455316018818524790753990902582105486805533552005311400705347703242873557816226249387148177477803704320, 64102601357040190481331192653728629704720394265920790145898427169646738382254724874731649300179955886484386994255346714606737274203315504698921335852539090272261160928528090305248522582776169218294699637163973590641265818707048255162032023811881560045260219199913331560038536384423274250681019129017843719785607499337783229858013596402508450827388990261318087912556198923627176574481379318923497687590392545151391450290599013169472042717814500142934713906529091542632380259331268205065594266651308363231053397132623714151705559990136415386717833730495348581525731611049291939840, 64099657781751084968078197783655029277927558858808820950730679930471946601469351263103315574382657170660073487311484950330146781623718414804441080364365957958486792925224443976412375437558936701886027194398406860923211881881165371616218221973574336938582327923571825430069117166892253685821287263045595200102748408303217328558652317034398421552231775466350741509324170214994361471219126051132427666447083440478744960871037379751248087396528013819385393236723217234691113465566228661597154115500868944247996876343821760496672537638482781129652707671583365466205615191689621667840, 89052843651008984823650833606347533426865938631252175482290875947965298620445135647686950250141875611428247982372006560019175385304796650141863512229084034984596942284639605976080919576306509954825330623806362896664874251891672446695261817922695065388196782148054005602830648968012677789667654348653138608893856253734323356307595292598066187909480229134081382176021536827847482206096111314700404389961415887549034833550035273995037139930375758773807840420663354898728850792280670767101150857657585984656904434733461789206702613240118203863892741381051380252152289847607484743680, 89057191085282125273993718337533158672590741694063699216692471870438837250528148981784181599011732176338003315704479319566139805114663121370634351103924353478786778104903452861746613821550422594444293000813969143633076989357591782393694509868502656438059513879266076194785483504673877393152796796858305653348543497576900316284552757891257970333830093043604759857796837311675122406600905988643749200519594466304129813810906433542974479275847056523532224162252922701983530447677061032201178580329793936859873752501067759038588610332135394651185390446089426024823339845720830115840, 64102623999927029754510061845036888169541877615206266832015102148409621395953073902513405713455319722759958636616453343562711047223158559236571183971678883597751732990091964507778031406970147929959381732877554873177558541298016585035461360749099307915311587594346727761038301147635051331949170912602245631475477725716642233542930587625065731435512151362952629406785442940939261816355209917208355636150840699941856640111527597984476167887448534679874425893745266100453420938779435243654097785024889706205657697327160736345091901704699794555272309822204567550149106078404994662400, 3945534353186771054546020059691624375884354668955294173673386921746578444167265484945891438786152936496467244010648892907935594162174712754859684168556863394927013535861727868177370212887496926687519139395272590275057837526964609998675978661175230385968414216504722309509872033762299516092110787836712914452642878174107294898515841812358983225701037532230254618823701921258421097448282821541997167105869279457823013338796775337491266556970822890097575428357433972733067221241666141769337912123215116979072520384999387308841510973315711133603784408767942576748825902378888724480, 420944889868328197570719177273361232597842061492177484425839329635152213205632691617781302848152800507748681913597286758366362110321604991193008041485815572033673217010264077054833839248371801958663259453937784427832588231843530919202217487793862007812095397583153269228308813782362285812271536452022945094956532899155197124320298596644937507215586814158849224560615483147427947706969216696951484079081728522380680583018240940732412275766688654588595263199267062055970436348791049949753689718458140206551513037253223633151993016909080467923306683704142473532272012035051797389325858035296139226521049337989147002282296562536135907672547631959096935651131949599652926755020649676931314942396709753388926423446383971825842676259201153281063713538571349425917201574750684317449057613981261456900624800573283646854039812192685764647810412961872948193466165888888534160505244092593169137251396067105647123143868134883381564321252713648755659936706359452700061999993791518689762164684190667452165343290431763005633814367917235346377741234521845118038306351382905988954131673456475222756256953238652811736531074246785982797063278570429632999091034019332096000, 89052843651008984823650833606347533426865938631252175482290875947965298620445135647686950250141875611428247982372006560019175385304796650141863512229084034984596942284639605976080919576306509954825330623806362896664874251891672446695261817922695065388196782148054005602830648968012677789667654348653138608893856253734323356307595292598066187909480229134081382176021536827847462610562868685330656598559810280990616744622904786531192209389921843808334805601278127044659921012040218405759787333395814332106152076565582809460275334419841024353349853380013618601062261194340287119360, 94969679053866298467138083558675234393501423768450501316746251455688491149727934326237059648741296617329685005506325674481776973513220937961325372767617712251472921602171343164561278529077633764568443635444883737852507220416920002388726219229608736381323299933248685052360688600693561051678374572301084200033326960753219129946825569833680026916184854454202972813446248960579192800410700079332569972087471059802286848906824714781777148807720999806247631558744356129372576996705587794939947006583616713466180060148490396020302881281343140099298220434785775256820771844719720267775, 64099657781751084968078197783655029277927558858808820950730679930471946601469351263103315574382657170660073487311484950330146781623718414804441080364365957958486792925224443976412375437558936701886027194398406860923211881881165371616218221973574336938582327923571825430069117166892253685821287263045595200102746344652705079873615312610243181477568769905911634273854172554368878522056257925107691305441625799119295890738967498892222802535984975624892162414827821675845357575990057077277201458803799855956370263204315040883300642137993018168843631974135856159110253584363678597120, 94969611125205780647601475984750458999036973720594071258396226519399842108632887242891790408915205108502970078423005787613855654453691774348375828410198332275001205417479720556972752056495697629574397348304139890243629052644015012768438208417955492771169194749948496449361394311058229807873919221547878464963722472568178864947185609438473905315804387830616670037168509890519385922277812662552205209422499519509238489840248602913840627880448010778908188062782019132446722627090021384298483856428787807072460937426896189768508871037194887967485844564661408211539189645756050964480, 59368562434005989882433889070898355617910625754168116988193917298643532413630090431791300166761250407618831988248004373346116923536531100094575674819389356656397961523093070650720613050871006636550220415870908597776582834594448297796841211948463376925464521432036003735220432645341785193115018003772559072289353232968328384949653707294285958178829370367095872081883421028939410727180211376962570743096660912157805765224387434904888453687687910614397148631172071190148862417666706014063145009598288317206533918967642397279182424424266713093910383988937144646930709209246733434880, 93783938998754079909295142319104207086882871735892879444827638579793712808284396478998965657763282374469489481435487137003205243391983964851728917774060636286685773686770979301772681962994440020161137402333861159811503299178389520514638827947806025401314588639589827297679333489563146282373923607926174736707249365418700051231556897914023411208219628672897144367992288353276930405438915233475777160904775167952106870137484850518526558238218908818829819384933877530356416170363289500881071558069652633747715804825414027528377296105210639975925658290498036613132968937239588372480, 2931900511720945819215579562544697691307537675169406623967783613176864367377838852643898166581193366010056132685994233181757728942624936078831309882881647335792558493176121952506552395369012974058271609602858458782816176234249128186998350651564147452779419712920574389290997476905131820097910896056682434330974514596898195367293884216279794641501325209605440419485681772799944945114479245142470243772794356534205701205348318208037499969995440324151044921094858778496538414617200787754071742124434309591842251134164470380954220541755943860055032576656068084316279699168472085330006773613118515792184127115434080517944208889777233531072368922972161823922143288358545495149520223678560656965638572869846701703835556855395215944438833809104996321526764692066615223795507330606293530569180472906461660132714592569018540230216519087055651436125755226781651607856893474891967049397167220829791902406574660046901662515806229237039064688394754849633931811099244400300372175477300169385657720208784813477545608694234224810788951966634760423676039279243617029278055524526887786318433782917060599486373369316704757241450592140869801485013615233729291153775847859552255, 64099657781751084968078197783655029277927558858808820950730679930471946601469351263103315574382657170660073487311484950330146781623718414804441080364365957958486792925224443976412375437558936701886027194398406860923211881881165371616218221973574336938582327923571825430069117166892253685821287263045595200102748408303217328558652317034398421552231775466350741509324170214994361471219126051132427666447083440478744960871037379751248087396528013819385393236723217234691113465566368645643540227766705577623520606708662831335932468171364372060547631194812875800387644274586142375935, 139239752842780336105767901550192285112185305142367775819019650543428382145924479091960865182211462747773829649580711711898962690387350820841620795331834269676527922357162702371905446188158744198331780585657581311377573885118102820017080880381366871038739090643725027752403553984204127746332475020528662553759568353615831488121273737587533607112180057301586141968326194297808222804731835408059303162812474696419663181355969864175855401562672236958424231377535337257338879967224625717734602048738256022211847191269653507708331113443303805554454879455735319482511755319059291861660032948833105929389621833425993762819020436582481625724658844337019032413193428855940314864290553503302326323329185127589489653424933163106047278340463353657262722208443906164170737568912240760458571581091652135387592684741910514509900037566466783749580624214328435987805458037272949957363194313308623394983874174758211011186142001070834757155061661901326926626441689737952870696680534604555561575518446481224957444738002422574112951859901783412850947340502664985534488023282849277725429377732019450764607473439685434276772146811393232382180167954255223924826502681063325695, 89055741940524411790546090093804616924015807339793191305225273229614324373833811203751771149388446654701418204593655066383818331844707630961044071478977580647390166164815503899858049073135785047904638875144767061310342743535618670494216945886566792754771936635528719330800538659120144191991082647456583305196981082962707996292233602793527376192380138407096967297205070483732556077566065134626219805598596000160680064796818892896483768953569375641484394762337838913496374115637718593128881740499169583937344889215327224360144362746434687125694560109025670473797362332770867609600, 562067873808437721002272812256489129967741594912204388888465257537088817832858998703020696643234096282570587722492597825967186060571607896688714542014744109844088696556682149876194052919144909403816492655006788547448600886535258118286942516144247906454111333920024894556838505409835398344300546839335051297078339739036342348746162380189108682766816936096448711144057687710200279415697917469717652624228020624461075387065068386727748371219917510916217747298603521970229132215910127397471105851393980278557698453230807692123490668940749573193709462133695214987454330002621926005925929177180818666730761393924305088841116955481339070007968629187495466991132482191768676150729927387510612035293453489294722202420209405515756927920886857877822295082280187299758515716776700980605971807556381174858374739811500107834005296485350982504447422732969219702023218431316243553760213072069115534436671873399498656419695580180149204818486551639747899933758858821695175746448061042444442596166000205806688733913382579562382566101884882594063248973141016720298822719630080823833863063121058012569726803713968666943190486753925555940223826017494034068336681234090820632575, 93786905216930024695727006380486065978497190492290325326112060797731387602768119118409055796835944926569374630740455530235769508991424109283859021381373561925950713751638499833138337932405651248234491940813009172065849958595240733933881966723330996378043848310364729628648517470305943928501807257482825168079978682832124956215835168504690721091500004569499032265453561079221830750574999099551705130608532427415218549377975068751754638729139429679318852041955926396118723643576496082938015227593673395705376625808753003376796660171427653401545260441119238697076459823954961367040, 89052843651008984823650833606347533426865938631252175482290875947965298620445135647686950250141875611428247982372006560019175385304796650141863512229084034984596942284639605976080919576306509954825330623806362896664874251891672446695261817922695065388196782148054005602830648968012677789667654348653138608893856253734323356307595292598066187909480229134081382176021536827847482206096111314700404389961415887549034833550035273995037139930375758773807840420663354898728850792280810751147536969923422618032428165098302860045962543772999794794787664904280890586334318930504005451775, 64102556071266511934973454271112112775077427567349836773665077212120972354858026819168136473629228213933243709533133456694789728163629395623621639614259503621280016805400341900189504934388211794965335445736811025568680373525111595415173349937446064305157482411046539158039006857999720088144715561849039896405871173881089719858253622805704369760468679178927219395037706210253971989059454374403254512480411518289359210912881605257514362099632507458041751575887533544681810679587557264646295865907155137430337920606900171925673275501993173350620742674734178875072047581182568693760, 3945477745969672871598847081420978213830646295741602458381699474839370909921392915491500405597743345807538138107882320518001161612567076410735063870707380081200583381952042361853598152402550147525813900111319383934326031049543785315102636318130860710839993230421231807010460125732856812921731328294842189976148854954581825857559535998474407011746206317607429968111783300722290204915158824412904561645047649072622869850154160054906575863963850068162147258094107997299036311472043344710362100966198564777562975054308047417152971924823466974659474688591011879064007563116302827520, 420944889868328197570719177273361232597842061492177484425839329635152213205632691617781302848152800507748681913597286758366362110321604991193008041485815572033673217010264077054833839248371801958663259453937784427832588231843530919202217487793862007812095397583153269228308813782362285812271536452022945094956532899155197124320298596644937507215586814158849224560615483147427947706969216696951484079081728522380680583018240940732412275766688654588595263199267062055970436362085495142083479260116297903199134200317854099790151928521574065989128135311733628687055474192170419467920948316367418384884339197031221536298962014237148920158805622053446319265529938890312262305307090049743743958482364800674597547970136087115315381634324763393789749391866466216413442762984380756194547737638305974356296688727918733155922839774353213516338490520353386405597686347860621096554950032147190474144829136424148859395904246038461028010064330103180646905421385705737703541196755390082588334759475445269564570519363704498847605301641450272488596815195484821544457705267992841683516572793224807421914587562313668736858736874651014553790398335622555394829268001100922880, 420944889868328197570719177273361232597842061492177484425839329635152213205632691617781302848152800507748681913597286758366362110321604991193008041485815572033673217010264077054833839248371801958663259453937784427832588231843530919202217487793862007812095397583153269228308813782362285812271536452022945094956532899155197124320298596644937507215586814158849224560615483147427947706969216696951484079081728522380680583018240940732412275766688654588595263199267062055970436362085495142083479260116297903199134200317854099790151928521574065989128135311733628687055474192170419467921033227193065659305098664437190779379524574057686493096336792414257620634338793071898812087921476083137402812632223385576246372381590603302245828408549733983434980256394725702071533490404549498752406663568115485454006404859155758515936354340907726208969969645589140154715548392024675861869452485054323769195492899154332157918942169959029684050777711982907113229194228461154863005136839218463692965306267281025220199262404587869040333981013459354714774112582310345575997858095624735335452315941834860361526981995359051236529510186584721790529382603698099597653847750503038975, 94959557683449143356183555043883700618298366637842422622592535948679784026565918907791942914653661802149160870091662531161500433643375559631843263512130095757187210083119574633870834114369149650455546851474050444129660222254076548965812608293275438468361627621520583205465839445029205724814527310073429674662258221182219645000471470947967908459495327539843859148063127521667967958610474979058220335006711556138081347986984046459235530644045634732670550659695087618630027325034277301329166593685709394611201423519676886747018169691820832903341078145615377411599972403862610903040, 87847155212591366595224134824200798612520555878189593141581606781970585210756104324721456163568321609789435538166227912327709624701828629362750864273369039262615808131466069684795048895328071233833098067030230404149981728010043346329928584952056480892932515358573094767356537467306654423121482046420144946793927294726313122698058251286211862223117971559505434474272585108708591129758269791219943569250130777203245783352798960544997418268992678729333691259486654593074255617800634017370113807551442625581480735303203627058600401628821513182729975057631052495948691173813476392960, 549970143467815767707338082184736323049287904095143763177054449829834883920002865293729594908889291084836400507803351665145323676703706137918834261098326092197251214561302874619533866604194576505379967332539404175827251291412429285241211353784317795647220423662280708072234886972358388743235992069501242442069646431463303522579393951938404942377452504322481170786091493307559119417917635607894467704853905847248322141031494868926255118913566403121498025865709073414122294246772407004076932896010142672871879882106412499132698823382287536716616581140951903039448523606650329694770425311307995625288103047661957657253634068067879979542889999762172837281153954435705180268178899562587004762329535456185168976582011349571943875500019875922951993316335839219715017862058343592651965767822570155026634812210857160642782484024614019571018046908959107746265190417210021162275362555755425589267300441408346154138061682860446006326209374835947128700028821664477274136852880294495622580666397644720619559779803205969364673727377672521987637489949335854046076810368341880932316492423463932666781587149137244350934211650262020751668867428398193840488984375917019135, 94969407339224227188991653262976132815643623577024781083346151710533894985347745992855982689436930582022825297173046127010091697275104283509527195337940192345586056863404852734207172638749889224592258486881908347416994549325300043907574175982995761940706879200047930640363511442152236076460553169288261259754909008013058069948265728252855540514662987959857761708335292680339965287879150412211110921427584898630093412640520267310031065098629043696889857574895008141669159518243322152374094405964301176819628103520635719440637655416969586499600730339057803369770362550516910653440, 64098570923182799855492476600858622966496358093105940017130280949853561943948597929579007737165193029432634653978366760443405676671251796997248370645655878334939333970158482254995951876247958541981286600146505299181161197514685537691610048987122439176116644990768807782080408532726953784950001650994303438989074533692060839879375946286945235871481303928530789853410347433411968471930059256621855102802081154430522145673749709005238467699617151187461066479430429725031687662140854522967404944060701224208512930092258844431620731599263105626210971155913081917863323751534506803200, 94965354262479997289974068018797867612598104054924454268461330511977835533343270019921584713146803888695501314534959543890786326723197521270204382011917187082773657843471370481425093108027699836614163354150858773420597205541968996563722864221018893201511936596470010661405618827244138529461383907680319067268507879638988924969748091338890285025295146085875029390430194833438154892616867877649346749084282994478207988334812259189818649771340698398969728982475567325093182131181192984100126446228855020222382565402081972682831738575766030747541699868135786960791133907654044286975, 2253227677787641200296964122710864715532932543077803997736392080952833519420251739108410150341719425574574732880470331772100391103455084047053463967719841999732138226057657877316230251477385179942541726161413938908364248540916722781633242916454350008766662075744364060971946331925752318681037859508746590285159341429705154532007777062593560055331503379402712804029484388789431072636505806610750253859661132248021173824964032623061547985416096739121167749093270852054461999670850499145966964227110992429019786776061693109275532069855882120192948284405679178177942960724394032713386446250894106150272910785249184196488832976943504144076807956595945043518487413547047187177075743281034886677890049628307398386991766389378149557656570843893958819296034696834276523111024603288085359683996052289303155637900859121376451790231280062098634747695154263567033957180756684063536132793483333932464368610596731443092255030404731770238646322149613805516935017277273678918954884100704639110422141148082016416793162893289375697282343557927738946115218667730291699331147021370826373049334557821514789902194135505355216461159817572952203443430951003776963868677847069491200, 715552552253824816049332343487667689128643402102283820907780520746344311336777921511196569720167787325432306037034468295511657686894069276216977909601047926407176311418469331494232235044167137173666409110078149519087068884525848854991253481805402723368964207130494254588606680899520054171307043445265057370864808797925373400345232991231688150835180140032475501775452373013060789780301439876937963357928200080828462140481837410108353434285392847072056634068885372596332474164855408779162367600652139599297292916509778192310574404565666734217821755957945435483765400436496100256810503074726245130065947611261382208395576966215620492482494349696659236512824462939218640129649250045337067327131488982329715246316886438716576633413562220698720580613687835669184314070584731687677459549828566657860814510323295266597187267635750801942065921889478935280177186376544657898301537372516540232505987664500037402746630385596573477058249118591876501800678381598249455359318401483637181815519624309889407009408116308846413344928448422985943055343386947785572378602488020545340669122648030288393124368575896539315905335420202025323237070176009535011307579074523693055, 715552552253824816049332343487667689128643402102283820907780520746344311336777921511196569720167787325432306037034468295511657686894069276216977909601047926407176311418469331494232235044167137173666409110078149519087068884525848854991253481805402723368964207130494254588606680899520054171307043445265057370864808797925373400345232991231688150835180140032475501775452373013060789780301439876937963357928200080828462140481837410108353434285392847072056634068885372596332474164855408779162367600652139599297292916509778192310574404565666734217821755957945435483765400436496100238668297566721717478346057312715096361648662265159449856755910207413827680924596830684697193812382501227184793140599836204225480356043576175608382018527792758664689634558646712254957724119480215122764675391659447767153807773442147732104306417074333803940657262984559491759419487802166014108436639860009443784746828937297973561164172684860874256499536312312695356615466668191194249713629909384393161290123206013960039966335770113809801877601907474848672646851921979757609395265473915125748674715896497761581598373653868789608368554486852272397661320527593008597575677445392039935, 570746972533896584886796043926860961052108851924630587239130327955517805482912299052289485089186304215389354926596192458696517541936910567158471785720678984167092043191948692992379541425946588038325636538307390835830375221675592681709165503529872565782487410674280866943073265933082469534790089220537424765294148509309600972469057527755182592238705101530244059072969170437315587265474361217263176583947614338687794828837899760859178853286202259567614680625652482692291729970226929809488926452338192956609466168990878405348561228113073889574008091186198835751492417952845933445331949415729261633965865075832910085401952533106751430601427636753873810907574105716032575835752747223763602936428605222764999342706018189192183948734324492433885587011926389701786605203559983951423147184344036737908198007227614667953283644856659778755347776940774520401100159291080436175871448009973594570563789505771213337086779770005852035170247053429456870687186287221507969422988296333069808693255598246915680057271192212075731431322069669414462176433183950770587462480421981815165880261108225677510858349161425864840525898337961373334476869329093392134387849837939089473535, 83117146723414556622165547294240531263934823539251770112645243130760555680437596826933748593164378987975632872435865525230420871567107932460078168447102517584074435684400658080519710069951119328402031882754633702745403365089806106435159747913397418642280391799840290720496561579921485831286498399198400580094205994002580667768336012293552584530466037998070516702745658704236033385008421911560659209544710534930529402903436686444647404257063438156269773411228296058191430373326485508465853873089029718579501724178587179906162094453825120650429387890655115225016076631525703024640, 88961456959725678273734777486216369407359140915068270315390661660969455333908459520518066270773432403221099412945652093709027477218228536187076503380878173304648101812843324566983305129408429676168392323792306580187445874743493077534457939311864661860873942214866938367780064645280377791407055802007023028585951482126820176791968574247430594864292464869308713823703240911962154573411471699657557129413267689630156181795070376485726144305557342373723741282823255332436472711875314467386072393597026037238999667278524504823564121211349518929677894146236342607178943874637104152575, 2933104747421207703203521338990537192151751169700367642569461620965348072304506307598207017307093573255442284726206823120887665917244502356200750927598030767314085221153264981283822928957667319954040965543058740567130793089471771238414714594313391706799214213163979578720207453588238450391933230975778898439547570323199737693677635772929200337562835956046967650983786215561439502717114763718972378286634896855904465859889775244700642799674179306448819467630658434107138553804898019542838310264599255027805838356395147127317113313285181029373917463803715346470111195199447552991840118390701041745249405196472725274292239839562762749047511331998135678276102560794527434781166527777194044328236427246992030301710486161989158645522485952856659059368770773713638828519464016895331238779015197652368146145221617343802494919384408642771075282815253265305934950239868596395814120268694860826503713252051594200796728460802639079153140076655604641489006031118829272169799690525514273915040370058670296277643206744928339500033270943522489214022153541460912065733464391414362567180738399185883265543040651717685464841918998013360310612059882493714372922485130657792000, 94966441121048282402559789201594273924029304820627335202061729492596220190864023353445892550364268029922940147868077733777527431675664139077397091730627266706321116798537332202841516669338677996518903948402760335162647889908448830488331037207470790963977619529273028309394327461409438430332669519731610828382179690599633164963987457662188230631382612063255873810874019954395064942743066546135182951723827639166981733400030049076802984607708522836400824917872959275906852045030115570317150736440280414861967282537296743592218291350752573073981128188436601285826871663801537658880, 94897153887320106475220063798323371570290256007068675685036294478174198273915998341271267927750929026673714522881793128497781990955917253868861847162859690705170608413082272462544514635763820302591691064844035774106916761545359417794560009321162308606790332563080653250114152033371569749788211751461761057385601741858562865331227854551944198243306656005227042007580168493392049247197901430163125033452856540257655485491517249681054923867490581963878272086075964486283357693348028058220138910196885779598854940169690769385014116108019288545334497314407005132108917841078601646080, 3380942800981455759976383116677592706102689592985756731696345888819745310176037555749178475830439216282475283452123127341323656250052349963076312014125080615433853545453083911711059077241237782220724877475826389271103735591698112873711659703575197715989077503682892310451551925225835590591782125460338236644887379852939021128275071811462472907180660975558923227535998415093245985324601809924669001827289077837416328418319670042121573004521681661160123693833784315982740827635683519375963526918500456607681906876639315526475188704947328849260198762558831184784441484608418831551273689200562676283438388474734816157106422724918870840498932018644197140212448530723350928689550959450346648966588754636103919654687378509767272637691609618602168395007588287132203038837122456425749631260008308857640274233760301853349630064109662568962538399076440668448325902917752080386970012387583061934052708285632756855430078258150346797314343487532366933943941304742832718619859030867121615527357447193898090008550049116919821446443784175224148837610626147101282652977217161068435573288709895522779463759931106267269497171214004695259761020298928142515824668760971942035455, 3380942800981455759976383116677592706102689592985756731696345888819745310176037555749178475830439216282475283452123127341323656250052349963076312014125080615433853545453083911711059077241237782220724877475826389271103735591698112873711659703575197715989077503682892310451551925225835590591782125460338236644887379852939021128275071811462472907180660975558923227535998415093245985324601809924669001827289077837416328418319670042121573004521681661160123693833784315982740827635683519375963526918500456607681906876639315526475188704947328849260198762558831184784441484608418831551261829399865549134902998928060430486769159969569034093051378342136383757345988155306103808972582250376534099635603066591984982413371644997680424187127220766452296277327813983036189137811728775545220266783258467128383206426732354068025246435946554184937006236329912093595537286905999562079501413683887364661665907083082810038290112937886169349814700612646587988393612184738291398630025164395774117537861892424711474132135453905261853469436093520283953072614195229699173670299071663657187466489834780524896624386381958211879830305213823769767425811092117561101143783989259110711295, 570465267396871037025331092651137792104623195168280777530523508276426081651852590839763664651520362877629380074332175883650050142516976312988120398474525002864734897897295591617696613032886374980565305059439110632713920207328867253609980366922460070645714054367341438701597360673284311376724150159105930482752951544764061606832858502896125188338601694773386795990376881148465967540572123835974284403031345084861833811436237489782622296411998243149984509593830750967493098413832068940064577575126814914728478881981830204756479407297995619313573417930342837442287874233972822317814631124100324434317580686084877248920562956675969799944839738051098892311028424869040373417301292268231547397888665502669756002775240910764990010917385705852013849591833923754798703104432548060496470422208564914695203162929213365044244563835454763271229299219358143636908089906654638951354066059935488984022735683633954104880359562437417790058200144241168748778208440721239347649444198466321278862070754465901546042709232985002916385195075347913562838042580229259706889840860641785304090609248996407173425001359696797006658775222203617023810331783273851020098042688930532294655, 570465267396871037025331092651137792104623195168280777530523508276426081651852590839763664651520362877629380074332175883650050142516976312988120398474525002864734897897295591617696613032886374980565305059439110632713920207328867253609980366922460070645714054367341438701597360673284311376724150159105930482752951544764061606832858502896125188338601694773386795990376881148465967540572123835974284403031345084861833811436237489782622296411998243149984509593830750967493098413832068940064577575126814914728478881981830204756479407297995619313573417930342837442287874233972822317802500242761957507284769181068021237740501543680406166308453215794050069447933488848605473967676735303275295719734415597632808167898458473934159878011391160929013010869357666975505158828725731130393056062463608660941660496828420335023839123301468878990714718316210250414935728723506903701572314283780104960534290297316656429177192291704011075973575130163650857362181938464695379323967614096798134664228772653259543778174578645964247926146304129375027878946414765749640901610990615089085336730642527496304064075022127238143608501386748913101557009898150658575820629938002278219775, 997257689279372677514283619210836636614300158452093529514600199838068142396486134037017007386109125085407158301051043341979057106828323446568365155755029228764321606071570706177160628104380194933997887978358352635542083231251276954176390089217897860142320514069922496064511940697678212237246104876759339912061773343464739036544257850289092050938586896889738584367741661862680514682538821165830144274197453906789479542144108486664910308489409264702227665890617097394964030559716278203511244812030181480284579925557978784392395219643936994652495011813943744688309119309607227768123538827698769371378895348217212595257189300012466028999225475690216811722753143622517819685902543568692162611366021537387824481541907523791748670925735495010578276245655716444768982940027762287657448511871244460140972552148886740611127146621662742340445595699011345860806596131956268272248366673211386698913648588785221438588112958448696420493144618495090029097839017013198795272254711368652655054406399182416395677081996427622509889754467289939922440250934694870742549305881982496718546078219178207810395905530471013963922948343299845052515651695260409895288989627581464575, 89047047071978130889860320631433366432566201214170143836422081384667247113667784535557308451648733524881907537928709547289889492224974688503502393729296943659010494524287810128526660582647959768666714121129554567373937268603779999097351561994951610655046473173104578146890869585797744985020797751046249216287606595277554076338318672207143811343680410588050211933654469516077275676556475786739530184482238842650490104275076573800609090262626780142035627278497647338196766205893302722988827480852668706494970934683177723530738867271282507272985021080700875467973455135012888248320, 94960644542017428468769276226680106929729567403545303556192934929298168684086672241316250751871125943376599703424780721048241538595842177439035973230840175380734669038185536355287257675680127810360287445725952005871710906620556382890420781279727336230827310554323600853454548079194505625685812922124721435775930032142863884994710837271265854065582793517224703568506952642624878008736673647544056537646256200826855093052201836346219865480413459170101646595753535538233943489292812389838506258776615949629087444986673686295736769213297073772315437297319385180384694999761924653055, 4085764752977589859776019987906797700208787749178227190421317018736565179398403691149658679260889085474913127559406124572088196966675641160590592043128354750247425620075225183207827093343645658644589347047334170747815914998436481681260670195525727533003087146144472466376305421038387635535997291680083015619717281375427437013165090080480836022735959754877509080756421777526001158975522537524138023716556636432017967658919024140221662388707304128623742777623303974709012150493750333098349748870907073631343821141391293965456253784998836519306389456726352944942206828881090816116811531581742380122663051662520641228868861299300190389648527564954649789552385739583046551593407743750801002994807470344505451873635714552163134207329256026225434796292764575723263493604016574726893843564790676492747422284757362789542279182628429581875272185063045448884812751815385992187094249766266983417383507385684440130764036068599631892079154419081924599012863346221483916413064618341238994493321880275180538478619983189418536121840339334914494495936157919519000682022080430595654038736794932887564951740362263925491005055898980298077174077725026529421094780656137294315520, 88961456959725678273734777486216369407359140915068270315390661660969455333908459520518066270773432403221099412945652093709027477218228536187076503380878173304648101812843324566983305129408429676168392323792306580187445874743493077534457939311864661860873942214866938367780064645280377791407055802007023028585951482126820176791968574247430594864292464869216176534304290369780620021643454656393127644437756794197568143772049149594510118734632176311813239896026133499814867054634575129018977674421774403180477203759536565366917132170360074294771474899762795256171569910481661460480, 94618918093839117653275441002443355843902859987131156683334155439867725948603144959048461600080108872449373189603536517492059123124463095227528159173079307077021115916196071779940082940153411366978098936357235968141941563726521933094867724789476481415575501765508135365004741687054795126739095066331070212285618135933637426805950075787670123084915365795730870373960937528423076414891042297789057157729427252601175275692107672211040904153655174152451029744314198733346109943165534845742041199357481972733314146853476519468528896319728299685406171992360979518643803249006272839680, 2201493389541256665456060065050337480827794689413112131192607988321773069063941088345867733286316370471559198513640982471916031726394600816009409872138460750291049583214599483447694216758726090703353828178640136950158938453894328370540332838462151879936820757475111925274488623804308506259581023973223448485117499645007065420295814499694788112449333338416970082472184423357238117318057397667964658114737775605554134083601145149807443511193601585395947789449812949985754159201062175418728292653175273818326053039184442029667639171296866982770321255610010608213746435166571087385017737288594733566188136118204408816785200227146364782185829218135943987485645842911033986126211643935390650822229010092401207609056030864586491615040900663023105263681366177420597146733826684778833664172026796664803841054541687161486876876840740846021086765093145432125999816618249267226201668698852909305554819843331136430899879569711084858245611010965997485173757569209165079483827760804310174220613629535272317057189022852887967202818872041225586496457471798126602548789142183821008099486640287953489049398033773378375175821959443734703004565606356230641585924985585664000, 94965354262479997289974068018797867612598104054924454268461330511977835533343270019921584713146803888695501314534959543890786326723197521270204382011917187082773657843471370481425093108027699836614163354150858773420597205541968996563722864221018893201511936596470010661405618827244138529461383907680319067268507879638988924969748091338890285025295146085875029390430194833438154892616867877649346749084282994478207988334812259189818649771340698398969728982475567325093182131181053000053740333963018386846858835037240901843571808042884439816646776344906276626609104824757523578880, 94618918093839117653275441002443355843902859987131156683334155439867725948603144959048461600080108872449373189603536517492059123124463095227528159173079307077021115916196071779940082940153411366978098936357235968141941563726521933094867724789476481415575501765508135365004741687054795126739095066331070212285618135933637426805950075787670123084915365795730870373960937528423076414891042297789057157729427499931576748796641732713561920679096658967807899574556883003235897091792358728591674544335746957031041194394441344462505253659909855678790094608742903792168275822190138490880, 94966712835690353680706219497293375501887105012053055435461829237750816355244211686826969509668634065229799856201357281249212707913780793529195269160304786612207981537303822633195622559666422536495089096965735725598160561000068788969483080454083765404594040262473782721391504619950763405550490922744433768660597643339794224962547299243012717032904478557601084915984976234634292455274616213256642002383713800339175169666334496548549068316800478945758598901722307263610269523492521196929389449325432555241268124777151774868639842710601225195141137835649356338804088507325470474240, 94960644542017428468769276226680106929729567403545303556192934929298168684086672241316250751871125943376599703424780721048241538595842177439035973230840175380734669038185536355287257675680127810360287445725952005871710906620556382890420781279727336230827310554323600853454548079194505625685812922124721435775930032142863884994710837271265854065582793517224703568506952642624878008736673647544056537646256200826855093052201836346219865480413459170101646595092479569443697238883479855638963108428808026359058756631733083198698080230550745445973738963838151652846902236691782696960, 94965354262479997289974068018797867612598104054924454268461330511977835533343270019921584713146803888695501314534959543890786326723197521270204382011917187082773657843471370481425093108027699836614163354150858773420597205541968996563722864221018893201511936596470010661405618827244138529461383907680319067268507879638988924969748091338890285025295146085875029390430194833438154892616867877649346749084282994478207988334812259189818649771340698398969728982475567325093182131181192984100126446228855020222382565402081972676554636840379349983705910444928120544688778463190009774080, 1724611213790540625447236469288960969953358925933451153692663733515218617503477137558049997768882023680246349800008083849026985565987615648917753945967386398621959170091051923693654239400579272624643373982783102800830113985862946175971485047491452646006154843898178944028381210066338284972876484843938006054036915287838842618340263350454308967062406622021156593103503535076181520243679357921108408766602227745211614525140848430806883479870913476044775685869871084984510312010438832650753009220858001871668023830691822948095610787440851154120551408559125523327693128693246152924129875266977694214025341938371975690756396175523409567387720530603161181603286247012024615558237916185414701009154096479588677924381626015043277160062801405162948043089222443031330390996082554037208121999960195612568249475785289910813252346652878833706873633664677228917653100003956990426995766091082384003092610216917739088891101539530445768737119213589765190088879615090510595364428903835850268045455441786090740524499463609607665719418967174557291157669299222345410617206064671980560591645357371327326627298776356597763824452074343215087958507416670970573333997511904329728000, 94960644542017428468769276226680106929729567403545303556192934929298168684086672241316250751871125943376599703424780721048241538595842177439035973230840175380734669038185536355287257675680127810360287445725952005871710906620556382890420781279727336230827310554323600853454548079194505625685812922124721435775930032142863884994710837271265854065582793517224703568506952642624878008736673647544056537646256200826855093052201836346219865480413459170101646595753535538233943489292672405792120146510779316253563714621832615456476838680415482841420513774089874846202665916865403944960, 88961456959725678273734777486216369407359140915068270315390661660969455333908459520518066270773432403221099412945652093709027477218228536187076503380878173304648101812843324566983305129408429676168392323792306580187445874743493077534457939311864661860873942214866938367780064645280377791407055802007023028585951482126820176791968574247430594864292464869308713823703240911962154573411471699657557129413267689630156181795070376485726144305557342373723741282823255332436472711875174483339686281331189403863475936913683433984304190678467927998782970623006832272996914791740583444480, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433121645100254821910706116050511429385693384760821945061013834297888349260449304529816706537521430654172163529425554699193269557466436748321207672801234195422723807307678960779156798437592648465900172671661756715140983493033858838682852332282110533872401136889182528506176080720604792947031181386396542448498199920773079741187908144919728373748506178503088180451130357809573012725350111138605174090285352986736337064838075253181093062743735640661482544627578823010386593026535705263653197882427367682090237738014446063946172420733694176676467999592317533431523990060526635833202059852102577843153029630371719002541296698544583993633539693675598330968336943255901398495525654177818971629725120975864284174238574731342686026040903981540651235868799300901138004932537835552730816180326056428391673155667454873407906992713425507684220586542063010447360, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433121645100254821910706116050511429385693384760821945061013834297888349260449304529816706537521430654172163529425554699193269557466436748321207672801234195422723807307678960779156798437592648465900172671661756715140983493033858838682852332282110533872401136889182528506163943770972753094786432938109073168745980970169008355672252728354226903214253703037142562243708292722763560894419284673367255086090631933815347636002616097026618911522141097604280635467885711354148377015550965290173205561947062245990769998306103750491891110122396101586558681868413540401877560283751539476828946854588349827482025897666565425489349999426597183580636217284863413644554399277401239347970703870232061250553312749732070486782491326966583613251972624472587315947488826059461273144207298431833526955431861557641576424331113065837353955015085067573743099177804077465600, 94966712835690353680706219497293375501887105012053055435461829237750816355244211686826969509668634065229799856201357281249212707913780793529195269160304786612207981537303822633195622559666422536495089096965735725598160561000068788969483080454083765404594040262473782721391504619950763405550490922744433768660597643339794224962547299243012717032904478557601084915984976234634292455274616213256642002383713800339175169666334496548549068316800478945758598901722307263610269523492521196929389449325432525598493280024311058726136237673194732785708733864063085495577395648937160867840, 94966259977953568217128835671128206205457438026343521713128329662493156081277231131191841244161357339718367008979224702129737247516919702776198306777508920102396540306026338582605446075786848303201447182694110074872306109180702191500896341709728808003566672373805858701396209355715221780187455251056395534863234388772859124964947563274971906363701367733692399740800049100902246601055366768054210251283903531718852775889160417428972262134980552096828975595306727284104573726055271808606582336027403410192782541287287436634110543758630172592412457232531409260618430929910208921600, 94850781255073275004895959999010035615892356670412422518085937971789786219697189444234133539805792334302990967335417026663494846317341560761972899164562960100479026330267905682110442686495418813322759043429569139779420895242219837011277961899214670741587860763485233602595916975652107312613358970606645916535604474204408625577014891424565185716908107636977680068643629999230553775146758241434113720832285033536627620669926976839101963637245183892483502799982711865847176928043636604749121238458570358635918340483610216129188248338537076170938463746469928728087848202782795366400, 94960825685112142654200229757146174648301434197829117045126334759401232793673464463570302058074036633581172842313633752696031722754586613740234758183958521984659245530696529975523328269231957503677744211434602266162052687348303021877855476777469319191238257709790770461452666184888722275831027190799936729294875333969637924993750731658482178333264037846788177638580923496117696350424373425625029238086180308274984050563071467994050587953141429909673495918319767490634220308958062518843718112978076254374528409004110468262455430638683552369795157085857603552242479526482595020800, 89007829591972509744058881285529705361757040251724523482341018167353867388127268417555200658718569095591822968492028195543314621856804229293965451379174903909339683895657691347417377078676831165437324345206773214514941741046632658317739986733812299726076414014462358015298299702999840228581908582862138169435948749780974416546181537374809607390691013237558075757124127800538630844747332456709642215040203674500114215650028631883085913224429133824875860155660277809056029674040724709754935197222252524166072120276804204828468484674662497487100052372296769307866062884986547077120, 94966712835690353680706219497293375501887105012053055435461829237750816355244211686826969509668634065229799856201357281249212707913780793529195269160304786612207981537303822633195622559666422536495089096965735725598160561000068788969483080454083765404594040262473782721391504619950763405550490922744433768660597643339794224962547299243012717032904478557601084915984976234634292455274616213256642002383713800339175169666334496548549068316800478945758598901722307263610269523492521196921045750463689736641697446545849743975132842159798876219051066944059035062367284012583527383040, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433121645100254821910706116050511429385693384760821945061013834297888349260449304529816706537521430654172163529425554699193269557466436748321207672801234195422723807307678960779156798437592648465900172671661756715140983493033858838682852332282110533872401136889182528506176093400621422940011348133529167188798230596372946685413246133026942861419581634060871771885334106123893132447569823353950486981397463527820252011556359515455813417219505194078007486176206901542608566626141223483977122533369632411210666422856384871174938721616396049236336266990912698941688988867791706379528230979976760643085822237476861701278983801614027178538717653420095614886475927721569487526320341699187998655485995191212434750451281233428707710002137450759977021597093924112015715931115588715608459511909779127451724918862302996633910209965599488065040015582988829982720, 997257689279372677514283619210836636614300158452093529514600199838068142396486134037017007386109125085407158301051043341979057106828323446568365155755029228764321606071570706177160628104380194933997887978358352635542083231251276954176390089217897860142320514069922496064511940697678212237246104876759339912061773343464739036544257850289092050938586896889738584367741661862680514682538821165830144274197453906789479542144108486664910308489409264702227665890617097394964030559716278203511244812030181480284579925557978784392395219643936994652495011813943744688309119309607227768116004407103001221110171940394208425908604825270098723675626292340894003597114149243071302308586022872228166953135236437114852128765510120804787027159506438022724790866514824750707732393611455864690099817699480508737530407437121356999261287416058982747612347986425463189081637413132476294742378963475271895282500731402495228522505790169708911626388285714340426958613829546285895699492066813194396131313055011802569209348255075663397039725434340873314679100666817054480120494198944861379214339871392784387028267743638866446125971471935490669508963999704869640020944811626332160, 570465267396871037025331092651137792104623195168280777530523508276426081651852590839763664651520362877629380074332175883650050142516976312988120398474525002864734897897295591617696613032886374980565305059439110632713920207328867253609980366922460070645714054367341438701597360673284311376724150159105930482752951544764061606832858502896125188338601694773386795990376881148465967540572123835974284403031345084861833811436237489782622296411998243149984509593830750967493098413832068940064577575126814914728478881981830204756479407297995619313573417930342837442287874233972822317814649872410627352509684376488115257792751169884344496049446620466766027653261419872334683609302548704404867272884954278216040063205290067939064253565134579358207516566721763449232009537046921318853245673053866854745577468250990500243735547851749999673762329810210198064713313846006062241383742867820271863233574422705067244780988631514307351763208932350988315030864424057746046014121125497701953357602899586782893145084239860553396164244168869775241474309782470204409001603354973803272684798375566175663249012733897584639613611914355891672639249573857030721851129575013441601535, 3380942800981455759976383116677592706102689592985756731696345888819745310176037555749178475830439216282475283452123127341323656250052349963076312014125080615433853545453083911711059077241237782220724877475826389271103735591698112873711659703575197715989077503682892310451551925225835590591782125460338236644887379852939021128275071811462472907180660975558923227535998415093245985324601809924669001827289077837416328418319670042121573004521681661160123693833784315982740827635683519375963526918500456607681906876639315526475188704947328849260198762558831184784441484608418831551273700793720737991305969500684644491095022199753034903790669607770793243226003232947610212286537243623439329855475348661562491440847022433043994874691183801253341290528291878827311556824439556798066864265361925516222148200336086748545450575965149478428839017026339523360205461682181945996263725582796840719265207602546295415368631498932191550445943124624429274428675439366373092487871816664303868355512590070578343289245705542380987687820122852872739425635801168401004522541253389174850330734462578764014744800412673237620090265420258168547684801922627625462041404288894968528895, 570746972533896584886796043926860961052108851924630587239130327955517805482912299052289485089186304215389354926596192458696517541936910567158471785720678984167092043191948692992379541425946588038325636538307390835830375221675592681709165503529872565782487410674280866943073265933082469534790089220537424765294148509309600972469057527755182592238705101530244059072969170437315587265474361217263176583947614338687794828837899760859178853286202259567614680625652482692291729970226929809488926452338192956609466168990878405348561228113073889574008091186198835751492417952845933445325942693726374115620561853684623343710233522143532030055301764302195774749270254000854944837277737162911638650291245810325512308975628150537237517240596261300811166301205037021788591406741869510808284713716219548272529533205839597213708937029591500625801575353605272032753950898447484549615184902146160048570179807897786902673971899813737788460089968448667594050844399761196798536322314697363421541124005496115779281523305783972062571726259353607107161972967336823142369867361394050910555495362844268908853428651442514861227153300899337828891598577322480197457249466913013104640, 715552552253824816049332343487667689128643402102283820907780520746344311336777921511196569720167787325432306037034468295511657686894069276216977909601047926407176311418469331494232235044167137173666409110078149519087068884525848854991253481805402723368964207130494254588606680899520054171307043445265057370864808797925373400345232991231688150835180140032475501775452373013060789780301439876937963357928200080828462140481837410108353434285392847072056634068885372596332474164855408779162367600652139599297292916509778192310574404565666734217821755957945435483765400436496100256823183091356238110232694743886122508426252566082564717820482456911146907588280020722810074333397564365456789546843704327642606358427427522631523351697824495419075056383241252194125862698663263909651059155346786981785465452588024387025872109574558030708366804591351495148444584971710168063300344637587086558677115538682837335539237490739272214745352188035061406978638126095533373498302867151726212610207145678916432770282331656996989557634950509007627015915800198321111856487778697223508517352593299538782612350198708644832584584928489334417159960534255394033901052912054829055, 549970143467815767707338082184736323049287904095143763177054449829834883920002865293729594908889291084836400507803351665145323676703706137918834261098326092197251214561302874619533866604194576505379967332539404175827251291412429285241211353784317795647220423662280708072234886972358388743235992069501242442069646431463303522579393951938404942377452504322481170786091493307559119417917635607894467704853905847248322141031494868926255118913566403121498025865709073414122294246772407004076932896010142672871879882106412499132698823382287536716616581140951903039448523606650329694768687469743081408809892614753120482204787010407544320088085379710901535932866072185900461384004465412463453547395763085198089703627575584946100731520882144521546268288990795079912760974192223328301119750459135494560175955391539374941172552562464993128493774145800681014319613913319033831625972452908703391885811040794899913349074905503835063259271588086367768927870945967751308570483134330163777735144491814233433439874274584593370950993408389754558199120161164500938454145461002970166725031384670744900825466926320187109673850455823815838570955895303615006262253584384000000, 420944889868328197570719177273361232597842061492177484425839329635152213205632691617781302848152800507748681913597286758366362110321604991193008041485815572033673217010264077054833839248371801958663259453937784427832588231843530919202217487793862007812095397583153269228308813782362285812271536452022945094956532899155197124320298596644937507215586814158849224560615483147427947706969216696951484079081728522380680583018240940732412275766688654588595263199267062055970436362085495142083479260116297903199134200317854099790151928521574065989128135311733628687055474192170419467919567100270222720973318527227455182188477707823071067041631917517582483666239244203171052508113077239873559930977998486274443337543809290474580114106931908468893993995540111916375166930282969210586709209180071260500218639659796453966369669491733140382866430083185125419947130429458663739296151383630577392186902707272093866716709543513988486940576317181690862591393627822997848172485947522665747480338156153286263550138422389789588750750864561037137512247676547329172275522084309798599463424606064204888262556136035827773830748480966062313147455584277872408227352584982102015, 420944889868328197570719177273361232597842061492177484425839329635152213205632691617781302848152800507748681913597286758366362110321604991193008041485815572033673217010264077054833839248371801958663259453937784427832588231843530919202217487793862007812095397583153269228308813782362285812271536452022945094956532899155197124320298596644937507215586814158849224560615483147427947706969216696951484079081728522380680583018240940732412275766688654588595263199267062055970436362085495142083479260116297903199134200317854099790151928521574065989128135311733628687055474192170419467919567100270222720973318527227455182188477707823071067041631917517582483666239244203171052508113077239873559930977998486274443337543809290474580114106931908468893993995540111916375166930282969210586709209180071260500218639659796453966369669491733140382866430083185125419947130429458663749041465395030541850229892588189697230652792549271665067842700859139431623097994972378173460807448634350854537774212881263282400213591442579213845459795962091451828497696746567850129964079142360024083692511312856651997183985279428121028668979994346224870922346121555766536445720939315855360, 420944889868328197570719177273361232597842061492177484425839329635152213205632691617781302848152800507748681913597286758366362110321604991193008041485815572033673217010264077054833839248371801958663259453937784427832588231843530919202217487793862007812095397583153269228308813782362285812271536452022945094956532899155197124320298596644937507215586814158849224560615483147427947706969216696951484079081728522380680583018240940732412275766688654588595263199267062055970436362085495142083479260116297903199134200317854099790151928521574065989128135311733628687055474192170419467919567100270222720973318527227455182188477707823071067041631917517582483666239244203171052508113077239873559930977998486274443337543809290474580114106931908468893993995540111916375166930282969210586709209180071260500218639659796453966369669491733140382866430083185125419947130429458663749041465395030541850231956238701945915689796973426905142505706419578538858567992633003656409970316760375590898779670522622731470345661323438239130320339000285945059319592142126695885853655453928390422461474218578319147527489627218573660495013365700116574921566798575407813836411161779634175, 420944889868328197570719177273361232597842061492177484425839329635152213205632691617781302848152800507748681913597286758366362110321604991193008041485815572033673217010264077054833839248371801958663259453937784427832588231843530919202217487793862007812095397583153269228308813782362285812271536452022945094956532899155197124320298596644937507215586814158849224560615483147427947706969216696951484079081728522380680583018240940732412275766688654588595263199267062055970436362085495142083479260116297903199134200317854099790151928521574065989128135311733628687055474192170419471862157878167888262266343716845479131279996969666396045547271600089369147048131117520728765496967297912027296997765127117619544920121432150854008794490662989621539526553621651257598234600547379489433405838885931817504119340741522906828546492359740419673389370246401304960399946660737614971675072667229026910145009797642657239577928745728227482516951132371252838899266451003495732439929558770067895864095342771353873070807828057394025205612680967272936191942462175279397878332415218208735269406483552291364604957922247561670625293897577990186806779981881716855260064704049971200, 420944889868328197570719177273361232597842061492177484425839329635152213205632691617781302848152800507748681913597286758366362110321604991193008041485815572033673217010264077054833839248371801958663259453937784427832588231843530919202217487793862007812095397583153269228308813782362285812271536452022945094956532899155197124320298596644937507215586814158849224560615483147427947706969216696951484079081728522380680583018240940732412275766688654588595263199267062055970436362085495142083479260116297903199134200317854099790151928521574065989128135311733628687055474192170419467919544457383383447794449335919196717366994358537594380924956938754699469967890216421414639232749240964301917569871369530300670317700754752824731994967138582978321932431665909386866342736304257545904613495598788724207496048691466580537032732273985270331498035649788924420182367217681582471144367799228665702318739978925338866836722745111947953480420775986256603832147271136395555461523475262544159925347642722270143861279718433810748441659868218590656346926897548353887485650228839576434714013930383611884616360265371802012104992475955966597862641221080533580329183488036044800, 420944889868328197570719177273361232597842061492177484425839329635152213205632691617781302848152800507748681913597286758366362110321604991193008041485815572033673217010264077054833839248371801958663259453937784427832588231843530919202217487793862007812095397583153269228308813782362285812271536452022945094956532899155197124320298596644937507215586814158849224560615483147427947706969216696951484079081728522380680583018240940732412275766688654588595263199267062055970436362085495142083479260116297903199134200317854099790151928521574065989128135311733628687055474192170419467919499171609704901436710953302679787724027659966641008691606981228933442571192160857901812682021568413158632847658111618353124278014645677525035756687551931997177809303917504327848694348346834216540422068436223651622050866754806833678358857838489530228761246782996522420652840794127419934840800630424842322582414522231828867076749148307866886560109693595388086313654557763190970039598530742300984815366615860237904483562310521853067823477875533697694016285339550403317905906517899157136313269777157811169139834541829575979820504332713930500771585459910827126645153621312798720, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202459881175274161822336645527673967676545559011393926443193191162322728117747552233426120836819057843163599653877397274204934831870653131298049595420708155079381068110791809811897797936050456844934105457149968905040888176553588923621571375405848208023038656568212359969812705130411880508359187306456779434166165089074350022162753556510361539916946563472814165989525189078594641267597041761362501757148663925666612264186810994628022267878664106901298123630287783736367772563764020787384085144303143473932971795750765947223112866572776368396528565293899117233035954644698601950806015, 562067873808437721002272812256489129967741594912204388888465257537088817832858998703020696643234096282570587722492597825967186060571607896688714542014744109844088696556682149876194052919144909403816492655006788547448600886535258118286942516144247906454111333920024894556838505409835398344300546839335051297078339739036342348746162380189108682766816936096448711144057687710200279415697917469717652624228020624461075387065068386727748371219917510916217747298603521970229132215910127397471105851393980278557698453230807692123490668940749573193709462133695214987454330002621926005924744937216959550021018536608906184828921675338944278591279733654641688307204567435071944539244767297907037817645929120149412934863574795525462910820341089726785546245486489354549878753544596883983854415470118564846763690224621480074611477294224067915341867570522860263576278882966060418470817770160832720564360058817952096446476033654627774452256630462639591131104969344880315243577539983820704960501425828761326684530931852382730146009661299293724814001832146803395279222298347415487018293289391438267709369881863133822108231147189184637255258208022374816808551776737338327040, 139239752842780336105767901550192285112185305142367775819019650543428382145924479091960865182211462747773829649580711711898962690387350820841620795331834269676527922357162702371905446188158744198331780585657581311377573885118102820017080880381366871038739090643725027752403553984204127746332475020528662553759568353615831488121273737587533607112180057301586141968326194297808222804731835408059303162812474696419663181355969864175855401562672236958424231377535337257338879967224625717734602048738256022211847191269653507708331113443303805554454879455735319482511755319059291956626745784523459610095841330719369264706125448635537061186488082087835387657405115682909824532924618733102182524686466376802197567205726692301316438645249965865244259512266539359793297235334777255547668546827377733548153684810699483992980491650232188343620886688111157379310077988036355507854117057742392055581517514552435973733441244083551790059540219502411842611417924372245325971296747861197563959232246820400127111072498971123181268660380729171449849062809928595804011515664062160728766437327941316509001885750389463656684324531027496628394480453329391061150264703557042175, 2931900511720945819215579562544697691307537675169406623967783613176864367377838852643898166581193366010056132685994233181757728942624936078831309882881647335792558493176121952506552395369012974058271609602858458782816176234249128186998350651564147452779419712920574389290997476905131820097910896056682434330974514596898195367293884216279794641501325209605440419485681772799944945114479245142470243772794356534205701205348318208037499969995440324151044921094858778496538414617200787754071742124434309591842251134164470380954220541755943860055032576656068084316279699168472085329975905091937653680533167313583232436123058296757754681161583068789986279031400328385953113454654438385147666753867046314028333974510656695357634089928593362625760591928424458796046280306839723191396302969158755997561757665830489792360725805051160484003813620247290865475594451985872399160125017750378358479315087571227118515570501383976927576942183908450661030737139805823521487914118997110308345894529996462906640448764640615428268634994494450140484331734624353472202427186350418710890685337070426961234487625308164442241842006381163049238288371336217382695299237078703800320000, 420944889868328197570719177273361232597842061492177484425839329635152213205632691617781302848152800507748681913597286758366362110321604991193008041485815572033673217010264077054833839248371801958663259453937784427832588231843530919202217487793862007812095397583153269228308813782362285812271536452022945094956532899155197124320298596644937507215586814158849224560615483147427947706969216696951484079081728522380680583018240940732412275766688654588595263199267062055970436348791049949753689718458140206551513037253223633151993016909080467923306683704142473532272012035051797389324391908373296288189269200779411405091249696301520481617842757062421798683032400730925167175212250833667472060742484854087123388608602658998176961957583327766522727277716735640220835014629104029283360159593217231946837035373924342304473127343511178821706873399468933458697747926322522047677257002569387218287859406653260880914722938351257022776181421244387405275504763995201608965173712675816967979048446009158415489689350613375723800725904061936722286714081661468348162148741209644041140831733218681542257460870512334160496577425901377581455462765306941215273597430608691200, 2931620957004813596146950221584056378611559542510433530363822647083109221591291050600933611948395103613805775962373453374459707859231108193013403926072486896332204074181428035111828878643075358046753723402454821940028854464286728907205266164854501465239110275364069613173502303746553495208227139736177898020055769517578194470097656176343325462058474500610085883602193241444597994242438856901496533974938516816668487981972622824526413310501955422362556965109081487471929085591770671667304170487958246583641555638123674556783628229125409146607675707399528536789171322858740478476081898275225655093411138856835842844003893168167876354605378132226997255755791988209468129521087992757268813080456361895690916973765839555500009592369804571723180476078536796501616720812498278841472775387164732018741338848068351935035446312588803623540478386472975750165493869483138044315752037865687468647243419666396950524426833878451706516437271777921386055186743835320911584808240123971237895464914320691242368756000889323128200892466051481490737220495559896031559642616340737440918584288291796677688790261188651145891556069369728534476535655741282315728756641324476552708095, 141390173736105128941378216632048536619709402519083880464873235880006426657830648653226670049890404257391958292817479460345278716493719173287051232325376111679254222316346682331317113310755790440777059050300941640510818269444251126117730778147874467502657841078377151733135655204037396128515215947486634176211453579154299928092258660175758064364877818804313341072084127800477075666580975723241686223242010985167457207322857429645752782281786866100639277421976037446641410931969408374511842784053289702503638159522029929197839297986860618632258878772186101578679164460563565543045695334332366886316840066199516839063802964700510026105546047249689454283038643994533183655690554791293517630421249229791516302664290708095893759379312352167589532028499160703568550481352784677997224647827227765132721758618521775422018726625444211035920316866112523996977174636594099637112606993902176762667699190014957634117217385523392426692737136217264670064619444947680809075254520303264620922574383269135291859020132433395580441492392590423589786288733518921475758009938920174310424124343081374293036863786005492148693164438244274262925999056482563657532337802398662655, 33451409811337146152545158834585384388167977767851544844736910099473915916084397152660544070396694388242204642030349902893780523104139498553004520262288508733909640590076196253618040842339002085918140476375952439914466331481481512625184647181350543693604102073839777613273383550421364636139172174526467065955913597170030435078648709551772600908653203496048627458282474084141007905709764457898355292276782612939962844509641456709541657801886835835362535359430348820532598391836103405271074823093944845648947853386816572698553070440834001826126148984499733186930916943692557524699867869853953957498553953981754124796125223081407873056718037525555930058972819085973140338200066545437126030987549332644644755972494413490050987805029170733312097614996946469279160346438714642204320040822206319001802204456474953093422001669804604313967260044728452138514572430170453931519101894712283774738591070576329171221727587686338107810670787392956947940737892226765863359890591811410135989995173989068987579116417317055684507299421979747103194061114381943044204594242731980334554139042183811992237011393269626577281972806088198352829119743202997963097476143236775936000, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202458698384455060419110350298602297314281938665605802159687969465430698851940318656447456515657195968595632664770860574088971844076366452178468891683232556084061427973895104062914477863835639378384022993883551844513199299749824018105711459150639016972132838590293650967238243135709084058425059625304272873700444339674382667922772656118933749080721783506273565473283126955945768953827672838528525801116518744149151933797515500954025261238353707083914359989897004722385287246818487804069422846736614823425666031091686862174084541355402173962309649744902521285512694699355628256624640, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202464615214197196022935542831256797950632368779905679116350895672193731323716176867869061185952476548642465208883404616546195452221319915702653941081741304812996931310197244831552325845582362007515849936371261970033752859537701523578936566217711626206158452265980237297637523234150961997416753307582024718813661343340719477007661916399469762409595123092708388205355861856489329033444342929304462684093157657299605849871877206206286851467694233490826661195563140756720256081605685349575087593560196493978996315228930928539985389708342238098821372743640675436970549667100404509310975, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202373586682437191386344544861941839263055589311882122801272717030524480827106561074895054712670419661683239985414444530404401692319374277660777817320058909007326587065202934589515849602578588495292936855830705985394768695152811454273569581945557254050340644753842022820950967994711748926385462635727501611192916879113124522809845602890440166537666429697318165860522821525113159442367875815229794765062823298195194353002326308519979027685636823290595686188394891525034159324857459306462435034118163707177668401157887726879247169312865495696140447859528845340205220008700312079564800, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202464264458897890551939974905998393136698975586961681140889012744922601279268476665758818027007134201856653789978092104046444727814186118623554556330176551356153852147526660528718337027199486279796175762196102717584676367061658867592111065057505798388160217309911105097000417228428126175762131066021950805303836101556581981993271010902123353015897218642935214961481066356646344567632001012140984201675688361120762492328584703839705109933117440414258476214040040794073973435749613120509405100602576491066293193161974755884092794917302061237641706063514868646430276241410294242344960, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202464612253639741787967405684493243156356959831986603039641140418720484369675117732486596534916722727049434216644689924810201881398975436321856223440163776835689039013147768279571592566818999290965692752356711217342132586058932414447985680413170405672149235848408070744356803991361022144040942461878364168860211081063988138791427608125578695609845207755697085176023090395352555783672384586056451786520342647668500492222558930664042618097280585719051783783197448902604237595329940106860592448852544441648801147139898431139492905863692934163151441029358157023250436526668613439979520, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202464334034828425928600345213590844334479188548478629628154025785916250059610078640875210045899008429772416554043182498170913138860908864454118127138263351297055007449697054984540885266741534366063827671800009603498069830403056803210691060131341633155860559543906323273622444404587114202228844459030921779448878498580109473419152240336913223065086911582143485580083540599155101762559610948778272809835285461265917274102526165114539588207798568558497191401729677721100531811172161365266728330816977908427747818685709564191264483314673447023291212773487555625434560237849428923252735, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202464610895066531431576673533014747648467670831029474438474139919994711388853216790819691150120200896872899918103023527072843455017784853049597232553015389236159604689453935827419822037367360568265811826613896340389955022703474314655579920196937340799946153744742066972296818105568315519164853354863300054158818991300287333491434808917674573177837598423225359120497535613951359646109726837720844491267043216862639525041227408426683887678735125938504994913278202162665720507937628778647763185849447864113782261580523361337300820657822712287940005801967435787456321216624477979279360, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202464612270621906917422289836386724350205575944498567147155727924954556531935391494257432852226679249926640895376460754781918861728740318612759460826253131680683156942193941185223489698437144774999441263928496403304034805600875640695390752415873318983051774374703895791507553814933430976851893575716052470293978482186034398857677518115677497140245302872352981751717159830120070735391917807910646877711008890553573754312325574692009602227512403966308618644071439486853469058922344138447299200752348985471721632095002619866716984790490094701603498541884315944548134189073718895968255, 2931618806583920271354114611268974522360052018413056814259176793497772643546779144431372346143527424672296157833730216606711261543205001824660958495635493354490201347881468851131869466975952761000511278123990178579699721219902402758899165514956734957642646356613634961049521571645333661939844956995250940048433317632352656001657685191420737237601221802848583156403089483511095325389577007761181351591878087280379740187946655936960943413121236307733414750063037046771739783060805926884647393247222931549961263847155422180362138720940865589794597903400212086007075155449598974202464611183763338632309704115203927943894144743732864266222127525973938147277870740923908544389461785785413456543127636592032120623787851994952268116534421601059609483238875223502073274875833796839536523334244501742292754916509160861466144242886867085289308691771092773859565106299265676951022290104001178532864810375073754617683278749354199194639215406375600907296716004999113825341791609242161041508369345908884980567260356902122617892676036141871187548136042094902655389008494935892989404237605886839973774761890563670265304879951364789060865881066093170306887259240889724174335, 420944889868328197570719177273361232597842061492177484425839329635152213205632691617781302848152800507748681913597286758366362110321604991193008041485815572033673217010264077054833839248371801958663259453937784427832588231843530919202217487793862007812095397583153269228308813782362285812271536452022945094956532899155197124320298596644937507215586814158849224560615483147427947706969216696951484079081728522380680583018240940732412275766688654588595263199267062055970436362085495142083479260116297903199134200317854099790151928521574065989128135311733628687055474192170419467919499171609704901436710953302679787724027659966641008691606981228933442571192160857901812682021568413158632847658111618353124278014645677525035756687551931997177809303917504327848694348346834216540422068436223651622050866754806833678358857838489530228761246782996522420652840794127419944586114060958896151112180511448435636696637188023399533123573789174097773266277931409161279633816328847563440202832494999842937772783628574884590373478095907300712443665868532974934332687371659196560936550888545971150480553029648116475284009234781670822940985983348969762813962935263559680]
def dec (l : List (List ℕ)) : List (List ℕ) := l.map (fun s => s.map (fun i => ELEM.getD i 0))
def F8 : List (List ℕ) := dec [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 6], [0, 1, 2, 3, 4, 5, 7], [0, 1, 2, 3, 5, 7], [0, 1, 2, 3, 4, 5, 8], [0, 1, 2, 4, 5, 8], [0, 1, 2, 3, 4, 5, 9], [0, 1, 3, 4, 5, 9], [1, 0, 2, 3, 4, 5, 10], [0, 2, 3, 4, 5, 10], [1, 0, 2, 3, 4, 5, 11], [1, 2, 3, 4, 5, 11], [0, 1, 2, 3, 4, 5, 12], [0, 1, 2, 3, 13, 4, 5], [0, 1, 2, 3, 13, 4], [0, 1, 2, 3, 4, 5, 14], [0, 1, 2, 4, 5, 14], [0, 1, 2, 3, 4, 14], [0, 1, 2, 4, 14], [0, 1, 2, 15, 3, 4, 5], [0, 1, 2, 3, 4, 16, 5], [0, 1, 2, 17, 3, 4, 5], [0, 1, 2, 17, 4, 5], [0, 1, 2, 3, 4, 5, 18], [0, 1, 3, 4, 5, 18], [0, 1, 19, 2, 3, 4, 5], [0, 1, 19, 2, 3, 4], [0, 1, 2, 3, 4, 20, 5], [0, 1, 21, 2, 3, 4, 5], [0, 1, 21, 3, 4, 5], [0, 1, 2, 3, 22, 4, 5], [0, 1, 3, 22, 4, 5], [0, 1, 23, 2, 3, 4, 5], [0, 1, 23, 2, 4, 5], [1, 0, 2, 3, 4, 5, 24], [1, 0, 2, 3, 4, 24], [25, 1, 0, 2, 3, 4, 5], [1, 0, 2, 3, 4, 26, 5], [1, 0, 2, 3, 26, 5], [27, 1, 0, 2, 3, 4, 5], [1, 0, 2, 3, 28, 4, 5], [1, 0, 2, 28, 4, 5], [29, 1, 0, 2, 3, 4, 5], [1, 0, 2, 30, 3, 4, 5], [1, 0, 30, 3, 4, 5], [31, 1, 0, 2, 3, 4, 5], [1, 0, 2, 3, 4, 5, 32], [1, 33, 0, 2, 3, 4, 5], [1, 0, 2, 3, 4, 34, 5], [1, 35, 0, 2, 3, 4, 5], [1, 35, 2, 3, 4, 5], [1, 0, 2, 3, 36, 4, 5], [1, 37, 0, 2, 3, 4, 5], [1, 0, 2, 38, 3, 4, 5], [1, 39, 0, 2, 3, 4, 5], [1, 0, 40, 2, 3, 4, 5], [1, 40, 2, 3, 4, 5], [41, 1, 0, 2, 3, 4, 5]]
def F7 : List (List ℕ) := dec [[1, 0, 2, 3, 4, 42], [1, 0, 2, 3, 43, 5], [1, 0, 2, 44, 4, 5], [1, 0, 45, 3, 4, 5], [1, 2, 3, 4, 5, 46], [1, 47, 2, 3, 4, 5], [1, 0, 2, 48, 3, 4], [1, 0, 49, 2, 3, 5], [1, 0, 50, 2, 4, 5], [1, 0, 2, 3, 4, 51], [1, 0, 52, 3, 4, 5], [1, 2, 3, 4, 5, 53], [1, 54, 2, 3, 4, 5], [1, 0, 2, 3, 4, 55], [1, 0, 2, 56, 4, 5], [1, 0, 57, 3, 4, 5], [1, 0, 2, 58, 4, 5], [1, 0, 59, 3, 4, 5], [1, 0, 2, 3, 4, 60], [1, 0, 2, 3, 61, 5], [1, 0, 2, 62, 4, 5], [1, 63, 2, 3, 4, 5], [1, 0, 3, 4, 5, 64], [1, 0, 65, 30, 3, 4], [1, 0, 66, 3, 4, 5], [1, 0, 67, 30, 4, 5], [1, 35, 30, 3, 4, 5], [1, 40, 30, 3, 4, 5], [1, 0, 65, 2, 3, 4], [1, 0, 67, 2, 4, 5], [1, 0, 2, 3, 4, 68], [1, 0, 2, 3, 69, 5], [1, 0, 70, 3, 4, 5], [1, 71, 2, 3, 4, 5], [1, 0, 2, 4, 5, 72], [1, 0, 2, 28, 4, 73], [1, 0, 2, 74, 4, 5], [1, 0, 28, 75, 4, 5], [1, 0, 76, 2, 4, 5], [1, 35, 2, 28, 4, 5], [1, 0, 30, 28, 4, 5], [1, 40, 2, 28, 4, 5], [1, 0, 2, 3, 4, 77], [1, 0, 2, 78, 4, 5], [1, 0, 79, 3, 4, 5], [1, 80, 2, 3, 4, 5], [1, 0, 2, 3, 5, 81], [1, 0, 2, 3, 82, 26], [1, 0, 2, 83, 26, 5], [1, 0, 84, 3, 26, 5], [1, 85, 2, 3, 26, 5], [1, 0, 2, 28, 26, 5], [1, 0, 30, 3, 26, 5], [1, 40, 2, 3, 26, 5], [1, 0, 2, 3, 82, 4], [1, 0, 2, 83, 4, 5], [1, 0, 84, 3, 4, 5], [1, 85, 2, 3, 4, 5], [1, 35, 2, 3, 26, 5], [1, 0, 2, 3, 86, 5], [1, 0, 2, 87, 4, 5], [1, 0, 88, 3, 4, 5], [1, 89, 2, 3, 4, 5], [1, 0, 2, 3, 4, 90], [1, 0, 2, 3, 91, 4], [1, 0, 2, 4, 24, 73], [1, 0, 3, 4, 24, 92], [1, 0, 93, 2, 3, 4], [1, 35, 2, 3, 4, 24], [1, 0, 2, 3, 26, 24], [1, 0, 2, 28, 4, 24], [1, 0, 30, 3, 4, 24], [1, 40, 2, 3, 4, 24], [0, 1, 2, 4, 5, 94], [0, 1, 2, 4, 5, 95], [0, 1, 23, 2, 4, 95], [0, 1, 2, 4, 95], [1, 0, 23, 2, 4, 24], [1, 0, 23, 2, 26, 5], [1, 0, 23, 30, 4, 5], [1, 0, 96, 2, 4, 5], [1, 35, 23, 2, 4, 5], [1, 40, 23, 2, 4, 5], [0, 1, 2, 3, 4, 95], [0, 1, 3, 4, 5, 97], [0, 1, 3, 98, 22, 4], [0, 1, 3, 99, 4, 5], [1, 0, 3, 22, 4, 24], [1, 0, 3, 22, 26, 5], [1, 0, 3, 75, 4, 5], [1, 0, 28, 22, 4, 5], [1, 35, 3, 22, 4, 5], [1, 40, 3, 22, 4, 5], [0, 1, 2, 3, 98, 4], [0, 1, 3, 4, 5, 100], [0, 1, 3, 4, 5, 101], [0, 1, 102, 21, 3, 4], [0, 1, 3, 103, 4, 5], [0, 1, 104, 21, 4, 5], [1, 0, 21, 3, 4, 24], [1, 0, 21, 3, 26, 5], [1, 0, 21, 28, 4, 5], [1, 0, 105, 3, 4, 5], [1, 35, 21, 3, 4, 5], [1, 35, 0, 21, 3, 5], [1, 35, 21, 3, 5], [1, 40, 21, 3, 4, 5], [0, 1, 23, 21, 4, 5], [1, 35, 21, 2, 3, 5], [0, 1, 2, 3, 4, 106], [0, 1, 2, 107, 4, 5], [1, 108, 2, 3, 4, 5], [0, 1, 2, 3, 4, 109], [0, 1, 21, 19, 3, 4], [0, 1, 19, 3, 22, 4], [0, 1, 23, 19, 2, 4], [0, 1, 2, 3, 110, 4], [0, 1, 19, 2, 110, 4], [0, 1, 2, 110, 4], [1, 0, 19, 2, 3, 26], [1, 0, 19, 2, 28, 4], [1, 0, 19, 30, 3, 4], [1, 0, 111, 2, 3, 4], [1, 35, 19, 2, 3, 4], [1, 40, 19, 2, 3, 4], [0, 1, 2, 110, 4, 5], [0, 1, 3, 4, 5, 112], [0, 1, 3, 113, 4, 5], [0, 1, 114, 4, 5, 18], [1, 0, 3, 4, 5, 92], [1, 0, 3, 4, 24, 18], [1, 0, 3, 26, 5, 18], [1, 0, 28, 4, 5, 18], [1, 35, 3, 4, 5, 18], [1, 40, 3, 4, 5, 18], [0, 1, 2, 114, 4, 5], [0, 1, 23, 4, 5, 18], [0, 1, 2, 4, 5, 115], [0, 1, 2, 4, 5, 116], [0, 1, 2, 17, 4, 116], [0, 1, 2, 4, 116], [0, 1, 17, 4, 5, 18], [0, 1, 19, 2, 17, 4], [0, 1, 21, 17, 4, 5], [0, 1, 17, 117, 4, 5], [0, 1, 104, 2, 4, 5], [1, 0, 2, 17, 4, 24], [1, 0, 2, 17, 26, 5], [1, 0, 2, 118, 4, 5], [1, 0, 30, 17, 4, 5], [1, 35, 2, 17, 4, 5], [1, 40, 2, 17, 4, 5], [0, 1, 2, 3, 4, 116], [0, 1, 17, 22, 4, 5], [0, 1, 3, 117, 4, 5], [0, 1, 2, 3, 4, 119], [0, 1, 120, 3, 4, 5], [1, 121, 2, 3, 4, 5], [1, 35, 2, 3, 16, 5], [0, 1, 3, 122, 4, 5], [0, 1, 2, 4, 14, 123], [0, 1, 2, 4, 123], [0, 1, 2, 4, 14, 124], [0, 1, 2, 125, 4, 14], [0, 1, 2, 125, 4], [0, 1, 2, 4, 14, 126], [0, 1, 4, 14, 126], [0, 1, 127, 2, 4, 14], [0, 1, 127, 2, 4], [0, 1, 2, 4, 20, 14], [0, 1, 21, 2, 4, 14], [0, 1, 21, 4, 14], [1, 0, 2, 4, 14, 73], [1, 0, 2, 4, 73], [128, 1, 0, 2, 4, 14], [1, 0, 2, 4, 26, 14], [1, 0, 2, 26, 14], [27, 1, 0, 2, 4, 14], [1, 0, 2, 30, 4, 14], [1, 0, 30, 4, 14], [31, 1, 0, 2, 4, 14], [1, 0, 2, 4, 14, 129], [1, 130, 0, 2, 4, 14], [1, 0, 2, 4, 34, 14], [1, 35, 0, 2, 4, 14], [1, 35, 2, 4, 14], [1, 0, 2, 38, 4, 14], [1, 39, 0, 2, 4, 14], [1, 0, 40, 2, 4, 14], [1, 40, 2, 4, 14], [41, 1, 0, 2, 4, 14], [0, 1, 2, 3, 4, 123], [0, 1, 2, 3, 125, 4], [0, 1, 2, 4, 16, 14], [0, 1, 2, 17, 4, 14], [0, 1, 3, 4, 14, 126], [0, 1, 127, 2, 3, 4], [0, 1, 21, 3, 4, 14], [0, 1, 3, 22, 4, 14], [0, 1, 2, 22, 4, 14], [0, 1, 22, 4, 14], [0, 1, 23, 2, 4, 14], [1, 0, 2, 3, 4, 73], [1, 0, 2, 3, 26, 14], [1, 0, 2, 28, 4, 14], [29, 1, 0, 2, 4, 14], [1, 0, 30, 3, 4, 14], [1, 35, 2, 3, 4, 14], [1, 0, 2, 36, 4, 14], [1, 37, 0, 2, 4, 14], [1, 40, 2, 3, 4, 14], [0, 1, 2, 4, 5, 123], [0, 1, 2, 125, 4, 5], [0, 1, 4, 5, 14, 126], [0, 1, 127, 2, 4, 5], [0, 1, 4, 5, 18, 14], [0, 1, 2, 4, 18, 14], [0, 1, 4, 18, 14], [0, 1, 19, 2, 4, 14], [0, 1, 21, 4, 5, 14], [1, 0, 2, 4, 5, 73], [1, 0, 2, 4, 24, 14], [25, 1, 0, 2, 4, 14], [1, 0, 2, 26, 5, 14], [1, 0, 30, 4, 5, 14], [1, 0, 2, 4, 32, 14], [1, 33, 0, 2, 4, 14], [1, 35, 2, 4, 5, 14], [1, 40, 2, 4, 5, 14], [0, 1, 2, 15, 4, 14], [0, 1, 3, 4, 5, 126], [0, 1, 3, 4, 18, 14], [0, 1, 22, 4, 5, 14], [0, 1, 2, 3, 4, 131], [0, 1, 2, 17, 13, 4], [0, 1, 2, 13, 4, 132], [0, 1, 2, 3, 4, 132], [0, 1, 2, 4, 132], [0, 1, 21, 3, 13, 4], [0, 1, 3, 13, 4, 133], [0, 1, 102, 2, 3, 4], [0, 1, 3, 22, 13, 4], [0, 1, 23, 2, 13, 4], [1, 0, 2, 3, 13, 26], [1, 0, 2, 3, 134, 4], [1, 0, 2, 28, 13, 4], [1, 0, 30, 3, 13, 4], [1, 35, 2, 3, 13, 4], [1, 40, 2, 3, 13, 4], [0, 1, 2, 13, 4, 14], [0, 1, 2, 4, 132, 5], [0, 1, 3, 13, 4, 18], [0, 1, 3, 4, 133, 5], [0, 1, 2, 135, 4, 5], [0, 1, 2, 4, 14, 12], [0, 1, 136, 3, 4, 5], [1, 137, 2, 3, 4, 5], [1, 35, 2, 3, 5, 12], [1, 2, 3, 4, 5, 138], [1, 2, 3, 13, 4, 11], [1, 2, 4, 5, 14, 11], [1, 2, 3, 4, 14, 11], [1, 2, 4, 14, 11], [1, 2, 17, 4, 5, 11], [1, 3, 4, 5, 18, 11], [1, 19, 2, 3, 4, 11], [1, 21, 3, 4, 5, 11], [1, 3, 22, 4, 5, 11], [1, 23, 2, 4, 5, 11], [1, 2, 3, 4, 5, 139], [1, 2, 3, 4, 24, 11], [1, 2, 3, 26, 5, 11], [1, 2, 28, 4, 5, 11], [1, 30, 3, 4, 5, 11], [1, 0, 2, 4, 14, 11], [2, 3, 4, 5, 11, 10], [0, 2, 3, 4, 140, 10], [0, 2, 3, 5, 141, 10], [0, 2, 3, 13, 4, 10], [0, 2, 4, 5, 142, 10], [0, 2, 4, 5, 14, 10], [0, 2, 3, 4, 14, 10], [0, 2, 4, 14, 10], [0, 2, 17, 4, 5, 10], [0, 3, 4, 5, 143, 10], [0, 3, 4, 5, 18, 10], [0, 19, 2, 3, 4, 10], [0, 21, 3, 4, 5, 10], [0, 3, 22, 4, 5, 10], [0, 23, 2, 4, 5, 10], [2, 3, 4, 5, 144, 10], [35, 2, 3, 4, 5, 10], [1, 0, 2, 3, 4, 140], [1, 0, 2, 3, 5, 141], [1, 0, 2, 4, 5, 142], [1, 0, 2, 4, 14, 10], [1, 0, 3, 4, 5, 143], [1, 2, 3, 4, 5, 144], [0, 2, 3, 4, 24, 10], [0, 2, 3, 26, 5, 10], [0, 2, 28, 4, 5, 10], [0, 30, 3, 4, 5, 10], [40, 2, 3, 4, 5, 10], [0, 3, 4, 5, 9, 10], [1, 3, 4, 5, 9, 11], [0, 1, 3, 4, 9, 145], [0, 1, 3, 4, 5, 145], [0, 1, 3, 4, 145], [0, 1, 3, 4, 5, 146], [0, 1, 3, 13, 4, 9], [0, 1, 4, 5, 9, 147], [0, 1, 3, 4, 5, 147], [0, 1, 4, 5, 147], [0, 1, 4, 5, 14, 9], [0, 1, 3, 4, 14, 9], [0, 1, 4, 14, 9], [0, 1, 17, 4, 5, 9], [1, 0, 3, 4, 5, 148], [1, 0, 3, 4, 24, 9], [1, 0, 3, 26, 5, 9], [1, 0, 28, 4, 5, 9], [1, 35, 3, 4, 5, 9], [1, 40, 3, 4, 5, 9], [0, 1, 2, 3, 4, 145], [0, 1, 2, 4, 5, 147], [0, 1, 2, 4, 14, 9], [0, 1, 19, 3, 4, 9], [0, 1, 23, 4, 5, 9], [0, 1, 4, 5, 8, 9], [0, 2, 4, 5, 8, 10], [1, 2, 4, 5, 8, 11], [0, 1, 2, 4, 5, 149], [0, 1, 2, 4, 150, 8], [0, 1, 2, 4, 5, 151], [0, 1, 2, 13, 4, 8], [0, 1, 4, 5, 152, 8], [0, 1, 2, 4, 5, 152], [0, 1, 4, 5, 152], [0, 1, 4, 5, 18, 8], [0, 1, 19, 2, 4, 8], [0, 1, 21, 4, 5, 8], [1, 0, 2, 4, 5, 153], [1, 0, 2, 4, 24, 8], [1, 0, 2, 26, 5, 8], [1, 0, 30, 4, 5, 8], [1, 35, 2, 4, 5, 8], [1, 40, 2, 4, 5, 8], [0, 1, 2, 3, 4, 150], [0, 1, 2, 4, 14, 8], [0, 1, 3, 4, 5, 152], [0, 1, 22, 4, 5, 8], [0, 1, 2, 5, 7, 8], [0, 1, 3, 5, 7, 9], [0, 2, 3, 5, 7, 10], [1, 2, 3, 5, 7, 11], [0, 1, 2, 3, 7, 154], [0, 1, 2, 5, 7, 155], [0, 1, 2, 5, 14, 7], [0, 1, 2, 3, 14, 7], [0, 1, 2, 14, 7], [0, 1, 3, 5, 7, 156], [0, 1, 3, 5, 18, 7], [0, 1, 19, 2, 3, 7], [0, 1, 3, 22, 5, 7], [0, 1, 23, 2, 5, 7], [1, 0, 2, 3, 5, 157], [1, 0, 2, 3, 24, 7], [1, 0, 2, 28, 5, 7], [1, 0, 30, 3, 5, 7], [1, 2, 3, 5, 7, 158], [1, 40, 2, 3, 5, 7], [0, 1, 2, 3, 4, 154], [0, 1, 2, 3, 13, 7], [0, 1, 2, 4, 5, 155], [0, 1, 2, 4, 14, 7], [0, 1, 2, 17, 5, 7], [0, 1, 3, 4, 5, 156], [0, 1, 21, 3, 5, 7], [1, 2, 3, 4, 5, 158], [1, 35, 2, 3, 5, 7], [0, 1, 2, 3, 6, 7], [0, 1, 2, 4, 6, 8], [0, 1, 3, 4, 6, 9], [0, 2, 3, 4, 6, 10], [1, 2, 3, 4, 6, 11], [0, 1, 2, 3, 4, 159], [0, 1, 2, 3, 4, 160], [0, 1, 2, 4, 161, 6], [0, 1, 2, 17, 4, 6], [0, 1, 3, 4, 162, 6], [0, 1, 2, 3, 4, 162], [0, 1, 3, 4, 162], [0, 1, 21, 3, 4, 6], [0, 1, 3, 22, 4, 6], [0, 1, 23, 2, 4, 6], [1, 0, 2, 3, 4, 163], [1, 0, 2, 3, 26, 6], [1, 0, 2, 28, 4, 6], [1, 0, 30, 3, 4, 6], [1, 35, 2, 3, 4, 6], [1, 40, 2, 3, 4, 6], [0, 1, 2, 4, 5, 161], [0, 1, 2, 4, 14, 6], [0, 1, 3, 4, 5, 162], [0, 1, 3, 4, 18, 6]]
def F6 : List (List ℕ) := dec [[0, 1, 3, 4, 162], [0, 1, 4, 14, 162], [0, 1, 2, 4, 164], [1, 0, 3, 4, 165], [1, 0, 3, 4, 166], [0, 1, 3, 4, 167], [0, 1, 3, 4, 168], [0, 1, 4, 169, 162], [1, 0, 3, 4, 170], [1, 0, 3, 26, 162], [1, 0, 28, 4, 162], [1, 35, 3, 4, 162], [1, 40, 3, 4, 162], [0, 1, 23, 4, 162], [0, 1, 17, 4, 162], [0, 1, 4, 162, 161], [0, 1, 3, 4, 171], [0, 1, 3, 4, 172], [1, 35, 2, 3, 159], [1, 3, 4, 162, 11], [0, 3, 4, 162, 10], [0, 1, 4, 162, 8], [0, 1, 3, 162, 7], [0, 1, 4, 14, 156], [1, 2, 4, 14, 158], [1, 35, 2, 5, 155], [0, 1, 2, 4, 173], [1, 35, 2, 3, 154], [0, 1, 14, 7, 156], [1, 0, 2, 14, 157], [1, 2, 14, 7, 158], [0, 1, 2, 7, 173], [0, 1, 4, 5, 152], [0, 1, 4, 14, 152], [0, 1, 2, 4, 174], [1, 0, 4, 5, 175], [1, 0, 4, 5, 176], [0, 1, 4, 5, 177], [0, 1, 4, 6, 152], [0, 1, 5, 7, 152], [0, 1, 4, 5, 178], [0, 1, 4, 179, 152], [1, 0, 4, 5, 180], [1, 0, 4, 24, 152], [1, 0, 26, 5, 152], [1, 35, 4, 5, 152], [1, 40, 4, 5, 152], [0, 1, 19, 4, 152], [0, 1, 13, 4, 152], [0, 1, 4, 5, 181], [1, 35, 2, 5, 151], [0, 1, 4, 152, 150], [0, 1, 4, 5, 182], [1, 4, 5, 152, 11], [0, 4, 5, 152, 10], [0, 1, 4, 5, 147], [0, 1, 3, 4, 145], [0, 1, 19, 4, 147], [0, 1, 2, 4, 183], [0, 1, 23, 4, 145], [0, 1, 4, 5, 184], [0, 1, 14, 7, 9], [0, 1, 4, 14, 183], [1, 0, 4, 14, 148], [0, 1, 4, 6, 147], [0, 1, 5, 7, 147], [0, 1, 4, 147, 183], [0, 1, 4, 5, 185], [1, 0, 4, 5, 186], [1, 0, 4, 24, 147], [1, 0, 26, 5, 147], [1, 35, 4, 5, 147], [1, 40, 4, 5, 147], [0, 1, 4, 14, 147], [0, 1, 3, 4, 187], [0, 1, 13, 4, 147], [0, 1, 3, 4, 188], [0, 1, 4, 5, 189], [0, 1, 4, 14, 146], [0, 1, 3, 7, 145], [0, 1, 4, 8, 145], [0, 1, 3, 4, 190], [0, 1, 4, 145, 183], [0, 1, 3, 4, 183], [0, 1, 4, 183], [0, 1, 17, 4, 145], [1, 0, 3, 4, 191], [1, 0, 3, 26, 145], [1, 0, 28, 4, 145], [1, 35, 3, 4, 145], [1, 40, 3, 4, 145], [0, 1, 4, 5, 183], [0, 1, 4, 14, 145], [0, 1, 4, 9, 183], [0, 1, 4, 147, 145], [1, 3, 4, 145, 11], [1, 4, 5, 147, 11], [0, 3, 4, 145, 10], [0, 4, 5, 147, 10], [1, 0, 2, 4, 192], [1, 0, 4, 14, 143], [1, 2, 4, 14, 144], [1, 0, 2, 4, 193], [1, 0, 2, 14, 141], [1, 0, 2, 4, 194], [0, 2, 14, 7, 10], [0, 4, 14, 9, 10], [0, 2, 4, 192, 10], [0, 4, 14, 143, 10], [2, 4, 14, 144, 10], [0, 2, 4, 193, 10], [0, 2, 14, 141, 10], [0, 2, 4, 194, 10], [1, 2, 14, 7, 11], [1, 4, 14, 9, 11], [2, 4, 14, 11, 10], [1, 2, 4, 14, 139], [1, 2, 4, 14, 138], [1, 35, 136, 3, 5], [0, 1, 136, 4, 14], [1, 137, 2, 4, 14], [0, 1, 4, 132, 18], [0, 1, 4, 133, 14], [40, 2, 3, 134, 4], [0, 1, 2, 4, 195], [0, 1, 2, 196, 4], [0, 1, 2, 4, 197], [0, 1, 2, 132, 7], [0, 1, 4, 132, 9], [0, 2, 4, 132, 10], [1, 2, 4, 132, 11], [0, 1, 4, 132, 198], [0, 1, 199, 2, 4], [0, 1, 21, 4, 132], [1, 0, 2, 4, 200], [1, 0, 2, 26, 132], [1, 0, 30, 4, 132], [1, 35, 2, 4, 132], [1, 40, 2, 4, 132], [0, 1, 22, 4, 132], [0, 1, 4, 133, 132], [0, 1, 3, 4, 201], [1, 35, 2, 14, 12], [0, 1, 18, 14, 7], [0, 4, 18, 14, 10], [1, 4, 18, 14, 11], [0, 1, 2, 4, 116], [0, 1, 125, 4, 18], [0, 1, 4, 5, 202], [0, 1, 4, 18, 123], [0, 1, 22, 14, 7], [0, 22, 4, 14, 10], [1, 22, 4, 14, 11], [0, 1, 4, 14, 126], [0, 1, 22, 125, 4], [0, 1, 3, 4, 202], [0, 1, 22, 4, 123], [1, 40, 2, 14, 7], [1, 40, 4, 14, 9], [40, 2, 4, 14, 10], [1, 0, 2, 4, 14, 203], [1, 0, 2, 204, 4], [1, 35, 2, 14, 7], [1, 35, 4, 14, 9], [35, 2, 4, 14, 10], [1, 0, 2, 4, 205], [1, 0, 206, 4, 14], [1, 0, 207, 2, 4, 14], [1, 0, 30, 14, 7], [1, 30, 4, 14, 11], [0, 30, 4, 14, 10], [1, 0, 208, 30, 4], [1, 0, 208, 2, 4], [1, 0, 26, 14, 9], [1, 2, 26, 14, 11], [0, 2, 26, 14, 10], [1, 0, 2, 209, 26], [1, 0, 2, 209, 4], [1, 0, 2, 210, 14], [1, 0, 211, 4, 14], [1, 212, 2, 4, 14], [1, 0, 2, 4, 213], [1, 0, 2, 73, 7], [1, 0, 4, 73, 9], [1, 2, 4, 73, 11], [0, 2, 4, 73, 10], [1, 0, 2, 214, 4], [1, 0, 4, 73, 215], [1, 0, 216, 2, 4], [0, 1, 21, 14, 7], [0, 21, 4, 14, 10], [1, 21, 4, 14, 11], [0, 1, 4, 14, 217], [0, 1, 218, 21, 4], [0, 1, 2, 4, 219], [0, 1, 127, 2, 7], [0, 1, 127, 4, 9], [0, 1, 2, 4, 220], [0, 127, 2, 4, 10], [1, 127, 2, 4, 11], [0, 1, 21, 127, 4], [1, 0, 127, 2, 26], [1, 0, 127, 30, 4], [1, 0, 221, 2, 4], [1, 35, 127, 2, 4], [1, 40, 127, 2, 4], [0, 1, 4, 14, 222], [0, 1, 14, 126, 7], [0, 4, 14, 126, 10], [1, 4, 14, 126, 11], [0, 1, 223, 4, 14], [1, 0, 4, 14, 215], [1, 0, 4, 73, 126], [1, 0, 26, 14, 126], [1, 35, 4, 14, 126], [1, 40, 4, 14, 126], [0, 1, 2, 125, 7], [0, 1, 2, 4, 224], [0, 1, 125, 4, 9], [0, 2, 125, 4, 10], [1, 2, 125, 4, 11], [0, 1, 21, 125, 4], [0, 1, 125, 4, 225], [0, 1, 218, 2, 4], [1, 0, 2, 125, 26], [1, 0, 2, 226, 4], [1, 0, 30, 125, 4], [1, 35, 2, 125, 4], [1, 40, 2, 125, 4], [0, 1, 125, 4, 126], [0, 1, 4, 225, 14], [0, 1, 227, 4, 14], [1, 228, 2, 4, 14], [1, 35, 2, 14, 124], [0, 1, 2, 123, 7], [0, 1, 4, 123, 9], [0, 2, 4, 123, 10], [1, 2, 4, 123, 11], [0, 1, 2, 4, 229], [0, 1, 4, 202, 123], [0, 1, 2, 4, 202], [0, 1, 4, 202], [0, 1, 21, 4, 123], [1, 0, 2, 4, 230], [1, 0, 2, 26, 123], [1, 0, 30, 4, 123], [1, 35, 2, 4, 123], [1, 40, 2, 4, 123], [0, 1, 4, 14, 202], [0, 1, 4, 126, 123], [0, 1, 122, 4, 14], [1, 35, 2, 16, 14], [1, 121, 2, 4, 14], [0, 1, 120, 4, 14], [1, 35, 120, 3, 5], [0, 1, 2, 4, 132], [0, 1, 117, 4, 14], [0, 1, 22, 4, 116], [40, 2, 118, 4, 5], [0, 1, 2, 4, 231], [0, 1, 2, 232, 4], [0, 1, 2, 4, 233], [0, 1, 2, 116, 7], [0, 1, 4, 116, 9], [0, 2, 4, 116, 10], [1, 2, 4, 116, 11], [0, 1, 2, 125, 4], [0, 1, 4, 116, 234], [0, 1, 235, 2, 4], [0, 1, 21, 4, 116], [1, 0, 2, 4, 236], [1, 0, 2, 26, 116], [1, 0, 30, 4, 116], [1, 35, 2, 4, 116], [1, 40, 2, 4, 116], [0, 1, 117, 4, 116], [0, 1, 4, 18, 116], [0, 1, 4, 5, 237], [0, 1, 2, 4, 95], [1, 40, 4, 18, 14], [1, 35, 4, 18, 14], [1, 0, 26, 18, 14], [1, 0, 4, 18, 73], [1, 0, 4, 92, 14], [0, 1, 113, 4, 14], [1, 35, 3, 113, 5], [0, 1, 3, 4, 238], [0, 1, 4, 5, 239], [0, 1, 4, 14, 112], [0, 1, 2, 110, 7], [0, 1, 2, 4, 240], [0, 1, 110, 4, 9], [0, 2, 110, 4, 10], [1, 2, 110, 4, 11], [0, 1, 2, 241, 4], [1, 0, 2, 110, 26], [1, 0, 2, 242, 4], [1, 0, 30, 110, 4], [1, 35, 2, 110, 4], [1, 40, 2, 110, 4], [0, 1, 21, 110, 4], [0, 1, 3, 4, 243], [1, 108, 2, 4, 14], [0, 1, 2, 4, 244], [0, 1, 2, 4, 245], [1, 35, 21, 2, 14], [1, 35, 21, 19, 3], [1, 40, 21, 4, 14], [1, 35, 21, 3, 6], [1, 35, 21, 5, 8], [35, 21, 3, 5, 10], [1, 35, 21, 5, 14], [1, 35, 21, 3, 14], [1, 35, 21, 14], [1, 35, 0, 21, 14], [1, 35, 21, 3, 13], [1, 35, 21, 4, 14], [1, 35, 21, 17, 5], [1, 0, 105, 4, 14], [1, 35, 105, 3, 5], [1, 0, 21, 26, 14], [1, 0, 21, 4, 73], [0, 1, 21, 4, 231], [1, 35, 104, 21, 5], [0, 1, 103, 4, 14], [1, 35, 3, 103, 5], [0, 1, 21, 196, 4], [1, 35, 102, 21, 3], [0, 1, 4, 101, 14], [1, 35, 3, 5, 101], [0, 1, 3, 4, 246], [0, 1, 4, 5, 247], [0, 1, 4, 14, 100], [1, 35, 3, 5, 100], [0, 1, 2, 110, 4], [1, 40, 22, 4, 14], [1, 35, 22, 4, 14], [1, 0, 75, 4, 14], [1, 0, 22, 26, 14], [1, 0, 22, 4, 73], [0, 1, 99, 4, 14], [1, 35, 3, 99, 5], [0, 1, 110, 22, 4], [0, 1, 3, 4, 248], [0, 1, 4, 5, 249], [0, 1, 4, 14, 97], [0, 1, 2, 4, 14], [1, 35, 23, 21, 5], [0, 1, 2, 4, 250], [0, 1, 2, 95, 7], [0, 1, 4, 95, 9], [0, 2, 4, 95, 10], [1, 2, 4, 95, 11], [0, 1, 2, 251, 4], [0, 1, 127, 2, 4], [0, 1, 21, 4, 95], [1, 0, 2, 4, 252], [1, 0, 2, 26, 95], [1, 0, 30, 4, 95], [1, 35, 2, 4, 95], [1, 40, 2, 4, 95], [0, 1, 4, 95, 18], [0, 1, 4, 5, 253], [1, 0, 2, 4, 73], [1, 35, 21, 3, 24], [1, 0, 2, 254, 4], [1, 0, 4, 92, 73], [1, 0, 2, 4, 255], [1, 0, 3, 4, 256], [1, 89, 2, 4, 14], [1, 0, 88, 4, 14], [1, 0, 2, 86, 14], [1, 35, 2, 26, 14], [1, 85, 2, 4, 14], [1, 85, 21, 3, 5], [1, 0, 84, 4, 14], [1, 35, 84, 3, 5], [1, 0, 2, 4, 257], [1, 0, 2, 4, 258], [1, 40, 2, 26, 14], [40, 2, 3, 26, 24], [1, 0, 30, 26, 14], [1, 0, 2, 26, 73], [1, 85, 2, 26, 14], [1, 0, 84, 26, 14], [1, 85, 84, 3, 5], [1, 0, 2, 26, 257], [1, 0, 2, 26, 258], [1, 0, 2, 14, 81], [1, 80, 2, 4, 14], [1, 0, 79, 4, 14], [1, 0, 2, 4, 259], [1, 40, 2, 4, 73], [40, 2, 28, 26, 5], [1, 0, 30, 4, 73], [1, 35, 2, 4, 73], [1, 35, 21, 28, 5], [1, 0, 2, 4, 260], [1, 0, 2, 4, 261], [1, 0, 75, 4, 73], [1, 0, 4, 5, 262], [1, 71, 2, 4, 14], [1, 0, 70, 4, 14], [1, 0, 2, 69, 14], [1, 0, 2, 4, 263], [1, 0, 2, 264, 4], [1, 40, 30, 4, 14], [1, 35, 30, 4, 14], [1, 0, 30, 4, 263], [1, 0, 66, 4, 14], [1, 35, 66, 3, 5], [1, 0, 30, 264, 4], [1, 0, 3, 4, 265], [1, 0, 4, 5, 266], [1, 0, 4, 14, 64], [1, 63, 2, 4, 14], [1, 0, 2, 61, 14], [1, 0, 2, 4, 267], [1, 0, 59, 4, 14], [1, 0, 57, 4, 14], [1, 0, 2, 4, 268], [1, 0, 2, 4, 269], [1, 54, 2, 4, 14], [1, 54, 21, 3, 5], [54, 2, 3, 4, 24], [54, 2, 28, 4, 5], [1, 2, 4, 14, 53], [1, 21, 3, 5, 53], [1, 0, 52, 4, 14], [1, 0, 2, 4, 14], [1, 0, 2, 4, 270], [1, 0, 49, 2, 14], [1, 0, 2, 271, 4], [1, 47, 2, 4, 14], [1, 47, 21, 3, 5], [1, 2, 4, 14, 46], [1, 0, 45, 4, 14], [1, 0, 2, 43, 14], [1, 0, 2, 4, 272]]
def F5 : List (List ℕ) := dec [[1, 0, 4, 273], [1, 35, 66, 14], [54, 21, 28, 5], [54, 2, 4, 73], [1, 85, 84, 14], [40, 2, 26, 73], [1, 35, 84, 14], [54, 21, 3, 24], [0, 1, 4, 274], [1, 35, 21, 95], [0, 1, 4, 275], [1, 35, 99, 14], [1, 35, 5, 247], [0, 1, 4, 276], [1, 35, 3, 246], [1, 35, 21, 196], [1, 35, 21, 231], [1, 85, 21, 14], [1, 35, 14, 100], [1, 21, 14, 53], [1, 35, 21, 73], [1, 35, 105, 14], [1, 54, 21, 14], [1, 35, 103, 14], [1, 35, 101, 14], [1, 47, 21, 14], [1, 35, 21, 110], [0, 1, 4, 277], [0, 1, 4, 278], [1, 35, 113, 14], [1, 35, 21, 116], [0, 1, 4, 279], [1, 35, 120, 14], [1, 0, 4, 280], [1, 0, 4, 281], [1, 35, 21, 123], [1, 0, 4, 282], [1, 0, 26, 202], [1, 0, 4, 202, 283], [1, 0, 4, 284, 202], [1, 35, 4, 202], [1, 40, 4, 202], [0, 1, 4, 285], [1, 35, 2, 229], [1, 4, 202, 11], [0, 4, 202, 10], [0, 1, 202, 7], [1, 35, 227, 14], [40, 2, 226, 4], [1, 35, 21, 125], [0, 1, 4, 286], [0, 1, 4, 287], [1, 35, 223, 14], [0, 1, 4, 288], [1, 35, 21, 127], [0, 1, 4, 289], [1, 35, 218, 21], [1, 35, 14, 217], [1, 0, 4, 290], [1, 0, 2, 4, 14, 291], [35, 21, 14, 10], [1, 0, 2, 4, 14, 292], [0, 1, 4, 202], [1, 35, 21, 132], [0, 1, 4, 293], [1, 35, 136, 14], [0, 4, 183, 10], [1, 4, 183, 11], [0, 1, 4, 294], [1, 0, 4, 183, 295], [1, 0, 4, 296, 183], [0, 1, 4, 297], [0, 1, 4, 298], [0, 1, 4, 299], [1, 40, 4, 183], [1, 35, 4, 183], [1, 0, 26, 183], [0, 1, 4, 300], [1, 0, 4, 301], [0, 1, 7, 183], [0, 1, 4, 302], [0, 1, 4, 183], [1, 35, 5, 181], [1, 35, 2, 173], [1, 35, 3, 172]]
def F4 : List (List ℕ) := dec [[1, 4, 296, 295], [1, 0, 303, 202], [1, 4, 284, 283], [1, 35, 285], [1, 35, 276], [54, 21, 73]]
def F3 : List (List ℕ) := dec [[1, 303, 284]]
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
theorem ng7 : F8.all (fun ws => !(ws == [GoalE])) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl7paa : (expand 7 ((F8.take 29).take 14)).all (fun x => memL x F7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl7pab : (expand 7 ((F8.take 29).drop 14)).all (fun x => memL x F7) = true := by decide +kernel
theorem lvl7pa : (expand 7 (F8.take 29)).all (fun x => memL x F7) = true :=
  expand_split 7 14 (F8.take 29) _ lvl7paa lvl7pab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl7pba : (expand 7 ((F8.drop 29).take 14)).all (fun x => memL x F7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl7pbb : (expand 7 ((F8.drop 29).drop 14)).all (fun x => memL x F7) = true := by decide +kernel
theorem lvl7pb : (expand 7 (F8.drop 29)).all (fun x => memL x F7) = true :=
  expand_split 7 14 (F8.drop 29) _ lvl7pba lvl7pbb
theorem lvl7p : (expand 7 F8).all (fun x => memL x F7) = true :=
  expand_split 7 29 F8 _ lvl7pa lvl7pb
theorem lvl7 : lv 7 F8 F7 = true := by
  simp only [lv, Bool.and_eq_true]
  exact ⟨ng7, lvl7p⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ng6 : F7.all (fun ws => !(ws == [GoalE])) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl6paaaa : (expand 6 ((((F7.take 202).take 101).take 50).take 25)).all (fun x => memL x F6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl6paaab : (expand 6 ((((F7.take 202).take 101).take 50).drop 25)).all (fun x => memL x F6) = true := by decide +kernel
theorem lvl6paaa : (expand 6 (((F7.take 202).take 101).take 50)).all (fun x => memL x F6) = true :=
  expand_split 6 25 (((F7.take 202).take 101).take 50) _ lvl6paaaa lvl6paaab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl6paaba : (expand 6 ((((F7.take 202).take 101).drop 50).take 25)).all (fun x => memL x F6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl6paabb : (expand 6 ((((F7.take 202).take 101).drop 50).drop 25)).all (fun x => memL x F6) = true := by decide +kernel
theorem lvl6paab : (expand 6 (((F7.take 202).take 101).drop 50)).all (fun x => memL x F6) = true :=
  expand_split 6 25 (((F7.take 202).take 101).drop 50) _ lvl6paaba lvl6paabb
theorem lvl6paa : (expand 6 ((F7.take 202).take 101)).all (fun x => memL x F6) = true :=
  expand_split 6 50 ((F7.take 202).take 101) _ lvl6paaa lvl6paab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl6pabaa : (expand 6 ((((F7.take 202).drop 101).take 50).take 25)).all (fun x => memL x F6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl6pabab : (expand 6 ((((F7.take 202).drop 101).take 50).drop 25)).all (fun x => memL x F6) = true := by decide +kernel
theorem lvl6paba : (expand 6 (((F7.take 202).drop 101).take 50)).all (fun x => memL x F6) = true :=
  expand_split 6 25 (((F7.take 202).drop 101).take 50) _ lvl6pabaa lvl6pabab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl6pabba : (expand 6 ((((F7.take 202).drop 101).drop 50).take 25)).all (fun x => memL x F6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl6pabbb : (expand 6 ((((F7.take 202).drop 101).drop 50).drop 25)).all (fun x => memL x F6) = true := by decide +kernel
theorem lvl6pabb : (expand 6 (((F7.take 202).drop 101).drop 50)).all (fun x => memL x F6) = true :=
  expand_split 6 25 (((F7.take 202).drop 101).drop 50) _ lvl6pabba lvl6pabbb
theorem lvl6pab : (expand 6 ((F7.take 202).drop 101)).all (fun x => memL x F6) = true :=
  expand_split 6 50 ((F7.take 202).drop 101) _ lvl6paba lvl6pabb
theorem lvl6pa : (expand 6 (F7.take 202)).all (fun x => memL x F6) = true :=
  expand_split 6 101 (F7.take 202) _ lvl6paa lvl6pab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl6pbaaa : (expand 6 ((((F7.drop 202).take 101).take 50).take 25)).all (fun x => memL x F6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl6pbaab : (expand 6 ((((F7.drop 202).take 101).take 50).drop 25)).all (fun x => memL x F6) = true := by decide +kernel
theorem lvl6pbaa : (expand 6 (((F7.drop 202).take 101).take 50)).all (fun x => memL x F6) = true :=
  expand_split 6 25 (((F7.drop 202).take 101).take 50) _ lvl6pbaaa lvl6pbaab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl6pbaba : (expand 6 ((((F7.drop 202).take 101).drop 50).take 25)).all (fun x => memL x F6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl6pbabb : (expand 6 ((((F7.drop 202).take 101).drop 50).drop 25)).all (fun x => memL x F6) = true := by decide +kernel
theorem lvl6pbab : (expand 6 (((F7.drop 202).take 101).drop 50)).all (fun x => memL x F6) = true :=
  expand_split 6 25 (((F7.drop 202).take 101).drop 50) _ lvl6pbaba lvl6pbabb
theorem lvl6pba : (expand 6 ((F7.drop 202).take 101)).all (fun x => memL x F6) = true :=
  expand_split 6 50 ((F7.drop 202).take 101) _ lvl6pbaa lvl6pbab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl6pbbaa : (expand 6 ((((F7.drop 202).drop 101).take 51).take 25)).all (fun x => memL x F6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl6pbbab : (expand 6 ((((F7.drop 202).drop 101).take 51).drop 25)).all (fun x => memL x F6) = true := by decide +kernel
theorem lvl6pbba : (expand 6 (((F7.drop 202).drop 101).take 51)).all (fun x => memL x F6) = true :=
  expand_split 6 25 (((F7.drop 202).drop 101).take 51) _ lvl6pbbaa lvl6pbbab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl6pbbba : (expand 6 ((((F7.drop 202).drop 101).drop 51).take 25)).all (fun x => memL x F6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl6pbbbb : (expand 6 ((((F7.drop 202).drop 101).drop 51).drop 25)).all (fun x => memL x F6) = true := by decide +kernel
theorem lvl6pbbb : (expand 6 (((F7.drop 202).drop 101).drop 51)).all (fun x => memL x F6) = true :=
  expand_split 6 25 (((F7.drop 202).drop 101).drop 51) _ lvl6pbbba lvl6pbbbb
theorem lvl6pbb : (expand 6 ((F7.drop 202).drop 101)).all (fun x => memL x F6) = true :=
  expand_split 6 51 ((F7.drop 202).drop 101) _ lvl6pbba lvl6pbbb
theorem lvl6pb : (expand 6 (F7.drop 202)).all (fun x => memL x F6) = true :=
  expand_split 6 101 (F7.drop 202) _ lvl6pba lvl6pbb
theorem lvl6p : (expand 6 F7).all (fun x => memL x F6) = true :=
  expand_split 6 202 F7 _ lvl6pa lvl6pb
theorem lvl6 : lv 6 F7 F6 = true := by
  simp only [lv, Bool.and_eq_true]
  exact ⟨ng6, lvl6p⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ng5 : F6.all (fun ws => !(ws == [GoalE])) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5paaaa : (expand 5 ((((F6.take 219).take 109).take 54).take 27)).all (fun x => memL x F5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5paaab : (expand 5 ((((F6.take 219).take 109).take 54).drop 27)).all (fun x => memL x F5) = true := by decide +kernel
theorem lvl5paaa : (expand 5 (((F6.take 219).take 109).take 54)).all (fun x => memL x F5) = true :=
  expand_split 5 27 (((F6.take 219).take 109).take 54) _ lvl5paaaa lvl5paaab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5paaba : (expand 5 ((((F6.take 219).take 109).drop 54).take 27)).all (fun x => memL x F5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5paabb : (expand 5 ((((F6.take 219).take 109).drop 54).drop 27)).all (fun x => memL x F5) = true := by decide +kernel
theorem lvl5paab : (expand 5 (((F6.take 219).take 109).drop 54)).all (fun x => memL x F5) = true :=
  expand_split 5 27 (((F6.take 219).take 109).drop 54) _ lvl5paaba lvl5paabb
theorem lvl5paa : (expand 5 ((F6.take 219).take 109)).all (fun x => memL x F5) = true :=
  expand_split 5 54 ((F6.take 219).take 109) _ lvl5paaa lvl5paab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5pabaa : (expand 5 ((((F6.take 219).drop 109).take 55).take 27)).all (fun x => memL x F5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5pabab : (expand 5 ((((F6.take 219).drop 109).take 55).drop 27)).all (fun x => memL x F5) = true := by decide +kernel
theorem lvl5paba : (expand 5 (((F6.take 219).drop 109).take 55)).all (fun x => memL x F5) = true :=
  expand_split 5 27 (((F6.take 219).drop 109).take 55) _ lvl5pabaa lvl5pabab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5pabba : (expand 5 ((((F6.take 219).drop 109).drop 55).take 27)).all (fun x => memL x F5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5pabbb : (expand 5 ((((F6.take 219).drop 109).drop 55).drop 27)).all (fun x => memL x F5) = true := by decide +kernel
theorem lvl5pabb : (expand 5 (((F6.take 219).drop 109).drop 55)).all (fun x => memL x F5) = true :=
  expand_split 5 27 (((F6.take 219).drop 109).drop 55) _ lvl5pabba lvl5pabbb
theorem lvl5pab : (expand 5 ((F6.take 219).drop 109)).all (fun x => memL x F5) = true :=
  expand_split 5 55 ((F6.take 219).drop 109) _ lvl5paba lvl5pabb
theorem lvl5pa : (expand 5 (F6.take 219)).all (fun x => memL x F5) = true :=
  expand_split 5 109 (F6.take 219) _ lvl5paa lvl5pab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5pbaaa : (expand 5 ((((F6.drop 219).take 110).take 55).take 27)).all (fun x => memL x F5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5pbaab : (expand 5 ((((F6.drop 219).take 110).take 55).drop 27)).all (fun x => memL x F5) = true := by decide +kernel
theorem lvl5pbaa : (expand 5 (((F6.drop 219).take 110).take 55)).all (fun x => memL x F5) = true :=
  expand_split 5 27 (((F6.drop 219).take 110).take 55) _ lvl5pbaaa lvl5pbaab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5pbaba : (expand 5 ((((F6.drop 219).take 110).drop 55).take 27)).all (fun x => memL x F5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5pbabb : (expand 5 ((((F6.drop 219).take 110).drop 55).drop 27)).all (fun x => memL x F5) = true := by decide +kernel
theorem lvl5pbab : (expand 5 (((F6.drop 219).take 110).drop 55)).all (fun x => memL x F5) = true :=
  expand_split 5 27 (((F6.drop 219).take 110).drop 55) _ lvl5pbaba lvl5pbabb
theorem lvl5pba : (expand 5 ((F6.drop 219).take 110)).all (fun x => memL x F5) = true :=
  expand_split 5 55 ((F6.drop 219).take 110) _ lvl5pbaa lvl5pbab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5pbbaa : (expand 5 ((((F6.drop 219).drop 110).take 55).take 27)).all (fun x => memL x F5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5pbbab : (expand 5 ((((F6.drop 219).drop 110).take 55).drop 27)).all (fun x => memL x F5) = true := by decide +kernel
theorem lvl5pbba : (expand 5 (((F6.drop 219).drop 110).take 55)).all (fun x => memL x F5) = true :=
  expand_split 5 27 (((F6.drop 219).drop 110).take 55) _ lvl5pbbaa lvl5pbbab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5pbbba : (expand 5 ((((F6.drop 219).drop 110).drop 55).take 27)).all (fun x => memL x F5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl5pbbbb : (expand 5 ((((F6.drop 219).drop 110).drop 55).drop 27)).all (fun x => memL x F5) = true := by decide +kernel
theorem lvl5pbbb : (expand 5 (((F6.drop 219).drop 110).drop 55)).all (fun x => memL x F5) = true :=
  expand_split 5 27 (((F6.drop 219).drop 110).drop 55) _ lvl5pbbba lvl5pbbbb
theorem lvl5pbb : (expand 5 ((F6.drop 219).drop 110)).all (fun x => memL x F5) = true :=
  expand_split 5 55 ((F6.drop 219).drop 110) _ lvl5pbba lvl5pbbb
theorem lvl5pb : (expand 5 (F6.drop 219)).all (fun x => memL x F5) = true :=
  expand_split 5 110 (F6.drop 219) _ lvl5pba lvl5pbb
theorem lvl5p : (expand 5 F6).all (fun x => memL x F5) = true :=
  expand_split 5 219 F6 _ lvl5pa lvl5pb
theorem lvl5 : lv 5 F6 F5 = true := by
  simp only [lv, Bool.and_eq_true]
  exact ⟨ng5, lvl5p⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ng4 : F5.all (fun ws => !(ws == [GoalE])) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl4pa : (expand 4 (F5.take 42)).all (fun x => memL x F4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvl4pb : (expand 4 (F5.drop 42)).all (fun x => memL x F4) = true := by decide +kernel
theorem lvl4p : (expand 4 F5).all (fun x => memL x F4) = true :=
  expand_split 4 42 F5 _ lvl4pa lvl4pb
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
end PEqualNP.Outside.L_meta_135863

theorem PEqualNP.Outside.L_meta_135863 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 9 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (17216923606036958412 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, hfan, _, hsz, hnc, hev⟩
  exact PEqualNP.Outside.L_meta_135863.refute_core C
    (fun g hg => ⟨(hfan g hg).1, (hfan g hg).2, by simp [PEqualNP.Outside.L_meta_135863.NT]⟩)
    (le_of_eq hsz) hnc hev
