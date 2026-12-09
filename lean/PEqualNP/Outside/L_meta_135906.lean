import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135906

section GateBound
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (T : P → Bool)

/-- `w` is the only member of `S` that tells `x` and `q` apart, and the goal tells them apart. -/
def usep (S : Finset W) (w : W) (x q : P) : Prop :=
  T x ≠ T q ∧ ev w x ≠ ev w q ∧ ∀ v ∈ S, v ≠ w → ev v x = ev v q

def zpt (S : Finset W) (w : W) (x : P) : Prop := ∃ q, usep ev T S w x q

def edge (S : Finset W) (i j : W) : Prop :=
  i ≠ j ∧ ∃ x y, zpt ev T S i x ∧ zpt ev T S j x ∧ zpt ev T S i y ∧ zpt ev T S j y ∧
    (ev i x ≠ ev i y ∨ ev j x ≠ ev j y)

def mid (S : Finset W) (w : W) : Prop :=
  ∃ x y, zpt ev T S w x ∧ zpt ev T S w y ∧ T x = T y ∧ ev w x ≠ ev w y

def sepAll (S : Finset W) : Prop := ∀ x q, T x ≠ T q → ∃ w ∈ S, ev w x ≠ ev w q

def clq (S C : Finset W) (β : Bool) : Prop :=
  C ⊆ S ∧ (∀ i ∈ C, ∀ j ∈ C, i ≠ j → edge ev T S i j) ∧ (β = true → ∀ i ∈ C, mid ev T S i)

def gbound (S : Finset W) (b : ℕ) : Prop :=
  sepAll ev T S ∧ ∀ C β, clq ev T S C β → S.card + C.card + β.toNat ≤ b + 2

variable {ev T}

theorem gbound_goal (g : W) (hg : ∀ x, ev g x = T x) (b : ℕ) : gbound ev T {g} b := by
  refine ⟨fun x q h => ⟨g, Finset.mem_singleton_self _, by rw [hg, hg]; exact h⟩, ?_⟩
  intro C β hC
  have h1 : C.card ≤ 1 := by
    have := Finset.card_le_card hC.1; rwa [Finset.card_singleton] at this
  rw [Finset.card_singleton]
  cases β with
  | false => show 1 + C.card + 0 ≤ b + 2; omega
  | true =>
    rcases Nat.lt_or_ge C.card 1 with h0 | h0
    · show 1 + C.card + 1 ≤ b + 2; omega
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
      obtain ⟨x, y, _, _, hxy, hne⟩ := hC.2.2 rfl i hi
      have hig : i = g := Finset.mem_singleton.mp (hC.1 hi)
      rw [hig, hg, hg] at hne; exact absurd hxy hne

/-- Cliques move along a map `f` that carries unique separations over and keeps value differences on them. -/
theorem clq_map {S S' C : Finset W} {β : Bool} (f : W → W) (hinj : ∀ i ∈ C, ∀ j ∈ C, f i = f j → i = j)
    (hmem : ∀ i ∈ C, f i ∈ S')
    (hz : ∀ i ∈ C, ∀ x, zpt ev T S i x → zpt ev T S' (f i) x)
    (hd : ∀ i ∈ C, ∀ x y, zpt ev T S i x → zpt ev T S i y → (ev (f i) x = ev (f i) y ↔ ev i x = ev i y))
    (h : clq ev T S C β) : clq ev T S' (C.image f) β := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw; exact hmem i hi
  · intro i' hi' j' hj' hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hi'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    have hij : i ≠ j := fun e => hne (by rw [e])
    obtain ⟨_, x, y, h1, h2, h3, h4, h5⟩ := h.2.1 i hi j hj hij
    refine ⟨hne, x, y, hz i hi x h1, hz j hj x h2, hz i hi y h3, hz j hj y h4, ?_⟩
    rcases h5 with h5 | h5
    · exact Or.inl (fun e => h5 ((hd i hi x y h1 h3).mp e))
    · exact Or.inr (fun e => h5 ((hd j hj x y h2 h4).mp e))
  · intro hb i' hi'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hi'
    obtain ⟨x, y, h1, h2, h3, h4⟩ := h.2.2 hb i hi
    exact ⟨x, y, hz i hi x h1, hz i hi y h2, h3, fun e => h4 ((hd i hi x y h1 h2).mp e)⟩

theorem card_image_of_inj {C : Finset W} (f : W → W) (hinj : ∀ i ∈ C, ∀ j ∈ C, f i = f j → i = j) :
    (C.image f).card = C.card :=
  Finset.card_image_of_injOn (fun i hi j hj e => hinj i hi j hj e)

theorem clq_sub {S C D : Finset W} {β : Bool} (hD : D ⊆ C) (h : clq ev T S C β) : clq ev T S D β :=
  ⟨hD.trans h.1, fun i hi j hj hne => h.2.1 i (hD hi) j (hD hj) hne, fun hb i hi => h.2.2 hb i (hD hi)⟩

/-- NOT step: `z` is the complement of `a`; the new set is `insert z rest` where `S = insert a rest`. -/
theorem gbound_not {S rest : Finset W} {a z : W} {b : ℕ} (hS : S = insert a rest) (hz : z ∉ S)
    (hza : ∀ x, ev z x = !ev a x) (h : gbound ev T (insert z rest) b) : gbound ev T S b := by
  have ha : a ∈ S := by rw [hS]; exact Finset.mem_insert_self _ _
  have hsep : ∀ x q, (ev z x ≠ ev z q ↔ ev a x ≠ ev a q) := by
    intro x q; rw [hza, hza]; cases ev a x <;> cases ev a q <;> simp
  have hzr : z ∉ rest := fun hm => hz (by rw [hS]; exact Finset.mem_insert_of_mem hm)
  refine ⟨?_, ?_⟩
  · intro x q hxq
    obtain ⟨w, hw, hne⟩ := h.1 x q hxq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact ⟨a, ha, (hsep x q).mp hne⟩
    · exact ⟨w, by rw [hS]; exact Finset.mem_insert_of_mem hw', hne⟩
  · intro C β hC
    by_cases har : a ∈ rest
    ·
      have hS' : (insert z rest).card = S.card + 1 := by
        rw [Finset.card_insert_of_notMem hzr, hS, Finset.insert_eq_of_mem har]
      have hC' : clq ev T (insert z rest) (C.erase a) β := by
        have h1 := clq_map (S' := insert z rest) id (fun i _ j _ e => e)
          (fun i hi => by
            have hiS := hC.1 (Finset.mem_of_mem_erase hi)
            rw [hS] at hiS
            rcases Finset.mem_insert.mp hiS with e | e
            · exact absurd e (Finset.ne_of_mem_erase hi)
            · exact Finset.mem_insert_of_mem e)
          (fun i hi x ⟨q, hq1, hq2, hq3⟩ => by
            refine ⟨q, hq1, hq2, ?_⟩
            intro v hv hvi
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · have := hq3 a ha (fun e => Finset.ne_of_mem_erase hi e.symm)
              rw [hza, hza, this]
            · exact hq3 v (by rw [hS]; exact Finset.mem_insert_of_mem hv') hvi)
          (fun i _ x y _ _ => Iff.rfl)
          (clq_sub (Finset.erase_subset a C) hC)
        simpa using h1
      have h2 := h.2 _ _ hC'
      have h3 : C.card ≤ (C.erase a).card + 1 := by
        by_cases hm : a ∈ C
        · rw [Finset.card_erase_of_mem hm]; have := Finset.card_pos.mpr ⟨a, hm⟩; omega
        · rw [Finset.erase_eq_of_notMem hm]; omega
      omega
    ·
      have hS' : (insert z rest).card = S.card := by
        rw [Finset.card_insert_of_notMem hzr, hS, Finset.card_insert_of_notMem har]
      let f : W → W := fun w => if w = a then z else w
      have hf_inj : ∀ i ∈ C, ∀ j ∈ C, f i = f j → i = j := by
        intro i hi j hj e
        have hiS := hC.1 hi; have hjS := hC.1 hj
        simp only [f] at e
        split_ifs at e with h1 h2 h2
        · rw [h1, h2]
        · exact absurd (e ▸ hjS) hz
        · exact absurd (e.symm ▸ hiS) hz
        · exact e
      have hC' := clq_map (S' := insert z rest) f hf_inj
        (fun i hi => by
          simp only [f]; split_ifs with h1
          · exact Finset.mem_insert_self _ _
          · have hiS := hC.1 hi; rw [hS] at hiS
            rcases Finset.mem_insert.mp hiS with e | e
            · exact absurd e h1
            · exact Finset.mem_insert_of_mem e)
        (fun i hi x ⟨q, hq1, hq2, hq3⟩ => by
          simp only [f]; split_ifs with h1
          · subst h1
            refine ⟨q, hq1, (hsep x q).mpr hq2, ?_⟩
            intro v hv hvz
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact absurd rfl hvz
            · exact hq3 v (by rw [hS]; exact Finset.mem_insert_of_mem hv') (fun e => har (e ▸ hv'))
          · refine ⟨q, hq1, hq2, ?_⟩
            intro v hv hvi
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · have := hq3 a ha (fun e => h1 e.symm)
              rw [hza, hza, this]
            · exact hq3 v (by rw [hS]; exact Finset.mem_insert_of_mem hv') hvi)
        (fun i _ x y _ _ => by
          simp only [f]; split_ifs with h1
          · subst h1; rw [hza, hza]; cases ev i x <;> cases ev i y <;> simp
          · exact Iff.rfl)
        hC
      have h2 := h.2 _ _ hC'
      rw [card_image_of_inj f hf_inj] at h2
      omega

def opB (c u v : Bool) : Bool := cond c (u || v) (u && v)

theorem opB_comm (c u v : Bool) : opB c u v = opB c v u := by
  cases c <;> cases u <;> cases v <;> rfl

theorem opB_mono {c u v u' v' : Bool} (h : opB c u v ≠ opB c u' v') : u ≠ u' ∨ v ≠ v' := by
  by_cases hu : u = u'
  · by_cases hv : v = v'
    · subst hu; subst hv; exact absurd rfl h
    · exact Or.inr hv
  · exact Or.inl hu

theorem opB_sens {c u u' v : Bool} (h : opB c u v ≠ opB c u' v) : opB c u v = u ∧ opB c u' v = u' ∧ v = !c := by
  cases c <;> cases u <;> cases u' <;> cases v <;> simp_all [opB]

/-- AND/OR step: `S = insert a (insert d rest)`, the new set is `insert z rest`, `z` combines `a` and `d`. -/
theorem gbound_bin {S rest : Finset W} {a d z : W} {c : Bool} {b : ℕ} (hS : S = insert a (insert d rest))
    (had : a ≠ d) (hz : z ∉ S) (hzv : ∀ x, ev z x = opB c (ev a x) (ev d x))
    (h : gbound ev T (insert z rest) b) : gbound ev T S (b + 1) := by
  have ha : a ∈ S := by rw [hS]; exact Finset.mem_insert_self _ _
  have hd : d ∈ S := by rw [hS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hrS : ∀ v ∈ rest, v ∈ S := fun v hv => by
    rw [hS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)
  have hzr : z ∉ rest := fun hm => hz (hrS z hm)
  have hSr : ∀ v ∈ S, v ≠ a → v ≠ d → v ∈ rest := by
    intro v hv h1 h2; rw [hS] at hv
    rcases Finset.mem_insert.mp hv with e | hv
    · exact absurd e h1
    · rcases Finset.mem_insert.mp hv with e | hv
      · exact absurd e h2
      · exact hv
  refine ⟨?_, ?_⟩
  · intro x q hxq
    obtain ⟨w, hw, hne⟩ := h.1 x q hxq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · rw [hzv, hzv] at hne
      rcases opB_mono hne with h1 | h1
      · exact ⟨a, ha, h1⟩
      · exact ⟨d, hd, h1⟩
    · exact ⟨w, hrS w hw', hne⟩
  · intro C β hC
    -- members of S other than a, d keep their unique separations
    have htr : ∀ w ∈ S, w ≠ a → w ≠ d → ∀ x q, usep ev T S w x q → usep ev T (insert z rest) w x q := by
      intro w hw hwa hwd x q ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      intro v hv hvw
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · rw [hzv, hzv, h3 a ha (fun e => hwa e.symm), h3 d hd (fun e => hwd e.symm)]
      · exact h3 v (hrS v hv') hvw
    -- a dropped member hands its unique separations to z, and z agrees with it there
    have hinh : ∀ i j, (i = a ∧ j = d ∨ i = d ∧ j = a) → i ∉ rest → ∀ x q, usep ev T S i x q →
        usep ev T (insert z rest) z x q ∧ ev z x = ev i x ∧ ev j x = !c := by
      intro i j hij hir x q ⟨h1, h2, h3⟩
      have hiS : i ∈ S := by rcases hij with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
      have hjS : j ∈ S := by rcases hij with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      have hji : j ≠ i := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact had.symm; exact had]
      have hzij : ∀ y, ev z y = opB c (ev i y) (ev j y) := by
        intro y; rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hzv y
        · rw [hzv, opB_comm]
      have hjxq := h3 j hjS hji
      have hzsep : ev z x ≠ ev z q := by
        obtain ⟨w, hw, hne⟩ := h.1 x q h1
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hne
        · exact absurd (h3 w (hrS w hw') (fun e => hir (e ▸ hw'))) hne
      rw [hzij, hzij, ← hjxq] at hzsep
      obtain ⟨e1, _, e3⟩ := opB_sens hzsep
      refine ⟨⟨h1, ?_, ?_⟩, by rw [hzij]; exact e1, e3⟩
      · rw [hzij, hzij, ← hjxq]; exact hzsep
      · intro v hv hvz
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact absurd rfl hvz
        · exact h3 v (hrS v hv') (fun e => hir (e ▸ hv'))
    -- both a and d dropped and both in a clique: impossible
    have hboth : a ∉ rest → d ∉ rest → a ∈ C → d ∈ C → False := by
      intro har hdr haC hdC
      obtain ⟨_, x, y, ⟨q1, hq1⟩, ⟨q2, hq2⟩, ⟨q3, hq3⟩, ⟨q4, hq4⟩, hdiff⟩ := hC.2.1 a haC d hdC had
      have e1 := (hinh a d (Or.inl ⟨rfl, rfl⟩) har x q1 hq1).2.2
      have e2 := (hinh d a (Or.inr ⟨rfl, rfl⟩) hdr x q2 hq2).2.2
      have e3 := (hinh a d (Or.inl ⟨rfl, rfl⟩) har y q3 hq3).2.2
      have e4 := (hinh d a (Or.inr ⟨rfl, rfl⟩) hdr y q4 hq4).2.2
      rcases hdiff with hh | hh
      · exact hh (by rw [e2, e4])
      · exact hh (by rw [e1, e3])
    let Dr : W → Prop := fun w => (w = a ∨ w = d) ∧ w ∉ rest
    let f : W → W := fun w => if Dr w then z else w
    let C0 := C.filter (fun w => ¬ ((w = a ∨ w = d) ∧ w ∈ rest))
    have hC0 : ∀ i ∈ C0, i ∈ C ∧ ¬ ((i = a ∨ i = d) ∧ i ∈ rest) := fun i hi => Finset.mem_filter.mp hi
    have hoth : ∀ i ∈ C0, ¬ Dr i → i ≠ a ∧ i ≠ d := by
      intro i hi hD
      obtain ⟨_, hk⟩ := hC0 i hi
      refine ⟨fun e => ?_, fun e => ?_⟩
      · by_cases hr : i ∈ rest
        · exact hk ⟨Or.inl e, hr⟩
        · exact hD ⟨Or.inl e, hr⟩
      · by_cases hr : i ∈ rest
        · exact hk ⟨Or.inr e, hr⟩
        · exact hD ⟨Or.inr e, hr⟩
    have hinj : ∀ i ∈ C0, ∀ j ∈ C0, f i = f j → i = j := by
      intro i hi j hj e
      simp only [f] at e
      by_cases hDi : Dr i
      · by_cases hDj : Dr j
        · by_contra hne
          rcases hDi.1 with rfl | rfl <;> rcases hDj.1 with rfl | rfl
          · exact hne rfl
          · exact hboth hDi.2 hDj.2 (hC0 _ hi).1 (hC0 _ hj).1
          · exact hboth hDj.2 hDi.2 (hC0 _ hj).1 (hC0 _ hi).1
          · exact hne rfl
        · rw [if_pos hDi, if_neg hDj] at e
          exact absurd (e ▸ hC.1 (hC0 j hj).1) hz
      · by_cases hDj : Dr j
        · rw [if_neg hDi, if_pos hDj] at e
          exact absurd (e.symm ▸ hC.1 (hC0 i hi).1) hz
        · rw [if_neg hDi, if_neg hDj] at e; exact e
    have hmem : ∀ i ∈ C0, f i ∈ insert z rest := by
      intro i hi; simp only [f]
      by_cases hDi : Dr i
      · rw [if_pos hDi]; exact Finset.mem_insert_self _ _
      · rw [if_neg hDi]
        obtain ⟨h1, h2⟩ := hoth i hi hDi
        exact Finset.mem_insert_of_mem (hSr i (hC.1 (hC0 i hi).1) h1 h2)
    have hzz : ∀ i ∈ C0, ∀ x, zpt ev T S i x → zpt ev T (insert z rest) (f i) x ∧
        (Dr i → ev z x = ev i x) := by
      intro i hi x ⟨q, hq⟩
      simp only [f]
      by_cases hDi : Dr i
      · rw [if_pos hDi]
        rcases hDi.1 with rfl | rfl
        · obtain ⟨u1, u2, _⟩ := hinh i d (Or.inl ⟨rfl, rfl⟩) hDi.2 x q hq
          exact ⟨⟨q, u1⟩, fun _ => u2⟩
        · obtain ⟨u1, u2, _⟩ := hinh i a (Or.inr ⟨rfl, rfl⟩) hDi.2 x q hq
          exact ⟨⟨q, u1⟩, fun _ => u2⟩
      · rw [if_neg hDi]
        obtain ⟨h1, h2⟩ := hoth i hi hDi
        exact ⟨⟨q, htr i (hC.1 (hC0 i hi).1) h1 h2 x q hq⟩, fun hh => absurd hh hDi⟩
    have hC' := clq_map (S' := insert z rest) f hinj hmem (fun i hi x hx => (hzz i hi x hx).1)
      (fun i hi x y hx hy => by
        simp only [f]
        by_cases hDi : Dr i
        · rw [if_pos hDi, (hzz i hi x hx).2 hDi, (hzz i hi y hy).2 hDi]
        · rw [if_neg hDi])
      (clq_sub (Finset.filter_subset _ C) hC)
    have h2 := h.2 _ _ hC'
    rw [card_image_of_inj f hinj, Finset.card_insert_of_notMem hzr] at h2
    -- counting
    have hsubK : ∀ K : Finset W, (∀ w, (w = a ∨ w = d) → w ∈ rest → w ∈ K) → C.card ≤ C0.card + K.card := by
      intro K hK
      have hsub : C ⊆ C0 ∪ K := by
        intro w hw
        by_cases hk : (w = a ∨ w = d) ∧ w ∈ rest
        · exact Finset.mem_union_right _ (hK w hk.1 hk.2)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hk⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hdr' : d ∉ rest → (insert d rest).card = rest.card + 1 := fun h => Finset.card_insert_of_notMem h
    have hcnt : S.card + C.card ≤ rest.card + 2 + C0.card := by
      by_cases har : a ∈ rest <;> by_cases hdr : d ∈ rest
      · have h1 := hsubK {a, d} (fun w hw _ => by rcases hw with rfl | rfl <;> simp)
        have h3 : ({a, d} : Finset W).card ≤ 2 := Finset.card_le_two
        have hS1 : S.card = rest.card := by
          rw [hS, Finset.insert_eq_of_mem hdr, Finset.insert_eq_of_mem har]
        omega
      · have h1 := hsubK {a} (fun w hw hr => by
          rcases hw with rfl | rfl
          · simp
          · exact absurd hr hdr)
        have hS1 : S.card = rest.card + 1 := by
          rw [hS, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem har), hdr' hdr]
        rw [Finset.card_singleton] at h1; omega
      · have h1 := hsubK {d} (fun w hw hr => by
          rcases hw with rfl | rfl
          · exact absurd hr har
          · simp)
        have hS1 : S.card = rest.card + 1 := by
          rw [hS, Finset.insert_eq_of_mem hdr, Finset.card_insert_of_notMem har]
        rw [Finset.card_singleton] at h1; omega
      · have h1 := hsubK ∅ (fun w hw hr => by
          rcases hw with rfl | rfl
          · exact absurd hr har
          · exact absurd hr hdr)
        have hS1 : S.card = rest.card + 2 := by
          have hna : a ∉ insert d rest := by
            intro hm; rcases Finset.mem_insert.mp hm with e | e
            · exact had e
            · exact har e
          rw [hS, Finset.card_insert_of_notMem hna, hdr' hdr]
        rw [Finset.card_empty] at h1; omega
    cases β <;> simp at h2 ⊢ <;> omega

end GateBound

section Chains
variable {P : Type} (evB : ℕ → P → Bool) (T : P → Bool)

/-- `p` is below `q` for every behaviour in `B`. -/
def leB (B : Finset ℕ) (p q : P) : Prop := ∀ h ∈ B, evB h p = true → evB h q = true

/-- a chain ending below `r` along which the goal drops from 1 to 0 at least `n` times. -/
def dr (B : Finset ℕ) : ℕ → P → Prop
  | 0, _ => True
  | n + 1, r => ∃ x q, dr B n x ∧ T x = true ∧ leB evB B x q ∧ T q = false ∧ leB evB B q r

variable {evB T}

theorem leB_trans {B : Finset ℕ} {p q r : P} (h1 : leB evB B p q) (h2 : leB evB B q r) : leB evB B p r :=
  fun h hh e => h2 h hh (h1 h hh e)

theorem dr_up {B : Finset ℕ} : ∀ (n : ℕ) {x r : P}, dr evB T B n x → leB evB B x r → dr evB T B n r
  | 0, _, _, _, _ => trivial
  | n + 1, _, _, ⟨x, q, h1, h2, h3, h4, h5⟩, h6 => ⟨x, q, h1, h2, h3, h4, leB_trans h5 h6⟩

theorem dr_le {B : Finset ℕ} : ∀ (n m : ℕ) {r : P}, m ≤ n → dr evB T B n r → dr evB T B m r
  | 0, m, r, hm, _ => by
    have : m = 0 := by omega
    subst this; trivial
  | n + 1, m, r, hm, h => by
    by_cases e : m = n + 1
    · subst e; exact h
    · obtain ⟨x, q, h1, _, h3, _, h5⟩ := h
      exact dr_le n m (by omega) (dr_up n h1 (leB_trans h3 h5))

theorem dr_coarse {B B' : Finset ℕ} (hBB : ∀ p q, leB evB B p q → leB evB B' p q) :
    ∀ (n : ℕ) {r : P}, dr evB T B n r → dr evB T B' n r
  | 0, _, _ => trivial
  | n + 1, _, ⟨x, q, h1, h2, h3, h4, h5⟩ => ⟨x, q, dr_coarse hBB n h1, h2, hBB _ _ h3, h4, hBB _ _ h5⟩

theorem dr_goal {B : Finset ℕ} {g : ℕ} (hg : g ∈ B) (hgT : ∀ p, evB g p = T p) (r : P) :
    ¬ dr evB T B 1 r := by
  rintro ⟨x, q, _, h2, h3, h4, _⟩
  have := h3 g hg (by rw [hgT]; exact h2)
  rw [hgT, h4] at this; exact Bool.noConfusion this

/-- Chain splitting at a behaviour `a` of `B`: on each side of the point where `a` turns on, the chain is a
  chain for `B'`. -/
theorem dr_split {B B' : Finset ℕ} {a : ℕ} (ha : a ∈ B)
    (hBB : ∀ p q, leB evB B p q → evB a p = evB a q → leB evB B' p q) :
    ∀ (n : ℕ) {r : P}, dr evB T B n r →
      (evB a r = false → dr evB T B' n r) ∧
      (evB a r = true → ∃ i j, n ≤ i + j + 1 ∧ (∃ s, dr evB T B' i s) ∧ dr evB T B' j r)
  | 0, r, _ => ⟨fun _ => trivial, fun _ => ⟨0, 0, by omega, ⟨r, trivial⟩, trivial⟩⟩
  | n + 1, r, ⟨x, q, h1, h2, h3, h4, h5⟩ => by
    have ih := dr_split ha hBB n h1
    refine ⟨fun har => ?_, fun har => ?_⟩
    · have haq : evB a q = false := by
        cases e : evB a q
        · rfl
        · rw [h5 a ha e] at har; exact absurd har Bool.noConfusion
      have hax : evB a x = false := by
        cases e : evB a x
        · rfl
        · rw [h3 a ha e] at haq; exact absurd haq Bool.noConfusion
      exact ⟨x, q, ih.1 hax, h2, hBB _ _ h3 (hax.trans haq.symm), h4, hBB _ _ h5 (haq.trans har.symm)⟩
    · cases hax : evB a x
      · exact ⟨n, 0, by omega, ⟨x, ih.1 hax⟩, trivial⟩
      · have haq : evB a q = true := h3 a ha hax
        obtain ⟨i, j, hij, hs, hj⟩ := ih.2 hax
        exact ⟨i, j + 1, by omega, hs, ⟨x, q, hj, h2, hBB _ _ h3 (hax.trans haq.symm), h4,
          hBB _ _ h5 (haq.trans har.symm)⟩⟩

/-- NOT step with a new behaviour: one more NOT doubles the number of drops allowed. -/
theorem dr_not_new {B B' : Finset ℕ} {a : ℕ} (ha : a ∈ B)
    (hBB : ∀ p q, leB evB B p q → evB a p = evB a q → leB evB B' p q) (t : ℕ)
    (h' : ∀ r, ¬ dr evB T B' (2 ^ t) r) : ∀ r, ¬ dr evB T B (2 ^ (t + 1)) r := by
  intro r hr
  have hs := dr_split ha hBB _ hr
  cases e : evB a r
  · exact h' r (dr_le _ _ (by rw [Nat.pow_succ]; omega) (hs.1 e))
  · obtain ⟨i, j, hij, ⟨s, hs'⟩, hj⟩ := hs.2 e
    rw [Nat.pow_succ] at hij
    by_cases hi : 2 ^ t ≤ i
    · exact h' s (dr_le _ _ hi hs')
    · exact h' r (dr_le _ _ (by omega) hj)

/-- the same split, counting from below: `m + 1` forced NOTs before give `m` forced NOTs after. -/
theorem dr_not_need {B B' : Finset ℕ} {a : ℕ} (ha : a ∈ B)
    (hBB : ∀ p q, leB evB B p q → evB a p = evB a q → leB evB B' p q) (m : ℕ) {r : P}
    (h : dr evB T B (2 ^ (m + 1)) r) : ∃ s, dr evB T B' (2 ^ m) s := by
  have hs := dr_split ha hBB _ h
  cases e : evB a r
  · exact ⟨r, dr_le _ _ (by rw [Nat.pow_succ]; omega) (hs.1 e)⟩
  · obtain ⟨i, j, hij, ⟨s, hs'⟩, hj⟩ := hs.2 e
    rw [Nat.pow_succ] at hij
    by_cases hi : 2 ^ m ≤ i
    · exact ⟨s, dr_le _ _ hi hs'⟩
    · exact ⟨r, dr_le _ _ (by omega) hj⟩

end Chains

section Live2
def F64 : ℕ := 18446744073709551615

theorem F64_eq : F64 = 2 ^ 64 - 1 := by norm_num [F64]

theorem testBit_F64 (i : ℕ) : F64.testBit i = decide (i < 64) := by
  rw [F64_eq, Nat.testBit_two_pow_sub_one]

def okW (z : ℕ) : Prop := z ≠ 0 ∧ z ≠ F64
def opN (c : Bool) (a d : ℕ) : ℕ := Bool.rec (Nat.land a d) (Nat.lor a d) c

theorem opN_comm (c : Bool) (a d : ℕ) : opN c a d = opN c d a := by
  cases c
  · show Nat.land a d = Nat.land d a; exact Nat.land_comm a d
  · show Nat.lor a d = Nat.lor d a; exact Nat.lor_comm a d

variable (goal : ℕ)

def build2 : ℕ → ℕ → Finset ℕ → Prop
  | 0, _, av => goal ∈ av
  | k + 1, t, av => build2 k t av ∨
      (∃ a ∈ av, ∃ d ∈ av, a ≠ d ∧ ∃ c : Bool, okW (opN c a d) ∧ build2 k t (insert (opN c a d) av)) ∨
      (∃ t', t = t' + 1 ∧ ∃ a ∈ av, okW (Nat.xor F64 a) ∧ build2 k t' (insert (Nat.xor F64 a) av))

def live2 : ℕ → ℕ → Finset ℕ → Prop
  | 0, _, s => s = {goal}
  | k + 1, t, s => live2 k t s ∨
      (∃ a ∈ s, ∃ d ∈ s, a ≠ d ∧ ∃ c : Bool, okW (opN c a d) ∧ opN c a d ∉ s ∧
        ∃ rest : Finset ℕ, s = insert a (insert d rest) ∧ live2 k t (insert (opN c a d) rest)) ∨
      (∃ t', t = t' + 1 ∧ ∃ a ∈ s, okW (Nat.xor F64 a) ∧ Nat.xor F64 a ∉ s ∧
        ∃ rest : Finset ℕ, s = insert a rest ∧ live2 k t' (insert (Nat.xor F64 a) rest))

variable {goal}

theorem build2_mono_k {k n t : ℕ} {av : Finset ℕ} (h : build2 goal k t av) (hle : k ≤ n) :
    build2 goal n t av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build2_mono_t : ∀ (k t t2 : ℕ) (av : Finset ℕ), build2 goal k t av → t ≤ t2 → build2 goal k t2 av
  | 0, _, _, _, h, _ => h
  | k + 1, t, t2, av, h, hle => by
    rcases h with h | ⟨a, ha, d, hd, had, c, hc, h⟩ | ⟨t', rfl, a, ha, hz, h⟩
    · exact Or.inl (build2_mono_t k t t2 av h hle)
    · exact Or.inr (Or.inl ⟨a, ha, d, hd, had, c, hc, build2_mono_t k t t2 _ h hle⟩)
    · obtain ⟨t2', rfl⟩ : ∃ t2', t2 = t2' + 1 := ⟨t2 - 1, by omega⟩
      exact Or.inr (Or.inr ⟨t2', rfl, a, ha, hz, build2_mono_t k t' t2' _ h (by omega)⟩)

theorem live2_mono_t : ∀ (k t t2 : ℕ) (s : Finset ℕ), live2 goal k t s → t ≤ t2 → live2 goal k t2 s
  | 0, _, _, _, h, _ => h
  | k + 1, t, t2, s, h, hle => by
    rcases h with h | ⟨a, ha, d, hd, had, c, hc, hzs, rest, hs, h⟩ | ⟨t', rfl, a, ha, hc, hzs, rest, hs, h⟩
    · exact Or.inl (live2_mono_t k t t2 s h hle)
    · exact Or.inr (Or.inl ⟨a, ha, d, hd, had, c, hc, hzs, rest, hs, live2_mono_t k t t2 _ h hle⟩)
    · obtain ⟨t2', rfl⟩ : ∃ t2', t2 = t2' + 1 := ⟨t2 - 1, by omega⟩
      exact Or.inr (Or.inr ⟨t2', rfl, a, ha, hc, hzs, rest, hs, live2_mono_t k t' t2' _ h (by omega)⟩)

/-- from a build to a live set of needed wires -/
theorem compress2 : ∀ {k t : ℕ} {av : Finset ℕ}, build2 goal k t av → ∃ s ⊆ av, live2 goal k t s
  | 0, _, av, h => ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | k + 1, t, av, h => by
    rcases h with skip | ⟨a, ha, d, hd, had, c, hc, tail⟩ | ⟨t', rfl, a, ha, hc, tail⟩
    · obtain ⟨s, hs, hrun⟩ := compress2 skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨u, hu, hrun⟩ := compress2 tail
      by_cases sub : u ⊆ av
      · exact ⟨u, sub, Or.inl hrun⟩
      · have hzmem : opN c a d ∈ u := by
          by_contra hn; apply sub; intro x hx
          rcases Finset.mem_insert.mp (hu hx) with rfl | ok
          · exact False.elim (hn hx)
          · exact ok
        have hzout : opN c a d ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ hu)
        have hrest : u.erase (opN c a d) ⊆ av := by
          intro x hx; have hx' := Finset.mem_erase.mp hx
          exact (Finset.mem_insert.mp (hu hx'.2)).resolve_left hx'.1
        have hs : insert a (insert d (u.erase (opN c a d))) ⊆ av :=
          Finset.insert_subset ha (Finset.insert_subset hd hrest)
        refine ⟨_, hs, Or.inr (Or.inl ⟨a, Finset.mem_insert_self _ _, d,
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), had, c, hc,
          fun h => hzout (hs h), _, rfl, ?_⟩)⟩
        rwa [Finset.insert_erase hzmem]
    · obtain ⟨u, hu, hrun⟩ := compress2 tail
      by_cases sub : u ⊆ av
      · exact ⟨u, sub, Or.inl (live2_mono_t _ t' (t' + 1) u hrun (by omega))⟩
      · have hzmem : Nat.xor F64 a ∈ u := by
          by_contra hn; apply sub; intro x hx
          rcases Finset.mem_insert.mp (hu hx) with rfl | ok
          · exact False.elim (hn hx)
          · exact ok
        have hzout : Nat.xor F64 a ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ hu)
        have hrest : u.erase (Nat.xor F64 a) ⊆ av := by
          intro x hx; have hx' := Finset.mem_erase.mp hx
          exact (Finset.mem_insert.mp (hu hx'.2)).resolve_left hx'.1
        have hs : insert a (u.erase (Nat.xor F64 a)) ⊆ av := Finset.insert_subset ha hrest
        refine ⟨_, hs, Or.inr (Or.inr ⟨t', rfl, a, Finset.mem_insert_self _ _, hc,
          fun h => hzout (hs h), _, rfl, ?_⟩)⟩
        rwa [Finset.insert_erase hzmem]

theorem first_live2 {k t : ℕ} {s : Finset ℕ} (h : live2 goal (k + 1) t s) :
    s = {goal} ∨
    (∃ a ∈ s, ∃ d ∈ s, a ≠ d ∧ ∃ c : Bool, okW (opN c a d) ∧ opN c a d ∉ s ∧
        ∃ rest : Finset ℕ, s = insert a (insert d rest) ∧ live2 goal k t (insert (opN c a d) rest)) ∨
    (∃ t', t = t' + 1 ∧ ∃ a ∈ s, okW (Nat.xor F64 a) ∧ Nat.xor F64 a ∉ s ∧
        ∃ rest : Finset ℕ, s = insert a rest ∧ live2 goal k t' (insert (Nat.xor F64 a) rest)) := by
  induction k generalizing t s with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step | ustep
    · rcases ih skip with done | ⟨a, ha, d, hd, had, c, hc, hn, r, hs, tail⟩ |
        ⟨t', ht, a, ha, hc, hn, r, hs, tail⟩
      · exact Or.inl done
      · exact Or.inr (Or.inl ⟨a, ha, d, hd, had, c, hc, hn, r, hs, Or.inl tail⟩)
      · exact Or.inr (Or.inr ⟨t', ht, a, ha, hc, hn, r, hs, Or.inl tail⟩)
    · exact Or.inr (Or.inl step)
    · exact Or.inr (Or.inr ustep)

/-- behaviour on the 64 points -/
def evW (w : ℕ) (x : Fin 64) : Bool := w.testBit x.val

theorem evW_opN (c : Bool) (a d : ℕ) (x : Fin 64) : evW (opN c a d) x = opB c (evW a x) (evW d x) := by
  cases c
  · show (a &&& d).testBit x.val = _; rw [Nat.testBit_land]; rfl
  · show (a ||| d).testBit x.val = _; rw [Nat.testBit_lor]; rfl

theorem evW_not (a : ℕ) (x : Fin 64) : evW (Nat.xor F64 a) x = !evW a x := by
  show (F64 ^^^ a).testBit x.val = _
  rw [Nat.testBit_xor, testBit_F64]; simp [x.isLt, evW]

theorem gbound_mono {S : Finset ℕ} {b b' : ℕ} (h : gbound evW (evW goal) S b) (hb : b ≤ b') :
    gbound evW (evW goal) S b' :=
  ⟨h.1, fun C β hC => (h.2 C β hC).trans (by omega)⟩

/-- the invariant of live sets: the goal separates, a NOT count `n` within budget leaves no chain with
  `2 ^ n` drops, and the gate bound holds for the AND/OR gates left. -/
theorem live2_inv : ∀ (k t : ℕ) (s : Finset ℕ), live2 goal k t s →
    ∃ n, n ≤ t ∧ n ≤ k ∧ (∀ r, ¬ dr evW (evW goal) s (2 ^ n) r) ∧ gbound evW (evW goal) s (k - n)
  | 0, t, s, h => by
    have hs : s = {goal} := h
    subst hs
    exact ⟨0, Nat.zero_le _, le_refl _, dr_goal (Finset.mem_singleton_self goal) (fun _ => rfl),
      gbound_goal goal (fun _ => rfl) _⟩
  | k + 1, t, s, h => by
    rcases h with skip | ⟨a, ha, d, hd, had, c, hc, hzs, rest, hs, tail⟩ |
      ⟨t', rfl, a, ha, hc, hzs, rest, hs, tail⟩
    · obtain ⟨n, hnt, hnk, hdr, hg⟩ := live2_inv k t s skip
      exact ⟨n, hnt, by omega, hdr, gbound_mono hg (by omega)⟩
    · obtain ⟨n, hnt, hnk, hdr, hg⟩ := live2_inv k t _ tail
      refine ⟨n, hnt, by omega, ?_, ?_⟩
      · intro r hr
        refine hdr r (dr_coarse ?_ _ hr)
        intro p q hpq w hw hwp
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rw [evW_opN] at hwp ⊢
          have h1 := hpq a ha; have h2 := hpq d hd
          cases c <;> simp only [opB, cond] at hwp ⊢ <;> cases hap : evW a p <;> cases hdp : evW d p <;>
            simp_all
        · exact hpq w (by rw [hs]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw')) hwp
      · have := gbound_bin (ev := evW) (T := evW goal) hs had hzs (fun x => evW_opN c a d x) hg
        rwa [show k - n + 1 = k + 1 - n by omega] at this
    · obtain ⟨n, hnt, hnk, hdr, hg⟩ := live2_inv k t' _ tail
      refine ⟨n + 1, by omega, by omega, ?_, ?_⟩
      · refine dr_not_new ha ?_ n hdr
        intro p q hpq hpa w hw hwp
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rw [evW_not] at hwp ⊢; rw [← hpa]; exact hwp
        · exact hpq w (by rw [hs]; exact Finset.mem_insert_of_mem hw') hwp
      · have := gbound_not (ev := evW) (T := evW goal) hs hzs (fun x => evW_not a x) hg
        rwa [show k + 1 - (n + 1) = k - n by omega]
end Live2

section Bits
/-! Blocks of bits.  `ofBs s f n` has `n` blocks of `s` bits, block `b` holding `f b`. -/

theorem land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
theorem mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl

theorem brecT {α : Type} (f t : α) {b : Bool} (h : b = true) : Bool.rec (motive := fun _ => α) f t b = t := by
  subst h; rfl
theorem brecF {α : Type} (f t : α) {b : Bool} (h : b = false) : Bool.rec (motive := fun _ => α) f t b = f := by
  subst h; rfl

def ofBs (s : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ofBs s f n + 2 ^ (s * n) * f n

theorem ofBs_lt {s : ℕ} {f : ℕ → ℕ} : ∀ {n : ℕ}, (∀ b < n, f b < 2 ^ s) → ofBs s f n < 2 ^ (s * n)
  | 0, _ => by simp [ofBs]
  | n + 1, h => by
    have ih : ofBs s f n < 2 ^ (s * n) := ofBs_lt (fun b hb => h b (by omega))
    have hf : f n + 1 ≤ 2 ^ s := h n (by omega)
    have h2 : 2 ^ (s * n) * f n + 2 ^ (s * n) ≤ 2 ^ (s * (n + 1)) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, ← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hf
    show ofBs s f n + 2 ^ (s * n) * f n < 2 ^ (s * (n + 1))
    omega

theorem testBit_ofBs {s : ℕ} (hs : 0 < s) {f : ℕ → ℕ} : ∀ {n : ℕ}, (∀ b < n, f b < 2 ^ s) → ∀ i,
    (ofBs s f n).testBit i = (decide (i < s * n) && (f (i / s)).testBit (i % s))
  | 0, _, i => by simp [ofBs]
  | n + 1, h, i => by
    have ih := testBit_ofBs hs (n := n) (fun b hb => h b (by omega))
    have hlt : ofBs s f n < 2 ^ (s * n) := ofBs_lt (fun b hb => h b (by omega))
    have hsn : s * (n + 1) = s * n + s := by rw [Nat.mul_succ]
    show (ofBs s f n + 2 ^ (s * n) * f n).testBit i = _
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hlt]
    by_cases hi : i < s * n
    · have : i < s * (n + 1) := by omega
      rw [if_pos hi, ih i]; simp [hi, this]
    · rw [if_neg hi]
      by_cases hi2 : i < s * (n + 1)
      · have hq : i / s = n := Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega)
          (by rw [Nat.mul_comm]; exact hi2)
        have hr : i % s = i - s * n := by
          have := Nat.div_add_mod i s; rw [hq] at this; omega
        simp [hi2, hq, hr]
      · have hf := h n (by omega)
        have hle : s ≤ i - s * n := by omega
        have : f n < 2 ^ (i - s * n) := lt_of_lt_of_le hf (Nat.pow_le_pow_right (by norm_num) hle)
        simp [hi2, Nat.testBit_lt_two_pow this]

theorem ofBs_congr {s : ℕ} {f g : ℕ → ℕ} : ∀ {n : ℕ}, (∀ b < n, f b = g b) → ofBs s f n = ofBs s g n
  | 0, _ => rfl
  | n + 1, h => by
    show ofBs s f n + 2 ^ (s * n) * f n = ofBs s g n + 2 ^ (s * n) * g n
    rw [ofBs_congr (fun b hb => h b (by omega)), h n (by omega)]

theorem ofBs_add {s : ℕ} (f g : ℕ → ℕ) : ∀ n, ofBs s f n + ofBs s g n = ofBs s (fun b => f b + g b) n
  | 0 => rfl
  | n + 1 => by
    show ofBs s f n + 2 ^ (s * n) * f n + (ofBs s g n + 2 ^ (s * n) * g n) =
      ofBs s (fun b => f b + g b) n + 2 ^ (s * n) * (f n + g n)
    rw [← ofBs_add f g n]; ring

theorem ofBs_mul {s : ℕ} (f : ℕ → ℕ) (c : ℕ) : ∀ n, ofBs s f n * c = ofBs s (fun b => f b * c) n
  | 0 => by simp [ofBs]
  | n + 1 => by
    show (ofBs s f n + 2 ^ (s * n) * f n) * c = ofBs s (fun b => f b * c) n + 2 ^ (s * n) * (f n * c)
    rw [← ofBs_mul f c n]; ring

theorem ofBs_sum (s : ℕ) (f : ℕ → ℕ) : ∀ n, ofBs s f n = ∑ b ∈ Finset.range n, 2 ^ (s * b) * f b
  | 0 => by simp [ofBs]
  | n + 1 => by rw [Finset.sum_range_succ, ← ofBs_sum s f n]; rfl

theorem testBit_ofB {f : ℕ → ℕ} (hf : ∀ b < 64, f b < 2 ^ 64) (i : ℕ) :
    (ofBs 64 f 64).testBit i = (decide (i < 4096) && (f (i / 64)).testBit (i % 64)) :=
  testBit_ofBs (by norm_num) hf i

theorem ofB_land {f g : ℕ → ℕ} (hf : ∀ b < 64, f b < 2 ^ 64) (hg : ∀ b < 64, g b < 2 ^ 64) :
    ofBs 64 f 64 &&& ofBs 64 g 64 = ofBs 64 (fun b => f b &&& g b) 64 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_land, testBit_ofB hf, testBit_ofB hg,
    testBit_ofB (fun b hb => Nat.and_lt_two_pow _ (hg b hb)), Nat.testBit_land]
  cases decide (i < 4096) <;> simp

theorem ofB_lor {f g : ℕ → ℕ} (hf : ∀ b < 64, f b < 2 ^ 64) (hg : ∀ b < 64, g b < 2 ^ 64) :
    ofBs 64 f 64 ||| ofBs 64 g 64 = ofBs 64 (fun b => f b ||| g b) 64 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_lor, testBit_ofB hf, testBit_ofB hg,
    testBit_ofB (fun b hb => Nat.or_lt_two_pow (hf b hb) (hg b hb)), Nat.testBit_lor]
  cases decide (i < 4096) <;> simp

/-- block `b` of `X` -/
def blk (X b : ℕ) : ℕ := (X >>> (64 * b)) % 2 ^ 64

theorem blk_lt (X b : ℕ) : blk X b < 2 ^ 64 := Nat.mod_lt _ (by norm_num)

theorem testBit_blk (X b q : ℕ) : (blk X b).testBit q = (decide (q < 64) && X.testBit (64 * b + q)) := by
  unfold blk
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem ofB_blk {X : ℕ} (hX : X < 2 ^ 4096) : ofBs 64 (blk X) 64 = X := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_ofB (fun b _ => blk_lt X b), testBit_blk]
  by_cases hi : i < 4096
  · have h1 : i % 64 < 64 := Nat.mod_lt _ (by norm_num)
    have h2 : 64 * (i / 64) + i % 64 = i := Nat.div_add_mod i 64
    simp [hi, h1, h2]
  · simp only [hi, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hX (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

theorem ne_zero_iff_bit {x : ℕ} : x ≠ 0 ↔ ∃ i, x.testBit i = true := by
  constructor
  · intro h
    by_contra hn
    exact h (Nat.eq_of_testBit_eq (fun i => by
      cases hb : x.testBit i
      · simp
      · exact absurd ⟨i, hb⟩ hn))
  · rintro ⟨i, hi⟩ h0
    rw [h0, Nat.zero_testBit] at hi
    cases hi

theorem blk_ne_zero {X b : ℕ} : blk X b ≠ 0 ↔ ∃ q < 64, X.testBit (64 * b + q) = true := by
  rw [ne_zero_iff_bit]; simp only [testBit_blk, Bool.and_eq_true, decide_eq_true_eq]

theorem lt_of_bits {x n : ℕ} (h : ∀ i, x.testBit i = true → i < n) : x < 2 ^ n :=
  Nat.lt_pow_two_of_testBit x (fun i hi => by
    cases hx : x.testBit i
    · rfl
    · exact absurd (h i hx) (by omega))

/-- is the 64-bit block not zero -/
def nzv (x : ℕ) : ℕ := if x = 0 then 0 else 1

theorem nzv_lt (x : ℕ) : nzv x < 2 := by unfold nzv; split_ifs <;> norm_num

theorem bit63 {x : ℕ} (hx : x < 2 ^ 64) :
    ((x % 2 ^ 63 + (2 ^ 63 - 1)).testBit 63 || x.testBit 63) = decide (x ≠ 0) := by
  have e : (2 : ℕ) ^ 63 = 9223372036854775808 := by norm_num
  have e2 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  rw [e2] at hx
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, e]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem nz_block {x : ℕ} (hx : x < 2 ^ 64) :
    ((x &&& (2 ^ 63 - 1)) + (2 ^ 63 - 1) ||| x) &&& 2 ^ 63 = 2 ^ 63 * nzv x := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_land, Nat.testBit_two_pow, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_lor]
  by_cases hi : 63 = i
  · subst hi
    rw [bit63 hx]
    unfold nzv; by_cases h0 : x = 0
    · rw [if_pos h0, Nat.mul_zero, Nat.zero_testBit]; simp [h0]
    · rw [if_neg h0, Nat.mul_one, Nat.testBit_two_pow_self]; simp [h0]
  · have h2 : (2 ^ 63 : ℕ).testBit i = false := Nat.testBit_two_pow_of_ne hi
    have : (2 ^ 63 * nzv x).testBit i = false := by
      unfold nzv; split_ifs
      · rw [Nat.mul_zero, Nat.zero_testBit]
      · rw [Nat.mul_one]; exact h2
    rw [this]; simp [hi]

def LO : ℕ := 0x7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff
def HI : ℕ := 0x8000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000
def GMOD : ℕ := 0x1ffffffffffffffff

theorem hLO : LO = ofBs 64 (fun _ => 2 ^ 63 - 1) 64 := by decide +kernel
theorem hHI : HI = ofBs 64 (fun _ => 2 ^ 63) 64 := by decide +kernel
theorem hGMOD : GMOD = 2 ^ 65 - 1 := by decide +kernel

/-- top bit of block `b` set iff block `b` is not zero -/
def nzTop (X : ℕ) : ℕ := Nat.land (Nat.lor (Nat.add (Nat.land X LO) LO) X) HI

theorem nzTop_ofB {f : ℕ → ℕ} (hf : ∀ b < 64, f b < 2 ^ 64) :
    nzTop (ofBs 64 f 64) = ofBs 64 (fun b => 2 ^ 63 * nzv (f b)) 64 := by
  have hlo : ∀ b < 64, (fun _ => 2 ^ 63 - 1 : ℕ → ℕ) b < 2 ^ 64 := fun b _ => by norm_num
  have hhi : ∀ b < 64, (fun _ => 2 ^ 63 : ℕ → ℕ) b < 2 ^ 64 := fun b _ => by norm_num
  have h1 : ∀ b < 64, (fun b => f b &&& (2 ^ 63 - 1)) b < 2 ^ 64 :=
    fun b _ => lt_of_le_of_lt Nat.and_le_right (by norm_num)
  have h2 : ∀ b < 64, (fun b => (f b &&& (2 ^ 63 - 1)) + (2 ^ 63 - 1)) b < 2 ^ 64 := by
    intro b _
    have : f b &&& (2 ^ 63 - 1) ≤ 2 ^ 63 - 1 := Nat.and_le_right
    show (f b &&& (2 ^ 63 - 1)) + (2 ^ 63 - 1) < 2 ^ 64
    have e : (2 : ℕ) ^ 64 = 2 * 2 ^ 63 := by norm_num
    have : 0 < (2 : ℕ) ^ 63 := by norm_num
    omega
  have h3 : ∀ b < 64, (fun b => (f b &&& (2 ^ 63 - 1)) + (2 ^ 63 - 1) ||| f b) b < 2 ^ 64 :=
    fun b hb => Nat.or_lt_two_pow (h2 b hb) (hf b hb)
  unfold nzTop
  simp only [land_eq, lor_eq, add_eq]
  rw [hLO, ofB_land hf hlo, ofBs_add, ofB_lor h2 hf, hHI, ofB_land h3 hhi]
  exact ofBs_congr (fun b hb => nz_block (hf b hb))

theorem nzTop_eq {X : ℕ} (hX : X < 2 ^ 4096) :
    nzTop X = ofBs 64 (fun b => 2 ^ 63 * nzv (blk X b)) 64 := by
  conv_lhs => rw [← ofB_blk hX]
  exact nzTop_ofB (fun b _ => blk_lt X b)

theorem gat_ofB (y : ℕ → ℕ) (hy : ∀ b, y b < 2) :
    ofBs 64 (fun b => 2 ^ 63 * y b) 64 % (2 ^ 65 - 1) = ofBs 1 (fun r => y (63 - r)) 64 := by
  have hm : Nat.ModEq (2 ^ 65 - 1) (2 ^ 65) 1 := by
    show 2 ^ 65 % (2 ^ 65 - 1) = 1 % (2 ^ 65 - 1); norm_num
  have key : ∀ b ∈ Finset.range 64, 2 ^ (64 * b) * (2 ^ 63 * y b) % (2 ^ 65 - 1) =
      2 ^ (63 - b) * y b % (2 ^ 65 - 1) := by
    intro b hb
    have hb' : b < 64 := Finset.mem_range.mp hb
    have e1 : 2 ^ (64 * b) * (2 ^ 63 * y b) = (2 ^ 65) ^ b * (2 ^ (63 - b) * y b) := by
      rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
      congr 2; omega
    rw [e1]
    have := (hm.pow b).mul_right (2 ^ (63 - b) * y b)
    rw [one_pow, one_mul] at this
    exact this
  have e3 : ∑ b ∈ Finset.range 64, 2 ^ (63 - b) * y b = ofBs 1 (fun r => y (63 - r)) 64 := by
    rw [ofBs_sum]
    have hr : ∑ j ∈ Finset.range 64, 2 ^ (63 - (64 - 1 - j)) * y (64 - 1 - j) =
        ∑ j ∈ Finset.range 64, 2 ^ (63 - j) * y j :=
      Finset.sum_range_reflect (fun b => 2 ^ (63 - b) * y b) 64
    rw [← hr]
    apply Finset.sum_congr rfl; intro b hb
    have hb' : b < 64 := Finset.mem_range.mp hb
    show 2 ^ (63 - (64 - 1 - b)) * y (64 - 1 - b) = 2 ^ (1 * b) * y (63 - b)
    rw [show 63 - (64 - 1 - b) = 1 * b by omega, show 64 - 1 - b = 63 - b by omega]
  have hlt : ofBs 1 (fun r => y (63 - r)) 64 < 2 ^ 65 - 1 :=
    lt_of_lt_of_le (ofBs_lt (fun b _ => by rw [pow_one]; exact hy _)) (by norm_num)
  rw [ofBs_sum]
  beta_reduce
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl key, ← Finset.sum_nat_mod, e3]
  exact Nat.mod_eq_of_lt hlt

theorem testBit_ofB1 {g : ℕ → ℕ} (hg : ∀ b, g b < 2) (i : ℕ) :
    (ofBs 1 g 64).testBit i = (decide (i < 64) && decide (g i = 1)) := by
  rw [testBit_ofBs (by norm_num) (fun b _ => by rw [pow_one]; exact hg b)]
  simp only [Nat.div_one, Nat.mod_one, Nat.one_mul, Nat.testBit_zero]
  have := hg i
  congr 1; apply decide_eq_decide.mpr; omega

/-- the 64-bit set of points `p` whose row block `63 - p` is not zero -/
def gnz (X : ℕ) : ℕ := Nat.mod (nzTop X) GMOD

theorem testBit_gnz {X : ℕ} (hX : X < 2 ^ 4096) (r : ℕ) :
    (gnz X).testBit r = true ↔ r < 64 ∧ ∃ q < 64, X.testBit (64 * (63 - r) + q) = true := by
  unfold gnz
  rw [mod_eq, nzTop_eq hX, hGMOD, gat_ofB _ (fun b => nzv_lt _), testBit_ofB1 (fun b => nzv_lt _)]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hr, h⟩
    refine ⟨hr, blk_ne_zero.mp ?_⟩
    intro h0; unfold nzv at h; simp [h0] at h
  · rintro ⟨hr, h⟩
    refine ⟨hr, ?_⟩
    unfold nzv; rw [if_neg (blk_ne_zero.mpr h)]

theorem gnz_lt (X : ℕ) (hX : X < 2 ^ 4096) : gnz X < 2 ^ 64 :=
  lt_of_bits (fun i hi => ((testBit_gnz hX i).mp hi).1)
end Bits

def TT : ℕ := 361850981887360955

section Core
/-! Tables over pairs of the 64 points: the pair `(p, q)` sits at bit `64 * (63 - p) + q`.  An element
  is `(w, R, C)` with `R` holding `w p` and `C` holding `w q` at that bit. -/

def F4K : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def BS : ℕ := 0x1000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001
def DIAG : ℕ := 0x1000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000000

def csp (w : ℕ) : ℕ := Nat.mul w BS
/-- the points above some point of `X` in the order `GE` -/
def upS (GE X : ℕ) : ℕ := gnz (Nat.land (csp X) GE)
def mkD (w : ℕ) : ℕ × ℕ × ℕ := (w, Nat.mul (Nat.shiftRight (nzTop (Nat.land (csp w) DIAG)) 63) F64, csp w)

def eOp (c : Bool) (a d : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  Bool.rec (Nat.land a.1 d.1, Nat.land a.2.1 d.2.1, Nat.land a.2.2 d.2.2)
    (Nat.lor a.1 d.1, Nat.lor a.2.1 d.2.1, Nat.lor a.2.2 d.2.2) c
def eNot (a : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (Nat.xor F64 a.1, Nat.xor F4K a.2.1, Nat.xor F4K a.2.2)

def dM (e : ℕ × ℕ × ℕ) : ℕ := Nat.xor e.2.1 e.2.2
def geM (e : ℕ × ℕ × ℕ) : ℕ := Nat.lor e.2.1 (Nat.xor F4K e.2.2)

/-- the pairs some member tells apart, and the pairs every member orders `q ≤ p` -/
def tabs (l : List (ℕ × ℕ × ℕ)) : ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ × ℕ) (0, F4K) (fun e _ ih => (Nat.lor ih.1 (dM e), Nat.land ih.2 (geM e))) l

def orB (x y : Bool) : Bool := Bool.rec y true x
def andB (x y : Bool) : Bool := Bool.rec false y x
def minN (a b : ℕ) : ℕ := Bool.rec b a (Nat.ble a b)
def lenL {α : Type} (l : List α) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) l
end Core

section Goal
def TE : ℕ × ℕ × ℕ := mkD TT
def TDm : ℕ := dM TE
def TZ : ℕ := Nat.xor F64 TT

def stepQ (GE X : ℕ) : ℕ := Nat.land (upS GE (Nat.land (upS GE X) TT)) TZ

/-- 0, 1 or 2 when chains with 1, 2 or 4 drops are absent; stops early above `cap`.  `s` is one step. -/
def needF (q1 : ℕ) (s : ℕ → ℕ) (cap : ℕ) : ℕ :=
  (fun Q1 : ℕ => Bool.rec
    (Bool.rec
      ((fun Q2 : ℕ => Bool.rec
         (Bool.rec (Bool.rec 3 2 (Nat.beq (s (s Q2)) 0)) (cap + 1) (Nat.ble cap 1))
         1 (Nat.beq Q2 0)) (s Q1))
      (cap + 1) (Nat.beq cap 0))
    0 (Nat.beq Q1 0)) q1

def needC (GE cap : ℕ) : ℕ := needF (Nat.land (upS GE TT) TZ) (stepQ GE) cap

/-- pairs where at least one / at least two members differ -/
def stepO (e : ℕ × ℕ × ℕ) (O : ℕ × ℕ) : ℕ × ℕ := (Nat.lor O.1 (dM e), Nat.lor O.2 (Nat.land O.1 (dM e)))
def oneTwo (l : List (ℕ × ℕ × ℕ)) : ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
    (fun e _ ih => (Nat.lor ih.1 (dM e), Nat.lor ih.2 (Nat.land ih.1 (dM e)))) l

/-- per member, last member first: (points it alone separates from a point of the other value,
  its behaviour) -/
def zsOf (X1 : ℕ) (l : List (ℕ × ℕ × ℕ)) (acc : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → List (ℕ × ℕ)) (fun acc => acc)
    (fun e _ ih acc => ih ((gnz (Nat.land X1 (dM e)), e.1) :: acc)) l acc

def ncst (Z W : ℕ) : Bool := (fun X : ℕ => andB (!(Nat.beq X 0)) (!(Nat.beq X Z))) (Nat.land Z W)
def midZ (v : ℕ × ℕ) : Bool := orB (ncst (Nat.land v.1 TT) v.2) (ncst (Nat.land v.1 TZ) v.2)
def adjZ (u v : ℕ × ℕ) : Bool := orB (ncst (Nat.land u.1 v.1) u.2) (ncst (Nat.land u.1 v.1) v.2)
def allAdj (v : ℕ × ℕ) (C : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun u _ ih => andB (adjZ v u) ih) C

/-- is there a clique (members in list order) with size plus beta at least `m`? -/
def ext (m : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) → ℕ → Bool → Bool :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → ℕ → Bool → Bool)
    (fun _ c β => Nat.ble m (c + Bool.rec 0 1 β))
    (fun v rest ih C c β => Bool.rec
      (orB (ih C c β) (andB (allAdj v C) (ih (v :: C) (c + 1) (andB β (midZ v)))))
      false (Nat.blt (c + 2 + lenL rest) m)) l

def anyMid (vs : List (ℕ × ℕ)) : Bool := List.rec (motive := fun _ => Bool) false (fun v _ ih => orB (midZ v) ih) vs
def anyEdge (vs : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun v rest ih => orB (List.rec (motive := fun _ => Bool) false (fun u _ ih2 => orB (adjZ v u) ih2) rest) ih) vs

/-- some clique `C` among the members `s` of `l` has `|C| + β ≥ m` -/
def clqSubO (O : ℕ × ℕ) (s : List (ℕ × ℕ × ℕ)) (m : ℕ) : Bool :=
  (fun vs : List (ℕ × ℕ) => Bool.rec (ext m vs [] 0 true) (orB (anyMid vs) (anyEdge vs)) (Nat.ble m 2))
    (zsOf (Nat.land TDm (Nat.xor F4K O.2)) s [])
def clqSub (l s : List (ℕ × ℕ × ℕ)) (m : ℕ) : Bool := clqSubO (oneTwo l) s m

def clqKill (l : List (ℕ × ℕ × ℕ)) (m : ℕ) : Bool := clqSub l l m

/-- the wires of `S` at the positions named by the bits of `e` -/
def selW (e : ℕ) (S : List (ℕ × ℕ × ℕ)) : List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun x _ ih e => Bool.rec (ih (Nat.div e 2)) (x.1 :: ih (Nat.div e 2)) (Nat.beq (Nat.mod e 2) 1)) S e
def memN (w : ℕ) (W : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun y _ ih => orB (Nat.beq y w) ih) W
def filtL (p : ℕ × ℕ × ℕ → Bool) (l : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ × ℕ)) [] (fun x _ ih => Bool.rec ih (x :: ih) (p x)) l
/-- `W` without its members below `v` (both sorted) -/
def dropLt (v : ℕ) (W : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun w W' ih => Bool.rec (w :: W') ih (Nat.blt w v)) W
/-- the members of `l` whose wire is in `W`, by one merge walk (both sorted; a sublist of `l` in any case) -/
def pickM (l : List (ℕ × ℕ × ℕ)) (W : List ℕ) : List (ℕ × ℕ × ℕ) :=
  List.rec (motive := fun _ => List ℕ → List (ℕ × ℕ × ℕ)) (fun _ => [])
    (fun x _ ih W => (fun W2 : List ℕ => List.rec (motive := fun _ => List (ℕ × ℕ × ℕ)) []
      (fun w W3 _ => Bool.rec (ih W2) (x :: ih W3) (Nat.beq w x.1)) W2) (dropLt x.1 W)) l W
def insN (v : ℕ) (W : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [v] (fun w W' ih => Bool.rec (w :: ih) (v :: w :: W') (Nat.blt v w)) W
/-- the members of `l` a menu entry names: bit 0 the new wire `zw`, bit `i + 1` position `i` of the parent `S` -/
def pickE (e : ℕ) (S : List (ℕ × ℕ × ℕ)) (zw : ℕ) (l : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  pickM l (Bool.rec (selW (Nat.div e 2) S) (insN zw (selW (Nat.div e 2) S)) (Nat.beq (Nat.mod e 2) 1))
/-- the menu entries only: a kid no entry kills is kept (and must then be in the next level) -/
def menuE (M : List ℕ) (S : List (ℕ × ℕ × ℕ)) (zw : ℕ) (l : List (ℕ × ℕ × ℕ)) (O : ℕ × ℕ) (m : ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun e _ ih => orB (clqSubO O (pickE e S zw l) m) ih) M
/-- no menu: the full search -/
def clqMenu (M : List ℕ) (S : List (ℕ × ℕ × ℕ)) (zw : ℕ) (l : List (ℕ × ℕ × ℕ)) (O : ℕ × ℕ) (m : ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) (clqKill l m) (fun e rest _ => menuE (e :: rest) S zw l O m) M

/-- the filter on a candidate of size `sz` with tables `A` at fuel `k` with NOT budget `t` -/
def keepF (k t sz : ℕ) (A : ℕ × ℕ) (nC : ℕ → ℕ) (cK : ℕ → Bool) : Bool :=
  Bool.rec false
    (Bool.rec false
      ((fun cap : ℕ => (fun nd : ℕ => Bool.rec false (!(cK (k + 3 - sz - nd))) (Nat.ble nd cap))
          (nC cap)) (minN t (k + 1 - sz)))
      (Nat.beq (Nat.land TDm A.1) TDm))
    (Nat.ble sz (k + 1))

/-- the filter; `A` is the pair of tables of `l`, built incrementally by the caller -/
def keepV (M : List ℕ) (S : List (ℕ × ℕ × ℕ)) (zw : ℕ) (k t : ℕ) (l : List (ℕ × ℕ × ℕ)) (A O : ℕ × ℕ) : Bool :=
  keepF k t (lenL l) A (needC A.2) (clqMenu M S zw l O)
end Goal

section Kids
def insE (e : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ × ℕ)) [e]
    (fun x xs ih => Bool.rec (x :: ih) (e :: x :: xs) (Nat.blt e.1 x.1)) l
def remW (a : ℕ) (l : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ × ℕ)) [] (fun x _ ih => Bool.rec (x :: ih) ih (Nat.beq x.1 a)) l
def memW (w : ℕ) (l : List (ℕ × ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => orB (Nat.beq x.1 w) ih) l
def wsOf (l : List (ℕ × ℕ × ℕ)) : List ℕ := List.rec (motive := fun _ => List ℕ) [] (fun x _ ih => x.1 :: ih) l
def emit (M : List ℕ) (S : List (ℕ × ℕ × ℕ)) (zw : ℕ) (k t : ℕ) (l : List (ℕ × ℕ × ℕ)) (A O : ℕ × ℕ)
    (acc : List (List ℕ)) : List (List ℕ) :=
  Bool.rec acc ((t :: wsOf l) :: acc) (keepV M S zw k t l A O)

def sepT (X : ℕ) : Bool := Nat.beq (Nat.land TDm X) TDm
def emitS (b : Bool) (M : List ℕ) (S : List (ℕ × ℕ × ℕ)) (zw : ℕ) (k t : ℕ) (l : List (ℕ × ℕ × ℕ)) (A O : ℕ × ℕ)
    (acc : List (List ℕ)) : List (List ℕ) :=
  Bool.rec acc (emit M S zw k t l A O acc) b

/-- kids of the gate `c` on `a, d`, at fuel `k`; the separation test runs first on tables built from `r0` -/
def pairK (M : List ℕ) (k t : ℕ) (S : List (ℕ × ℕ × ℕ)) (a d : ℕ × ℕ × ℕ) (c : Bool) (acc : List (List ℕ)) :
    List (List ℕ) :=
  (fun z : ℕ × ℕ × ℕ => Bool.rec
    ((fun r0 : List (ℕ × ℕ × ℕ) => (fun A0 O0 : ℕ × ℕ =>
       emitS (sepT (Nat.lor A0.1 (dM z))) M S z.1 k t (insE z r0)
         (Nat.lor A0.1 (dM z), Nat.land A0.2 (geM z)) (stepO z O0)
       (emitS (sepT (Nat.lor (Nat.lor A0.1 (dM d)) (dM z))) M S z.1 k t (insE z (insE d r0))
         (Nat.lor (Nat.lor A0.1 (dM d)) (dM z), Nat.land (Nat.land A0.2 (geM d)) (geM z)) (stepO z (stepO d O0))
       (emitS (sepT (Nat.lor (Nat.lor A0.1 (dM a)) (dM z))) M S z.1 k t (insE z (insE a r0))
         (Nat.lor (Nat.lor A0.1 (dM a)) (dM z), Nat.land (Nat.land A0.2 (geM a)) (geM z)) (stepO z (stepO a O0))
       (emitS (sepT (Nat.lor (Nat.lor (Nat.lor A0.1 (dM d)) (dM a)) (dM z))) M S z.1 k t (insE z (insE a (insE d r0)))
         (Nat.lor (Nat.lor (Nat.lor A0.1 (dM d)) (dM a)) (dM z), Nat.land (Nat.land (Nat.land A0.2 (geM d)) (geM a)) (geM z))
         (stepO z (stepO a (stepO d O0)))
         acc))))
      (tabs r0) (oneTwo r0))
      (remW a.1 (remW d.1 S)))
    acc (orB (Nat.beq z.1 0) (orB (Nat.beq z.1 F64) (memW z.1 S)))) (eOp c a d)

def notK (M : List ℕ) (k t : ℕ) (S : List (ℕ × ℕ × ℕ)) (a : ℕ × ℕ × ℕ) (acc : List (List ℕ)) : List (List ℕ) :=
  (fun z : ℕ × ℕ × ℕ => Bool.rec
    ((fun r0 : List (ℕ × ℕ × ℕ) => (fun A0 O0 : ℕ × ℕ =>
       emitS (sepT (Nat.lor A0.1 (dM z))) M S z.1 k (t - 1) (insE z r0)
         (Nat.lor A0.1 (dM z), Nat.land A0.2 (geM z)) (stepO z O0)
       (emitS (sepT (Nat.lor (Nat.lor A0.1 (dM a)) (dM z))) M S z.1 k (t - 1) (insE z (insE a r0))
         (Nat.lor (Nat.lor A0.1 (dM a)) (dM z), Nat.land (Nat.land A0.2 (geM a)) (geM z)) (stepO z (stepO a O0)) acc))
      (tabs r0) (oneTwo r0))
      (remW a.1 S))
    acc (orB (Nat.beq t 0) (memW z.1 S))) (eNot a)

def innerK (M : List ℕ) (k t : ℕ) (S : List (ℕ × ℕ × ℕ)) (a : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ))
    (acc : List (List ℕ)) : List (List ℕ) :=
  List.rec (motive := fun _ => List (List ℕ) → List (List ℕ)) (fun acc => acc)
    (fun d _ ih acc => pairK M k t S a d false (pairK M k t S a d true (ih acc))) l acc

def outerK (M : List ℕ) (k t : ℕ) (S : List (ℕ × ℕ × ℕ)) (l : List (ℕ × ℕ × ℕ)) (acc : List (List ℕ)) :
    List (List ℕ) :=
  List.rec (motive := fun _ => List (List ℕ) → List (List ℕ)) (fun acc => acc)
    (fun a rest ih acc => innerK M k t S a rest (notK M k t S a (ih acc))) l acc

def mkL (ws : List ℕ) : List (ℕ × ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ × ℕ)) [] (fun w _ ih => mkD w :: ih) ws

def hdM (ML : List (List ℕ)) : List ℕ := List.rec (motive := fun _ => List ℕ) [] (fun x _ _ => x) ML
def tlM (ML : List (List ℕ)) : List (List ℕ) := List.rec (motive := fun _ => List (List ℕ)) [] (fun _ xs _ => xs) ML

/-- the kept kids, at fuel `k`, of the states `t :: ws` in `L`; `ML` holds the clique menus, aligned with `L` -/
def expandL (k : ℕ) (L : List (List ℕ)) (ML : List (List ℕ)) : List (List ℕ) :=
  List.rec (motive := fun _ => List (List ℕ) → List (List ℕ)) (fun _ => [])
    (fun key _ ih ML => List.rec (motive := fun _ => List (List ℕ)) (ih (tlM ML))
      (fun t ws _ => outerK (hdM ML) k t (mkL ws) (mkL ws) (ih (tlM ML))) key) L ML
end Kids

section Sem
/-! What the tables compute. -/

theorem beqT {a b : ℕ} (h : a = b) : Nat.beq a b = true := by subst h; exact Nat.beq_refl a
theorem beqF {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem F4K_eq : F4K = 2 ^ 4096 - 1 := by decide +kernel
theorem testBit_F4K (i : ℕ) : F4K.testBit i = decide (i < 4096) := by
  rw [F4K_eq, Nat.testBit_two_pow_sub_one]
theorem hBS : BS = ofBs 64 (fun _ => 1) 64 := by decide +kernel
theorem hDIAG : DIAG = ofBs 64 (fun b => 2 ^ (63 - b)) 64 := by decide +kernel
theorem hTT : TT < 2 ^ 64 := by decide +kernel

theorem csp_eq {w : ℕ} (hw : w < 2 ^ 64) : csp w = ofBs 64 (fun _ => w) 64 := by
  unfold csp; rw [mul_eq, hBS, Nat.mul_comm w, ofBs_mul]
  exact ofBs_congr (fun b _ => Nat.one_mul w)

theorem csp_lt {w : ℕ} (hw : w < 2 ^ 64) : csp w < 2 ^ 4096 := by
  rw [csp_eq hw]; exact ofBs_lt (fun _ _ => hw)

theorem testBit_csp {w : ℕ} (hw : w < 2 ^ 64) (i : ℕ) :
    (csp w).testBit i = (decide (i < 4096) && w.testBit (i % 64)) := by
  rw [csp_eq hw, testBit_ofB (fun _ _ => hw)]

theorem nzv_and_pow (w j : ℕ) : nzv (w &&& 2 ^ j) = (w.testBit j).toNat := by
  unfold nzv
  cases h : w.testBit j
  · have : w &&& 2 ^ j = 0 := Nat.eq_of_testBit_eq (fun i => by
      rw [Nat.testBit_land, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hij : j = i
      · subst hij; simp [h]
      · simp [hij])
    rw [if_pos this]; rfl
  · have : w &&& 2 ^ j ≠ 0 := ne_zero_iff_bit.mpr ⟨j, by rw [Nat.testBit_land, Nat.testBit_two_pow, h]; simp⟩
    rw [if_neg this]; rfl

theorem testBit_rowT {w : ℕ} (hw : w < 2 ^ 64) (i : ℕ) :
    (mkD w).2.1.testBit i = (decide (i < 4096) && w.testBit (63 - i / 64)) := by
  show (Nat.mul (Nat.shiftRight (nzTop (Nat.land (csp w) DIAG)) 63) F64).testBit i = _
  have hp : ∀ b < 64, (2 : ℕ) ^ (63 - b) < 2 ^ 64 := fun b _ => Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h1 : Nat.land (csp w) DIAG = ofBs 64 (fun b => w &&& 2 ^ (63 - b)) 64 := by
    rw [land_eq, csp_eq hw, hDIAG, ofB_land (fun _ _ => hw) hp]
  have h2 : nzTop (Nat.land (csp w) DIAG) = 2 ^ 63 * ofBs 64 (fun b => (w.testBit (63 - b)).toNat) 64 := by
    rw [h1, nzTop_ofB (fun b hb => Nat.and_lt_two_pow _ (hp b hb)), Nat.mul_comm, ofBs_mul]
    exact ofBs_congr (fun b _ => by rw [nzv_and_pow]; ring)
  have hy : ∀ b < 64, (fun b => (w.testBit (63 - b)).toNat * F64) b < 2 ^ 64 := by
    intro b _; show (w.testBit (63 - b)).toNat * F64 < 2 ^ 64
    cases w.testBit (63 - b) <;> decide
  rw [h2, shr_eq, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by norm_num), mul_eq, ofBs_mul,
    testBit_ofB hy]
  have hm : i % 64 < 64 := Nat.mod_lt _ (by norm_num)
  cases hb : w.testBit (63 - i / 64) <;> simp [testBit_F64, hm]

/-- an element and its two tables -/
def GoodE (e : ℕ × ℕ × ℕ) : Prop :=
  e.1 < 2 ^ 64 ∧ (∀ i, e.2.1.testBit i = (decide (i < 4096) && e.1.testBit (63 - i / 64))) ∧
    (∀ i, e.2.2.testBit i = (decide (i < 4096) && e.1.testBit (i % 64)))

theorem good_mkD {w : ℕ} (hw : w < 2 ^ 64) : GoodE (mkD w) :=
  ⟨hw, testBit_rowT hw, fun i => testBit_csp hw i⟩

theorem good_eOp {a d : ℕ × ℕ × ℕ} (ha : GoodE a) (hd : GoodE d) (c : Bool) : GoodE (eOp c a d) := by
  cases c
  · refine ⟨Nat.and_lt_two_pow _ hd.1, fun i => ?_, fun i => ?_⟩
    · show (a.2.1 &&& d.2.1).testBit i = ((decide (i < 4096)) && (a.1 &&& d.1).testBit (63 - i / 64))
      rw [Nat.testBit_land, Nat.testBit_land, ha.2.1, hd.2.1]; cases decide (i < 4096) <;> simp
    · show (a.2.2 &&& d.2.2).testBit i = ((decide (i < 4096)) && (a.1 &&& d.1).testBit (i % 64))
      rw [Nat.testBit_land, Nat.testBit_land, ha.2.2, hd.2.2]; cases decide (i < 4096) <;> simp
  · refine ⟨Nat.or_lt_two_pow ha.1 hd.1, fun i => ?_, fun i => ?_⟩
    · show (a.2.1 ||| d.2.1).testBit i = ((decide (i < 4096)) && (a.1 ||| d.1).testBit (63 - i / 64))
      rw [Nat.testBit_lor, Nat.testBit_lor, ha.2.1, hd.2.1]; cases decide (i < 4096) <;> simp
    · show (a.2.2 ||| d.2.2).testBit i = ((decide (i < 4096)) && (a.1 ||| d.1).testBit (i % 64))
      rw [Nat.testBit_lor, Nat.testBit_lor, ha.2.2, hd.2.2]; cases decide (i < 4096) <;> simp

theorem good_eNot {a : ℕ × ℕ × ℕ} (ha : GoodE a) : GoodE (eNot a) := by
  have hF : F64 < 2 ^ 64 := by rw [F64_eq]; omega
  refine ⟨Nat.xor_lt_two_pow hF ha.1, fun i => ?_, fun i => ?_⟩
  · show (F4K ^^^ a.2.1).testBit i = ((decide (i < 4096)) && (F64 ^^^ a.1).testBit (63 - i / 64))
    rw [Nat.testBit_xor, Nat.testBit_xor, testBit_F4K, ha.2.1, testBit_F64]
    have : 63 - i / 64 < 64 := by omega
    cases decide (i < 4096) <;> simp [this]
  · show (F4K ^^^ a.2.2).testBit i = ((decide (i < 4096)) && (F64 ^^^ a.1).testBit (i % 64))
    rw [Nat.testBit_xor, Nat.testBit_xor, testBit_F4K, ha.2.2, testBit_F64]
    have : i % 64 < 64 := Nat.mod_lt _ (by norm_num)
    cases decide (i < 4096) <;> simp [this]

theorem testBit_dM {e : ℕ × ℕ × ℕ} (he : GoodE e) (i : ℕ) :
    (dM e).testBit i = (decide (i < 4096) && (e.1.testBit (63 - i / 64) != e.1.testBit (i % 64))) := by
  show (e.2.1 ^^^ e.2.2).testBit i = _
  rw [Nat.testBit_xor, he.2.1, he.2.2]; cases decide (i < 4096) <;> simp

theorem testBit_geM {e : ℕ × ℕ × ℕ} (he : GoodE e) (i : ℕ) :
    (geM e).testBit i = (decide (i < 4096) && (!e.1.testBit (i % 64) || e.1.testBit (63 - i / 64))) := by
  show (e.2.1 ||| (F4K ^^^ e.2.2)).testBit i = _
  rw [Nat.testBit_lor, Nat.testBit_xor, he.2.1, he.2.2, testBit_F4K]
  cases decide (i < 4096) <;> cases e.1.testBit (63 - i / 64) <;> cases e.1.testBit (i % 64) <;> rfl

theorem tabs_cons (e : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) :
    tabs (e :: l) = (Nat.lor (tabs l).1 (dM e), Nat.land (tabs l).2 (geM e)) := rfl

theorem tabs_spec : ∀ (l : List (ℕ × ℕ × ℕ)), (∀ e ∈ l, GoodE e) → ∀ i,
    (tabs l).1.testBit i = (decide (i < 4096) && l.any (fun e => e.1.testBit (63 - i / 64) != e.1.testBit (i % 64))) ∧
    (tabs l).2.testBit i = (decide (i < 4096) && l.all (fun e => !e.1.testBit (i % 64) || e.1.testBit (63 - i / 64)))
  | [], _, i => by
    refine ⟨by simp [tabs], ?_⟩
    show F4K.testBit i = _
    rw [testBit_F4K]; simp
  | e :: l, hl, i => by
    have ih := tabs_spec l (fun x hx => hl x (List.mem_cons_of_mem _ hx)) i
    have he := hl e (List.mem_cons_self)
    rw [tabs_cons]
    refine ⟨?_, ?_⟩
    · show ((tabs l).1 ||| dM e).testBit i = _
      rw [Nat.testBit_lor, ih.1, testBit_dM he, List.any_cons]
      cases decide (i < 4096) <;> simp [Bool.or_comm]
    · show ((tabs l).2 &&& geM e).testBit i = _
      rw [Nat.testBit_land, ih.2, testBit_geM he, List.all_cons]
      cases decide (i < 4096) <;> simp [Bool.and_comm]

theorem tabs2_lt {l : List (ℕ × ℕ × ℕ)} (hl : ∀ e ∈ l, GoodE e) : (tabs l).2 < 2 ^ 4096 :=
  lt_of_bits (fun i hi => by
    rw [(tabs_spec l hl i).2, Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1)

theorem idx_div (p q : ℕ) (hp : p < 64) (hq : q < 64) : (64 * (63 - p) + q) / 64 = 63 - p := by omega
theorem idx_mod (p q : ℕ) (hq : q < 64) : (64 * (63 - p) + q) % 64 = q := by omega
theorem idx_lt (p q : ℕ) (hq : q < 64) : 64 * (63 - p) + q < 4096 := by omega

/-- the members as a set -/
def setOf (l : List (ℕ × ℕ × ℕ)) : Finset ℕ := (l.map Prod.fst).toFinset

theorem mem_setOf {l : List (ℕ × ℕ × ℕ)} {w : ℕ} : w ∈ setOf l ↔ ∃ e ∈ l, e.1 = w := by
  simp [setOf]

theorem leB_iff {l : List (ℕ × ℕ × ℕ)} (p q : Fin 64) :
    leB evW (setOf l) p q ↔ ∀ e ∈ l, e.1.testBit p.val = true → e.1.testBit q.val = true := by
  constructor
  · intro h e he; exact h e.1 (mem_setOf.mpr ⟨e, he, rfl⟩)
  · intro h w hw; obtain ⟨e, he, rfl⟩ := mem_setOf.mp hw; exact h e he

theorem upS_spec {l : List (ℕ × ℕ × ℕ)} (hl : ∀ e ∈ l, GoodE e) {X : ℕ} (hX : X < 2 ^ 64) (r : ℕ) :
    (upS (tabs l).2 X).testBit r = true ↔
      r < 64 ∧ ∃ q < 64, X.testBit q = true ∧ ∀ e ∈ l, e.1.testBit q = true → e.1.testBit r = true := by
  have hlt : Nat.land (csp X) (tabs l).2 < 2 ^ 4096 := lt_of_le_of_lt Nat.and_le_left (csp_lt hX)
  unfold upS
  rw [testBit_gnz hlt]
  constructor
  · rintro ⟨hr, q, hq, h⟩
    rw [land_eq, Nat.testBit_land, testBit_csp hX, (tabs_spec l hl _).2, idx_mod _ _ hq, idx_div _ _ hr hq,
      show 63 - (63 - r) = r by omega] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    refine ⟨hr, q, hq, h.1.2, fun e he hqe => ?_⟩
    rcases h.2.2 e he with h' | h'
    · rw [h'] at hqe; cases hqe
    · exact h'
  · rintro ⟨hr, q, hq, hX', h⟩
    refine ⟨hr, q, hq, ?_⟩
    rw [land_eq, Nat.testBit_land, testBit_csp hX, (tabs_spec l hl _).2, idx_mod _ _ hq, idx_div _ _ hr hq,
      show 63 - (63 - r) = r by omega]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨idx_lt _ _ hq, hX'⟩, idx_lt _ _ hq, fun e he => ?_⟩
    cases hqe : e.1.testBit q
    · exact Or.inl rfl
    · exact Or.inr (h e he hqe)

theorem bit_lt {X : ℕ} (hX : X < 2 ^ 64) {r : ℕ} (h : X.testBit r = true) : r < 64 := by
  by_contra hr
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hX (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  cases h

theorem TZ_lt : TZ < 2 ^ 64 := Nat.xor_lt_two_pow (by rw [F64_eq]; omega) hTT

theorem testBit_TZ {r : ℕ} (hr : r < 64) : TZ.testBit r = !TT.testBit r := by
  show (F64 ^^^ TT).testBit r = _
  rw [Nat.testBit_xor, testBit_F64]; simp [hr]

/-- every set bit of `X` is the end of a chain with `m` drops -/
def DRb (l : List (ℕ × ℕ × ℕ)) (m X : ℕ) : Prop :=
  ∀ r, X.testBit r = true → ∃ h : r < 64, dr evW (evW TT) (setOf l) m ⟨r, h⟩

theorem DRb_Q1 {l : List (ℕ × ℕ × ℕ)} (hl : ∀ e ∈ l, GoodE e) :
    DRb l 1 (Nat.land (upS (tabs l).2 TT) TZ) := by
  intro r hr
  rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at hr
  obtain ⟨hr64, q, hq, hTq, hle⟩ := (upS_spec hl hTT r).mp hr.1
  refine ⟨hr64, ⟨⟨q, hq⟩, ⟨r, hr64⟩, trivial, hTq, (leB_iff _ _).mpr hle, ?_, fun _ _ h => h⟩⟩
  have := hr.2; rw [testBit_TZ hr64] at this
  show TT.testBit r = false
  cases h : TT.testBit r
  · rfl
  · rw [h] at this; cases this

theorem stepQ_lt {GE X : ℕ} : stepQ GE X < 2 ^ 64 := Nat.and_lt_two_pow _ TZ_lt

theorem DRb_step {l : List (ℕ × ℕ × ℕ)} (hl : ∀ e ∈ l, GoodE e) {m X : ℕ} (hX : X < 2 ^ 64)
    (h : DRb l m X) : DRb l (m + 1) (stepQ (tabs l).2 X) := by
  intro r hr
  unfold stepQ at hr
  rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at hr
  have hY : Nat.land (upS (tabs l).2 X) TT < 2 ^ 64 := Nat.and_lt_two_pow _ hTT
  obtain ⟨hr64, x, hx, hYx, hxr⟩ := (upS_spec hl hY r).mp hr.1
  rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at hYx
  obtain ⟨-, q, hq, hXq, hqx⟩ := (upS_spec hl hX x).mp hYx.1
  obtain ⟨_, hdq⟩ := h q hXq
  refine ⟨hr64, ⟨⟨x, hx⟩, ⟨r, hr64⟩, dr_up m hdq ((leB_iff _ _).mpr hqx), hYx.2, (leB_iff _ _).mpr hxr, ?_,
    fun _ _ h => h⟩⟩
  have := hr.2; rw [testBit_TZ hr64] at this
  show TT.testBit r = false
  cases h : TT.testBit r
  · rfl
  · rw [h] at this; cases this

theorem DRb_nz {l : List (ℕ × ℕ × ℕ)} {m X : ℕ} (h : DRb l m X) (hX : X ≠ 0) :
    ∃ r : Fin 64, dr evW (evW TT) (setOf l) m r := by
  obtain ⟨r, hr⟩ := ne_zero_iff_bit.mp hX
  obtain ⟨h64, hd⟩ := h r hr
  exact ⟨_, hd⟩

theorem needF_le (q1 : ℕ) (s : ℕ → ℕ) (cap n : ℕ) (hn : n ≤ cap) (h1 : q1 ≠ 0 → 1 ≤ n)
    (h2 : 1 ≤ n → s q1 ≠ 0 → 2 ≤ n) (h4 : 2 ≤ n → s (s (s q1)) ≠ 0 → 3 ≤ n) : needF q1 s cap ≤ n := by
  unfold needF
  beta_reduce
  cases hb1 : Nat.beq q1 0
  · have hn1 := h1 (Nat.ne_of_beq_eq_false hb1)
    rw [beqF (show cap ≠ 0 by omega)]
    cases hb2 : Nat.beq (s q1) 0
    · have hn2 := h2 hn1 (Nat.ne_of_beq_eq_false hb2)
      have hc1 : Nat.ble cap 1 = false := by
        cases hb : Nat.ble cap 1
        · rfl
        · have := Nat.le_of_ble_eq_true hb; omega
      rw [hc1]
      cases hb4 : Nat.beq (s (s (s q1))) 0
      · show 3 ≤ n; exact h4 hn2 (Nat.ne_of_beq_eq_false hb4)
      · show 2 ≤ n; exact hn2
    · show 1 ≤ n; exact hn1
  · show 0 ≤ n; exact Nat.zero_le _

theorem needC_le {l : List (ℕ × ℕ × ℕ)} (hl : ∀ e ∈ l, GoodE e) {n cap : ℕ} (hn : n ≤ cap)
    (hdr : ∀ r, ¬ dr evW (evW TT) (setOf l) (2 ^ n) r) : needC (tabs l).2 cap ≤ n := by
  have hQ1 := DRb_Q1 hl
  have hQ1lt : Nat.land (upS (tabs l).2 TT) TZ < 2 ^ 64 := Nat.and_lt_two_pow _ TZ_lt
  have hQ2 := DRb_step hl hQ1lt hQ1
  have hQ3 := DRb_step hl stepQ_lt hQ2
  have hQ4 := DRb_step hl stepQ_lt hQ3
  unfold needC
  refine needF_le _ _ _ _ hn ?_ ?_ ?_
  · intro hne
    obtain ⟨r, hr⟩ := DRb_nz hQ1 hne
    by_contra h
    have : n = 0 := by omega
    subst this; exact hdr r hr
  · intro hn1 hne
    obtain ⟨r, hr⟩ := DRb_nz hQ2 hne
    by_contra h
    have : n = 1 := by omega
    subst this; exact hdr r hr
  · intro hn2 hne
    obtain ⟨r, hr⟩ := DRb_nz hQ4 hne
    by_contra h
    have : n = 2 := by omega
    subst this; exact hdr r hr

end Sem

section Clq
/-! Soundness of the clique test. -/

theorem andB_eq (x y : Bool) : andB x y = (x && y) := by cases x <;> rfl
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
theorem lenL_eq {α : Type} (l : List α) : lenL l = l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => show Nat.succ (lenL _) = _; rw [ih]; rfl

theorem oneTwo_cons (e : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) : oneTwo (e :: l) =
    (Nat.lor (oneTwo l).1 (dM e), Nat.lor (oneTwo l).2 (Nat.land (oneTwo l).1 (dM e))) := rfl

theorem one_spec : ∀ (l : List (ℕ × ℕ × ℕ)) (i : ℕ),
    (oneTwo l).1.testBit i = true ↔ ∃ e ∈ l, (dM e).testBit i = true
  | [], i => by simp [oneTwo]
  | e :: l, i => by
    rw [oneTwo_cons]
    show ((oneTwo l).1 ||| dM e).testBit i = true ↔ _
    rw [Nat.testBit_lor, Bool.or_eq_true, one_spec l i]
    constructor
    · rintro (⟨x, hx, h⟩ | h)
      · exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
      · exact ⟨e, List.mem_cons_self, h⟩
    · rintro ⟨x, hx, h⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inr h
      · exact Or.inl ⟨x, hx', h⟩

theorem two_spec : ∀ (l : List (ℕ × ℕ × ℕ)) (i : ℕ), (oneTwo l).2.testBit i = false →
    ∀ e1 ∈ l, ∀ e2 ∈ l, (dM e1).testBit i = true → (dM e2).testBit i = true → e1 = e2
  | [], i, _ => by simp
  | e :: l, i, h => by
    rw [oneTwo_cons] at h
    change ((oneTwo l).2 ||| ((oneTwo l).1 &&& dM e)).testBit i = false at h
    rw [Nat.testBit_lor, Bool.or_eq_false_iff, Nat.testBit_land] at h
    obtain ⟨h2, h1⟩ := h
    have ih := two_spec l i h2
    intro e1 he1 e2 he2 hd1 hd2
    rcases List.mem_cons.mp he1 with r1 | he1'
    · rcases List.mem_cons.mp he2 with r2 | he2'
      · rw [r1, r2]
      · have : (oneTwo l).1.testBit i = true := (one_spec l i).mpr ⟨e2, he2', hd2⟩
        rw [r1] at hd1; rw [this, hd1] at h1; cases h1
    · rcases List.mem_cons.mp he2 with r2 | he2'
      · have : (oneTwo l).1.testBit i = true := (one_spec l i).mpr ⟨e1, he1', hd1⟩
        rw [r2] at hd2; rw [this, hd2] at h1; cases h1
      · exact ih e1 he1' e2 he2' hd1 hd2

theorem zsOf_eq (X1 : ℕ) : ∀ (l : List (ℕ × ℕ × ℕ)) (acc : List (ℕ × ℕ)),
    zsOf X1 l acc = (l.map (fun e => (gnz (Nat.land X1 (dM e)), e.1))).reverse ++ acc
  | [], acc => rfl
  | e :: l, acc => by
    show zsOf X1 l ((gnz (Nat.land X1 (dM e)), e.1) :: acc) = _
    rw [zsOf_eq X1 l]; simp

theorem dM_lt {e : ℕ × ℕ × ℕ} (he : GoodE e) : dM e < 2 ^ 4096 :=
  lt_of_bits (fun i hi => by
    rw [testBit_dM he, Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1)

theorem good_TE : GoodE TE := good_mkD hTT

theorem zs_zpt {l : List (ℕ × ℕ × ℕ)} (hl : ∀ e ∈ l, GoodE e) {e : ℕ × ℕ × ℕ} (he : e ∈ l) {p : ℕ}
    (hp : (gnz (Nat.land (Nat.land TDm (Nat.xor F4K (oneTwo l).2)) (dM e))).testBit p = true) :
    ∃ h : p < 64, zpt evW (evW TT) (setOf l) e.1 ⟨p, h⟩ := by
  have hge := hl e he
  have hlt : Nat.land (Nat.land TDm (Nat.xor F4K (oneTwo l).2)) (dM e) < 2 ^ 4096 :=
    Nat.and_lt_two_pow _ (dM_lt hge)
  obtain ⟨hp64, q, hq, hbit⟩ := (testBit_gnz hlt p).mp hp
  refine ⟨hp64, ⟨q, hq⟩, ?_⟩
  set j := 64 * (63 - p) + q with hj
  have hj1 : 63 - j / 64 = p := by rw [hj, idx_div _ _ hp64 hq]; omega
  have hj2 : j % 64 = q := idx_mod _ _ hq
  have hj3 : j < 4096 := idx_lt _ _ hq
  simp only [land_eq, xor_eq, Nat.testBit_land, Nat.testBit_xor, Bool.and_eq_true] at hbit
  obtain ⟨⟨hT, hTwo⟩, hd⟩ := hbit
  have hT' := hT
  rw [show TDm = dM TE from rfl, testBit_dM good_TE, hj1, hj2] at hT'
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hT'
  have hd' := hd
  rw [testBit_dM hge, hj1, hj2] at hd'
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hd'
  have hTwo' : (oneTwo l).2.testBit j = false := by
    rw [testBit_F4K] at hTwo; simp [hj3] at hTwo; exact hTwo
  refine ⟨hT'.2, hd'.2, ?_⟩
  intro v hv hve
  obtain ⟨e', he', rfl⟩ := mem_setOf.mp hv
  show e'.1.testBit p = e'.1.testBit q
  cases hd2 : (dM e').testBit j
  · rw [testBit_dM (hl e' he'), hj1, hj2] at hd2
    simp only [hj3, decide_true, Bool.true_and, bne_eq_false_iff_eq] at hd2
    exact hd2
  · exact absurd (congrArg Prod.fst (two_spec l j hTwo' e' he' e he hd2 hd)) hve

theorem ncst_spec {Z W : ℕ} (h : ncst Z W = true) :
    ∃ x y, Z.testBit x = true ∧ W.testBit x = true ∧ Z.testBit y = true ∧ W.testBit y = false := by
  unfold ncst at h
  beta_reduce at h
  rw [andB_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : Nat.beq (Nat.land Z W) 0 = false := by
    cases hb : Nat.beq (Nat.land Z W) 0
    · rfl
    · rw [hb] at h1; exact absurd h1 (by decide)
  have h2' : Nat.beq (Nat.land Z W) Z = false := by
    cases hb : Nat.beq (Nat.land Z W) Z
    · rfl
    · rw [hb] at h2; exact absurd h2 (by decide)
  have hne0 : Nat.land Z W ≠ 0 := Nat.ne_of_beq_eq_false h1'
  have hneZ : Nat.land Z W ≠ Z := Nat.ne_of_beq_eq_false h2'
  obtain ⟨x, hx⟩ := ne_zero_iff_bit.mp hne0
  rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at hx
  have : ∃ y, (Nat.land Z W).testBit y ≠ Z.testBit y := by
    by_contra hc; push_neg at hc; exact hneZ (Nat.eq_of_testBit_eq hc)
  obtain ⟨y, hy⟩ := this
  rw [land_eq, Nat.testBit_land] at hy
  refine ⟨x, y, hx.1, hx.2, ?_, ?_⟩
  · cases hz : Z.testBit y
    · rw [hz] at hy; simp at hy
    · rfl
  · cases hz : Z.testBit y <;> cases hw : W.testBit y <;> simp_all

/-- a candidate clique member: its unique-separation points and its behaviour -/
def VP (l : List (ℕ × ℕ × ℕ)) (v : ℕ × ℕ) : Prop :=
  v.1 < 2 ^ 64 ∧ v.2 ∈ setOf l ∧ ∀ x (h : x < 64), v.1.testBit x = true → zpt evW (evW TT) (setOf l) v.2 ⟨x, h⟩

theorem midZ_sound {l : List (ℕ × ℕ × ℕ)} {v : ℕ × ℕ} (hv : VP l v) (h : midZ v = true) :
    mid evW (evW TT) (setOf l) v.2 := by
  unfold midZ at h
  rw [orB_eq, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, hx, hwx, hy, hwy⟩ := ncst_spec h
    rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at hx hy
    have hx64 := bit_lt hv.1 hx.1
    have hy64 := bit_lt hv.1 hy.1
    refine ⟨⟨x, hx64⟩, ⟨y, hy64⟩, hv.2.2 x hx64 hx.1, hv.2.2 y hy64 hy.1, ?_, ?_⟩
    · show TT.testBit x = TT.testBit y; rw [hx.2, hy.2]
    · show v.2.testBit x ≠ v.2.testBit y; rw [hwx, hwy]; simp
  · obtain ⟨x, y, hx, hwx, hy, hwy⟩ := ncst_spec h
    rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at hx hy
    have hx64 := bit_lt hv.1 hx.1
    have hy64 := bit_lt hv.1 hy.1
    refine ⟨⟨x, hx64⟩, ⟨y, hy64⟩, hv.2.2 x hx64 hx.1, hv.2.2 y hy64 hy.1, ?_, ?_⟩
    · show TT.testBit x = TT.testBit y
      have h1 := hx.2; have h2 := hy.2
      rw [testBit_TZ hx64] at h1; rw [testBit_TZ hy64] at h2
      cases h3 : TT.testBit x <;> cases h4 : TT.testBit y <;> simp_all
    · show v.2.testBit x ≠ v.2.testBit y; rw [hwx, hwy]; simp

theorem adjZ_sound {l : List (ℕ × ℕ × ℕ)} {u v : ℕ × ℕ} (hu : VP l u) (hv : VP l v) (hne : u.2 ≠ v.2)
    (h : adjZ u v = true) :
    edge evW (evW TT) (setOf l) u.2 v.2 ∧ edge evW (evW TT) (setOf l) v.2 u.2 := by
  unfold adjZ at h
  rw [orB_eq, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, hx, hwx, hy, hwy⟩ := ncst_spec h
    rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at hx hy
    have hx64 := bit_lt hu.1 hx.1
    have hy64 := bit_lt hu.1 hy.1
    have hd : evW u.2 ⟨x, hx64⟩ ≠ evW u.2 ⟨y, hy64⟩ := by
      show u.2.testBit x ≠ u.2.testBit y; rw [hwx, hwy]; simp
    exact ⟨⟨hne, ⟨x, hx64⟩, ⟨y, hy64⟩, hu.2.2 x hx64 hx.1, hv.2.2 x hx64 hx.2, hu.2.2 y hy64 hy.1,
        hv.2.2 y hy64 hy.2, Or.inl hd⟩,
      ⟨fun e => hne e.symm, ⟨x, hx64⟩, ⟨y, hy64⟩, hv.2.2 x hx64 hx.2, hu.2.2 x hx64 hx.1, hv.2.2 y hy64 hy.2,
        hu.2.2 y hy64 hy.1, Or.inr hd⟩⟩
  · obtain ⟨x, y, hx, hwx, hy, hwy⟩ := ncst_spec h
    rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at hx hy
    have hx64 := bit_lt hu.1 hx.1
    have hy64 := bit_lt hu.1 hy.1
    have hd : evW v.2 ⟨x, hx64⟩ ≠ evW v.2 ⟨y, hy64⟩ := by
      show v.2.testBit x ≠ v.2.testBit y; rw [hwx, hwy]; simp
    exact ⟨⟨hne, ⟨x, hx64⟩, ⟨y, hy64⟩, hu.2.2 x hx64 hx.1, hv.2.2 x hx64 hx.2, hu.2.2 y hy64 hy.1,
        hv.2.2 y hy64 hy.2, Or.inr hd⟩,
      ⟨fun e => hne e.symm, ⟨x, hx64⟩, ⟨y, hy64⟩, hv.2.2 x hx64 hx.2, hu.2.2 x hx64 hx.1, hv.2.2 y hy64 hy.2,
        hu.2.2 y hy64 hy.1, Or.inl hd⟩⟩

/-- a clique given as a list -/
def Cl (l : List (ℕ × ℕ × ℕ)) (D : List (ℕ × ℕ)) (β : Bool) : Prop :=
  (∀ v ∈ D, VP l v) ∧ (D.map Prod.snd).Nodup ∧
  (∀ u ∈ D, ∀ v ∈ D, u.2 ≠ v.2 → edge evW (evW TT) (setOf l) u.2 v.2) ∧
  (β = true → ∀ v ∈ D, mid evW (evW TT) (setOf l) v.2)

theorem allAdj_spec {v : ℕ × ℕ} : ∀ {C : List (ℕ × ℕ)}, allAdj v C = true → ∀ u ∈ C, adjZ v u = true
  | [], _ => by simp
  | w :: C, h => by
    change andB (adjZ v w) (allAdj v C) = true at h
    rw [andB_eq, Bool.and_eq_true] at h
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact h.1
    · exact allAdj_spec h.2 u hu'

theorem ext_sound (l : List (ℕ × ℕ × ℕ)) (m : ℕ) : ∀ (vs C : List (ℕ × ℕ)) (c : ℕ) (β : Bool),
    ext m vs C c β = true → c = C.length → Cl l C β → (∀ v ∈ vs, VP l v) →
    ((C ++ vs).map Prod.snd).Nodup → ∃ D β', Cl l D β' ∧ m ≤ D.length + β'.toNat
  | [], C, c, β, h, hc, hC, _, _ => by
    refine ⟨C, β, hC, ?_⟩
    have h' : Nat.ble m (c + Bool.rec 0 1 β) = true := h
    have := Nat.le_of_ble_eq_true h'
    subst hc; cases β <;> simpa using this
  | v :: rest, C, c, β, h, hc, hC, hvs, hnd => by
    change Bool.rec (orB (ext m rest C c β) (andB (allAdj v C) (ext m rest (v :: C) (c + 1)
      (andB β (midZ v))))) false (Nat.blt (c + 2 + lenL rest) m) = true at h
    cases hb : Nat.blt (c + 2 + lenL rest) m
    · rw [hb] at h
      change orB (ext m rest C c β) (andB (allAdj v C) (ext m rest (v :: C) (c + 1) (andB β (midZ v)))) = true at h
      rw [orB_eq, Bool.or_eq_true, andB_eq, Bool.and_eq_true] at h
      have hvs' : ∀ w ∈ rest, VP l w := fun w hw => hvs w (List.mem_cons_of_mem _ hw)
      have hperm : List.Perm (((v :: C) ++ rest).map Prod.snd) ((C ++ v :: rest).map Prod.snd) :=
        List.Perm.map _ (List.perm_middle).symm
      have hnd2 : (((v :: C) ++ rest).map Prod.snd).Nodup := hperm.nodup_iff.mpr hnd
      rcases h with h | ⟨hadj, h⟩
      · refine ext_sound l m rest C c β h hc hC hvs' ?_
        refine hnd.sublist (List.Sublist.map _ ?_)
        exact List.Sublist.append_left (List.sublist_cons_self v rest) C
      · have hv := hvs v List.mem_cons_self
        have hnd3 : ((v :: C).map Prod.snd).Nodup := by
          rw [List.map_append] at hnd2; exact (List.nodup_append.mp hnd2).1
        have hvC : ∀ u ∈ C, v.2 ≠ u.2 := by
          intro u hu he
          rw [List.map_cons, List.nodup_cons] at hnd3
          exact hnd3.1 (he ▸ List.mem_map_of_mem hu)
        refine ext_sound l m rest (v :: C) (c + 1) (andB β (midZ v)) h (by rw [hc]; rfl) ⟨?_, hnd3, ?_, ?_⟩
          hvs' hnd2
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
          · exact hv
          · exact hC.1 w hw'
        · intro u hu w hw hne
          rcases List.mem_cons.mp hu with rfl | hu'
          · rcases List.mem_cons.mp hw with rfl | hw'
            · exact absurd rfl hne
            · exact (adjZ_sound hv (hC.1 w hw') hne (allAdj_spec hadj w hw')).1
          · rcases List.mem_cons.mp hw with rfl | hw'
            · exact (adjZ_sound hv (hC.1 u hu') (hvC u hu') (allAdj_spec hadj u hu')).2
            · exact hC.2.2.1 u hu' w hw' hne
        · intro hβ w hw
          rw [andB_eq, Bool.and_eq_true] at hβ
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact midZ_sound hv hβ.2
          · exact hC.2.2.2 hβ.1 w hw'
    · rw [hb] at h; cases h

theorem anyMid_sound : ∀ {vs : List (ℕ × ℕ)}, anyMid vs = true → ∃ v ∈ vs, midZ v = true
  | [], h => by cases h
  | v :: vs, h => by
    change orB (midZ v) (anyMid vs) = true at h
    rw [orB_eq, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨v, List.mem_cons_self, h⟩
    · obtain ⟨w, hw, h'⟩ := anyMid_sound h; exact ⟨w, List.mem_cons_of_mem _ hw, h'⟩

theorem inner_sound {v : ℕ × ℕ} : ∀ {rest : List (ℕ × ℕ)},
    List.rec (motive := fun _ => Bool) false (fun u _ ih2 => orB (adjZ v u) ih2) rest = true →
    ∃ u ∈ rest, adjZ v u = true
  | [], h => by cases h
  | u :: rest, h => by
    change orB (adjZ v u) _ = true at h
    rw [orB_eq, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨u, List.mem_cons_self, h⟩
    · obtain ⟨w, hw, h'⟩ := inner_sound h; exact ⟨w, List.mem_cons_of_mem _ hw, h'⟩

theorem anyEdge_sound : ∀ {vs : List (ℕ × ℕ)}, anyEdge vs = true → (vs.map Prod.snd).Nodup →
    ∃ v ∈ vs, ∃ u ∈ vs, v.2 ≠ u.2 ∧ adjZ v u = true
  | [], h, _ => by cases h
  | v :: rest, h, hn => by
    change orB (List.rec (motive := fun _ => Bool) false (fun u _ ih2 => orB (adjZ v u) ih2) rest)
      (anyEdge rest) = true at h
    rw [orB_eq, Bool.or_eq_true] at h
    rw [List.map_cons, List.nodup_cons] at hn
    rcases h with h | h
    · obtain ⟨u, hu, h'⟩ := inner_sound h
      refine ⟨v, List.mem_cons_self, u, List.mem_cons_of_mem _ hu, fun e => hn.1 ?_, h'⟩
      rw [e]; exact List.mem_map_of_mem hu
    · obtain ⟨a, ha, b, hb, hab, h'⟩ := anyEdge_sound h hn.2
      exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hab, h'⟩

theorem cl_clq {l : List (ℕ × ℕ × ℕ)} {D : List (ℕ × ℕ)} {β : Bool} (h : Cl l D β) :
    clq evW (evW TT) (setOf l) (D.map Prod.snd).toFinset β ∧ (D.map Prod.snd).toFinset.card = D.length := by
  refine ⟨⟨?_, ?_, ?_⟩, by rw [List.toFinset_card_of_nodup h.2.1, List.length_map]⟩
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    exact (h.1 v hv).2.1
  · intro i hi j hj hij
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    exact h.2.2.1 u hu v hv hij
  · intro hb i hi
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact h.2.2.2 hb v hv

theorem clqSub_sound {l s : List (ℕ × ℕ × ℕ)} (hl : ∀ e ∈ l, GoodE e) (hsl : ∀ e ∈ s, e ∈ l)
    (hn : (s.map Prod.fst).Nodup) {m : ℕ}
    (h : clqSub l s m = true) : ∃ C β, clq evW (evW TT) (setOf l) C β ∧ m ≤ C.card + β.toNat := by
  unfold clqSub clqSubO at h
  rw [zsOf_eq, List.append_nil] at h
  set vs := (s.map (fun e => (gnz (Nat.land (Nat.land TDm (Nat.xor F4K (oneTwo l).2)) (dM e)), e.1))).reverse
    with hvs
  have hVP : ∀ v ∈ vs, VP l v := by
    intro v hv
    rw [hvs, List.mem_reverse, List.mem_map] at hv
    obtain ⟨e, he', rfl⟩ := hv
    have he := hsl e he'
    have hlt : Nat.land (Nat.land TDm (Nat.xor F4K (oneTwo l).2)) (dM e) < 2 ^ 4096 :=
      Nat.and_lt_two_pow _ (dM_lt (hl e he))
    refine ⟨gnz_lt _ hlt, mem_setOf.mpr ⟨e, he, rfl⟩, fun x hx hb => ?_⟩
    obtain ⟨_, hz⟩ := zs_zpt hl he hb
    exact hz
  have hnd : (vs.map Prod.snd).Nodup := by
    rw [hvs, List.map_reverse, List.map_map, List.nodup_reverse]
    exact hn
  have hfin : ∀ D β, Cl l D β → m ≤ D.length + β.toNat → ∃ C β, clq evW (evW TT) (setOf l) C β ∧ m ≤ C.card + β.toNat :=
    fun D β hD hm => ⟨_, β, (cl_clq hD).1, by rw [(cl_clq hD).2]; exact hm⟩
  cases hb : Nat.ble m 2
  · rw [hb] at h
    obtain ⟨D, β', hD, hm⟩ := ext_sound l m vs [] 0 true h rfl ⟨by simp, by simp, by simp, by simp⟩ hVP
      (by simpa using hnd)
    exact hfin D β' hD hm
  · rw [hb] at h
    change orB (anyMid vs) (anyEdge vs) = true at h
    rw [orB_eq, Bool.or_eq_true] at h
    have hm2 := Nat.le_of_ble_eq_true hb
    rcases h with h | h
    · obtain ⟨v, hv, hmid⟩ := anyMid_sound h
      refine hfin [v] true ⟨by simpa using hVP v hv, by simp, ?_, ?_⟩ (by simp; omega)
      · intro u hu w hw hne; simp at hu hw; subst hu; subst hw; exact absurd rfl hne
      · intro _ w hw; simp at hw; subst hw; exact midZ_sound (hVP _ hv) hmid
    · obtain ⟨v, hv, u, hu, hne, hadj⟩ := anyEdge_sound h hnd
      have he := adjZ_sound (hVP v hv) (hVP u hu) hne hadj
      refine hfin [v, u] false ⟨?_, ?_, ?_, by simp⟩ (by simp; omega)
      · intro w hw; simp at hw; rcases hw with rfl | rfl
        · exact hVP _ hv
        · exact hVP _ hu
      · simp [hne]
      · intro a ha b hb hab; simp at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact he.1
        · exact he.2
        · exact absurd rfl hab

theorem clqKill_sound {l : List (ℕ × ℕ × ℕ)} (hl : ∀ e ∈ l, GoodE e) (hn : (l.map Prod.fst).Nodup) {m : ℕ}
    (h : clqKill l m = true) : ∃ C β, clq evW (evW TT) (setOf l) C β ∧ m ≤ C.card + β.toNat :=
  clqSub_sound hl (fun _ he => he) hn h

theorem filtL_sublist (p : ℕ × ℕ × ℕ → Bool) : ∀ l : List (ℕ × ℕ × ℕ), (filtL p l).Sublist l
  | [] => List.Sublist.slnil
  | x :: l => by
    show (Bool.rec (filtL p l) (x :: filtL p l) (p x) : List (ℕ × ℕ × ℕ)).Sublist (x :: l)
    cases p x
    · exact (filtL_sublist p l).cons x
    · exact (filtL_sublist p l).cons₂ x

theorem pickM_sublist : ∀ (l : List (ℕ × ℕ × ℕ)) (W : List ℕ), (pickM l W).Sublist l
  | [], _ => List.Sublist.slnil
  | x :: xs, W => by
    show (List.rec (motive := fun _ => List (ℕ × ℕ × ℕ)) []
      (fun w W3 _ => Bool.rec (pickM xs (dropLt x.1 W)) (x :: pickM xs W3) (Nat.beq w x.1)) (dropLt x.1 W)).Sublist (x :: xs)
    generalize dropLt x.1 W = W2
    cases W2 with
    | nil => exact List.nil_sublist _
    | cons w W3 =>
      show (Bool.rec (motive := fun _ => List (ℕ × ℕ × ℕ)) (pickM xs (w :: W3)) (x :: pickM xs W3) (Nat.beq w x.1)).Sublist (x :: xs)
      cases Nat.beq w x.1
      · exact (pickM_sublist xs _).cons x
      · exact (pickM_sublist xs W3).cons₂ x

theorem menuE_sound {l : List (ℕ × ℕ × ℕ)} (hl : ∀ e ∈ l, GoodE e) (hn : (l.map Prod.fst).Nodup)
    {S : List (ℕ × ℕ × ℕ)} {zw m : ℕ} : ∀ {M : List ℕ}, menuE M S zw l (oneTwo l) m = true →
    ∃ C β, clq evW (evW TT) (setOf l) C β ∧ m ≤ C.card + β.toNat
  | [], h => by cases h
  | e :: M, h => by
    change orB (clqSub l (pickE e S zw l) m) (menuE M S zw l (oneTwo l) m) = true at h
    rw [orB_eq, Bool.or_eq_true] at h
    rcases h with h | h
    · have hsub : (pickE e S zw l).Sublist l := pickM_sublist l _
      exact clqSub_sound hl (fun _ hx => hsub.subset hx) (hn.sublist (hsub.map _)) h
    · exact menuE_sound hl hn h

theorem clqMenu_sound {l : List (ℕ × ℕ × ℕ)} (hl : ∀ e ∈ l, GoodE e) (hn : (l.map Prod.fst).Nodup)
    {S : List (ℕ × ℕ × ℕ)} {zw m : ℕ} : ∀ {M : List ℕ}, clqMenu M S zw l (oneTwo l) m = true →
    ∃ C β, clq evW (evW TT) (setOf l) C β ∧ m ≤ C.card + β.toNat
  | [], h => clqKill_sound hl hn h
  | e :: M, h => by
    change menuE (e :: M) S zw l (oneTwo l) m = true at h
    exact menuE_sound hl hn h
end Clq

section Keep
theorem minN_eq (a b : ℕ) : minN a b = min a b := by
  unfold minN
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; cases h
    show b = min a b; omega
  · have := Nat.le_of_ble_eq_true h
    show a = min a b; omega

theorem setOf_card {l : List (ℕ × ℕ × ℕ)} (hn : (l.map Prod.fst).Nodup) : (setOf l).card = l.length := by
  unfold setOf; rw [List.toFinset_card_of_nodup hn, List.length_map]

theorem sep_ok {l : List (ℕ × ℕ × ℕ)} (hl : ∀ e ∈ l, GoodE e) (hs : sepAll evW (evW TT) (setOf l)) :
    Nat.beq (Nat.land TDm (tabs l).1) TDm = true := by
  apply beqT; apply Nat.eq_of_testBit_eq; intro i
  rw [land_eq, Nat.testBit_land]
  cases hT : TDm.testBit i
  · rfl
  · have hT' := hT
    rw [show TDm = dM TE from rfl, testBit_dM good_TE] at hT'
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hT'
    obtain ⟨hi, hne⟩ := hT'
    have hp : 63 - i / 64 < 64 := by omega
    have hq : i % 64 < 64 := Nat.mod_lt _ (by norm_num)
    obtain ⟨w, hw, hwne⟩ := hs ⟨63 - i / 64, hp⟩ ⟨i % 64, hq⟩ hne
    obtain ⟨e, he, rfl⟩ := mem_setOf.mp hw
    rw [(tabs_spec l hl i).1]
    simp only [hi, decide_true, Bool.true_and, List.any_eq_true, bne_iff_ne, ne_eq]
    exact ⟨e, he, hwne⟩

theorem keepF_true {k t sz : ℕ} {A : ℕ × ℕ} {nC : ℕ → ℕ} {cK : ℕ → Bool} (h1 : Nat.ble sz (k + 1) = true)
    (h2 : Nat.beq (Nat.land TDm A.1) TDm = true) (h3 : Nat.ble (nC (minN t (k + 1 - sz))) (minN t (k + 1 - sz)) = true)
    (h4 : cK (k + 3 - sz - nC (minN t (k + 1 - sz))) = false) : keepF k t sz A nC cK = true := by
  unfold keepF
  beta_reduce
  rw [h1, h2, h3, h4]
  all_goals rfl

/-- a live candidate passes the filter -/
theorem keep_of_live {M : List ℕ} {S : List (ℕ × ℕ × ℕ)} {zw : ℕ} {k t : ℕ} {l : List (ℕ × ℕ × ℕ)}
    (hg : ∀ e ∈ l, GoodE e) (hn : (l.map Prod.fst).Nodup)
    (hl : live2 TT k t (setOf l)) : keepV M S zw k t l (tabs l) (oneTwo l) = true := by
  obtain ⟨n, hnt, hnk, hdr, hgb⟩ := live2_inv k t (setOf l) hl
  have hcard := setOf_card hn
  have h0 := hgb.2 ∅ true ⟨Finset.empty_subset _, by simp, by simp⟩
  simp only [Finset.card_empty, Bool.toNat_true] at h0
  rw [hcard] at h0
  have hsz : l.length ≤ k + 1 := by omega
  have hcap : n ≤ min t (k + 1 - l.length) := by omega
  have hnd := needC_le hg hcap hdr
  unfold keepV
  refine keepF_true ?_ (sep_ok hg hgb.1) ?_ ?_
  · rw [lenL_eq]; exact Nat.ble_eq_true_of_le hsz
  · rw [lenL_eq, minN_eq]; exact Nat.ble_eq_true_of_le (le_trans hnd hcap)
  · rw [lenL_eq, minN_eq]
    refine Bool.eq_false_iff.mpr (fun hk => ?_)
    obtain ⟨C, β, hC, hm⟩ := clqMenu_sound hg hn hk
    have := hgb.2 C β hC
    rw [hcard] at this
    omega
end Keep

section KidsSem
/-! Every live step from a state shows up among its kept kids. -/

theorem wsOf_eq : ∀ l : List (ℕ × ℕ × ℕ), wsOf l = l.map Prod.fst
  | [] => rfl
  | x :: l => congrArg (List.cons x.1) (wsOf_eq l)

theorem insE_perm (e : ℕ × ℕ × ℕ) : ∀ l : List (ℕ × ℕ × ℕ), (insE e l).Perm (e :: l)
  | [] => List.Perm.refl _
  | x :: xs => by
    show (Bool.rec (motive := fun _ => List (ℕ × ℕ × ℕ)) (x :: insE e xs) (e :: x :: xs)
      (Nat.blt e.1 x.1)).Perm _
    cases Nat.blt e.1 x.1
    · exact ((insE_perm e xs).cons x).trans (List.Perm.swap e x xs)
    · exact List.Perm.refl _

theorem setOf_insE (e : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) : setOf (insE e l) = insert e.1 (setOf l) := by
  unfold setOf
  rw [List.toFinset_eq_of_perm _ _ ((insE_perm e l).map Prod.fst)]
  simp

theorem nodup_insE {e : ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ)} (h : (l.map Prod.fst).Nodup) (he : e.1 ∉ setOf l) :
    ((insE e l).map Prod.fst).Nodup := by
  rw [((insE_perm e l).map Prod.fst).nodup_iff, List.map_cons, List.nodup_cons]
  exact ⟨fun hm => he (List.mem_toFinset.mpr hm), h⟩

theorem good_insE {e : ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ)} (hl : ∀ x ∈ l, GoodE x) (he : GoodE e) :
    ∀ x ∈ insE e l, GoodE x := by
  intro x hx
  rcases List.mem_cons.mp ((insE_perm e l).mem_iff.mp hx) with rfl | h
  · exact he
  · exact hl x h

theorem tabs2_insE {e : ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ)} (he : GoodE e) (hl : ∀ x ∈ l, GoodE x) :
    (tabs (insE e l)).2 = Nat.land (tabs l).2 (geM e) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [(tabs_spec _ (good_insE hl he) i).2, land_eq, Nat.testBit_land, (tabs_spec l hl i).2, testBit_geM he]
  have hp := insE_perm e l
  cases decide (i < 4096)
  · rfl
  · simp only [Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, List.all_eq_true]
    constructor
    · intro h
      exact ⟨fun x hx => h x (hp.mem_iff.mpr (List.mem_cons_of_mem _ hx)), h e (hp.mem_iff.mpr List.mem_cons_self)⟩
    · rintro ⟨h1, h2⟩ x hx
      rcases List.mem_cons.mp (hp.mem_iff.mp hx) with rfl | hx'
      · exact h2
      · exact h1 x hx'

theorem tabs1_insE {e : ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ)} (he : GoodE e) (hl : ∀ x ∈ l, GoodE x) :
    (tabs (insE e l)).1 = Nat.lor (tabs l).1 (dM e) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [(tabs_spec _ (good_insE hl he) i).1, lor_eq, Nat.testBit_lor, (tabs_spec l hl i).1, testBit_dM he]
  have hp := insE_perm e l
  cases decide (i < 4096)
  · rfl
  · simp only [Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨x, hx, h⟩
      rcases List.mem_cons.mp (hp.mem_iff.mp hx) with rfl | hx'
      · exact Or.inr h
      · exact Or.inl ⟨x, hx', h⟩
    · rintro (⟨x, hx, h⟩ | h)
      · exact ⟨x, hp.mem_iff.mpr (List.mem_cons_of_mem _ hx), h⟩
      · exact ⟨e, hp.mem_iff.mpr List.mem_cons_self, h⟩

theorem stepO_comm (a b : ℕ × ℕ × ℕ) (O : ℕ × ℕ) : stepO a (stepO b O) = stepO b (stepO a O) := by
  refine Prod.ext ?_ ?_
  · show Nat.lor (Nat.lor O.1 (dM b)) (dM a) = Nat.lor (Nat.lor O.1 (dM a)) (dM b)
    apply Nat.eq_of_testBit_eq; intro i
    rw [lor_eq, lor_eq, lor_eq, lor_eq]
    simp only [Nat.testBit_lor]
    cases O.1.testBit i <;> cases (dM a).testBit i <;> cases (dM b).testBit i <;> rfl
  · show Nat.lor (Nat.lor O.2 (Nat.land O.1 (dM b))) (Nat.land (Nat.lor O.1 (dM b)) (dM a)) =
      Nat.lor (Nat.lor O.2 (Nat.land O.1 (dM a))) (Nat.land (Nat.lor O.1 (dM a)) (dM b))
    apply Nat.eq_of_testBit_eq; intro i
    simp only [lor_eq, land_eq, Nat.testBit_lor, Nat.testBit_land]
    cases O.1.testBit i <;> cases O.2.testBit i <;> cases (dM a).testBit i <;> cases (dM b).testBit i <;> rfl

theorem oneTwo_insE (e : ℕ × ℕ × ℕ) : ∀ l : List (ℕ × ℕ × ℕ), oneTwo (insE e l) = stepO e (oneTwo l)
  | [] => rfl
  | x :: xs => by
    show oneTwo (Bool.rec (motive := fun _ => List (ℕ × ℕ × ℕ)) (x :: insE e xs) (e :: x :: xs) (Nat.blt e.1 x.1)) = _
    cases Nat.blt e.1 x.1
    · show stepO x (oneTwo (insE e xs)) = stepO e (stepO x (oneTwo xs))
      rw [oneTwo_insE e xs, stepO_comm]
    · rfl

theorem tabs_insE {e : ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ)} (he : GoodE e) (hl : ∀ x ∈ l, GoodE x) :
    tabs (insE e l) = (Nat.lor (tabs l).1 (dM e), Nat.land (tabs l).2 (geM e)) :=
  Prod.ext (tabs1_insE he hl) (tabs2_insE he hl)

theorem mem_remW {a : ℕ} {x : ℕ × ℕ × ℕ} : ∀ {l : List (ℕ × ℕ × ℕ)}, x ∈ remW a l ↔ x ∈ l ∧ x.1 ≠ a
  | [] => ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h.1 List.not_mem_nil⟩
  | y :: l => by
    show x ∈ Bool.rec (motive := fun _ => List (ℕ × ℕ × ℕ)) (y :: remW a l) (remW a l) (Nat.beq y.1 a) ↔ _
    cases hb : Nat.beq y.1 a
    · show x ∈ y :: remW a l ↔ _
      have hy : y.1 ≠ a := fun h => by rw [h, Nat.beq_refl] at hb; cases hb
      rw [List.mem_cons, mem_remW, List.mem_cons]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, hy⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    · show x ∈ remW a l ↔ _
      have hy : y.1 = a := Nat.eq_of_beq_eq_true hb
      rw [mem_remW, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd hy h2
        · exact ⟨h1, h2⟩

theorem remW_sublist (a : ℕ) : ∀ l : List (ℕ × ℕ × ℕ), (remW a l).Sublist l
  | [] => List.Sublist.slnil
  | y :: l => by
    show (Bool.rec (motive := fun _ => List (ℕ × ℕ × ℕ)) (y :: remW a l) (remW a l) (Nat.beq y.1 a)).Sublist _
    cases Nat.beq y.1 a
    · exact List.Sublist.cons₂ _ (remW_sublist a l)
    · exact List.Sublist.cons _ (remW_sublist a l)

theorem setOf_remW (a : ℕ) (l : List (ℕ × ℕ × ℕ)) : setOf (remW a l) = (setOf l).erase a := by
  ext w
  simp only [Finset.mem_erase, mem_setOf, mem_remW]
  constructor
  · rintro ⟨e, ⟨he, hea⟩, rfl⟩; exact ⟨hea, e, he, rfl⟩
  · rintro ⟨hwa, e, he, rfl⟩; exact ⟨e, ⟨he, hwa⟩, rfl⟩

theorem nodup_remW {a : ℕ} {l : List (ℕ × ℕ × ℕ)} (h : (l.map Prod.fst).Nodup) :
    ((remW a l).map Prod.fst).Nodup :=
  h.sublist ((remW_sublist a l).map _)

theorem good_remW {a : ℕ} {l : List (ℕ × ℕ × ℕ)} (hl : ∀ x ∈ l, GoodE x) : ∀ x ∈ remW a l, GoodE x :=
  fun x hx => hl x (mem_remW.mp hx).1

theorem memW_false {w : ℕ} : ∀ {l : List (ℕ × ℕ × ℕ)}, (∀ x ∈ l, x.1 ≠ w) → memW w l = false
  | [], _ => rfl
  | y :: l, h => by
    show orB (Nat.beq y.1 w) (memW w l) = false
    rw [beqF (h y List.mem_cons_self), memW_false (fun x hx => h x (List.mem_cons_of_mem _ hx))] <;> rfl

theorem emit_sup {M : List ℕ} {S : List (ℕ × ℕ × ℕ)} {zw : ℕ} {k t : ℕ} {l : List (ℕ × ℕ × ℕ)} {A O : ℕ × ℕ} {acc : List (List ℕ)} {x : List ℕ} (h : x ∈ acc) :
    x ∈ emit M S zw k t l A O acc := by
  unfold emit; cases keepV M S zw k t l A O
  · exact h
  · exact List.mem_cons_of_mem _ h

theorem emit_mem {M : List ℕ} {S : List (ℕ × ℕ × ℕ)} {zw : ℕ} {k t : ℕ} {l : List (ℕ × ℕ × ℕ)} {A O : ℕ × ℕ} (acc : List (List ℕ)) (h : keepV M S zw k t l A O = true) :
    (t :: wsOf l) ∈ emit M S zw k t l A O acc := by
  unfold emit; rw [h]; exact List.mem_cons_self

theorem emitS_sup {b : Bool} {M : List ℕ} {S : List (ℕ × ℕ × ℕ)} {zw : ℕ} {k t : ℕ} {l : List (ℕ × ℕ × ℕ)} {A O : ℕ × ℕ} {acc : List (List ℕ)} {x : List ℕ} (h : x ∈ acc) :
    x ∈ emitS b M S zw k t l A O acc := by
  unfold emitS; cases b
  · exact h
  · exact emit_sup h

theorem emitS_mem {b : Bool} {M : List ℕ} {S : List (ℕ × ℕ × ℕ)} {zw : ℕ} {k t : ℕ} {l : List (ℕ × ℕ × ℕ)} {A O : ℕ × ℕ} {acc : List (List ℕ)} (hb : b = true)
    (h : keepV M S zw k t l A O = true) : (t :: wsOf l) ∈ emitS b M S zw k t l A O acc := by
  subst hb; exact emit_mem acc h

theorem pairK_sup {M : List ℕ} {k t : ℕ} {S : List (ℕ × ℕ × ℕ)} {a d : ℕ × ℕ × ℕ} {c : Bool} {acc : List (List ℕ)}
    {x : List ℕ} (h : x ∈ acc) : x ∈ pairK M k t S a d c acc := by
  unfold pairK; beta_reduce
  cases orB (Nat.beq (eOp c a d).1 0) (orB (Nat.beq (eOp c a d).1 F64) (memW (eOp c a d).1 S))
  · exact emitS_sup (emitS_sup (emitS_sup (emitS_sup h)))
  · exact h

theorem pairK_mem {M : List ℕ} {k t : ℕ} {S : List (ℕ × ℕ × ℕ)} {a d : ℕ × ℕ × ℕ} {c : Bool} (acc : List (List ℕ))
    (hz : orB (Nat.beq (eOp c a d).1 0) (orB (Nat.beq (eOp c a d).1 F64) (memW (eOp c a d).1 S)) = false)
    (hr0 : ∀ e ∈ remW a.1 (remW d.1 S), GoodE e) (ha : GoodE a) (hd : GoodE d) (hzg : GoodE (eOp c a d))
    {L : List (ℕ × ℕ × ℕ)}
    (hL : L = remW a.1 (remW d.1 S) ∨ L = insE d (remW a.1 (remW d.1 S)) ∨ L = insE a (remW a.1 (remW d.1 S)) ∨
      L = insE a (insE d (remW a.1 (remW d.1 S))))
    (hsep : sepT (tabs (insE (eOp c a d) L)).1 = true)
    (hk : keepV M S (eOp c a d).1 k t (insE (eOp c a d) L) (tabs (insE (eOp c a d) L)) (oneTwo (insE (eOp c a d) L)) = true) : (t :: wsOf (insE (eOp c a d) L)) ∈ pairK M k t S a d c acc := by
  unfold pairK; beta_reduce
  rw [brecF _ _ hz]
  rcases hL with rfl | rfl | rfl | rfl
  · simp only [oneTwo_insE] at hk
    rw [tabs_insE hzg hr0] at hk
    rw [tabs1_insE hzg hr0] at hsep
    exact emitS_mem hsep hk
  · simp only [oneTwo_insE] at hk
    rw [tabs_insE hzg (good_insE hr0 hd), tabs1_insE hd hr0, tabs2_insE hd hr0] at hk
    rw [tabs1_insE hzg (good_insE hr0 hd), tabs1_insE hd hr0] at hsep
    exact emitS_sup (emitS_mem hsep hk)
  · simp only [oneTwo_insE] at hk
    rw [tabs_insE hzg (good_insE hr0 ha), tabs1_insE ha hr0, tabs2_insE ha hr0] at hk
    rw [tabs1_insE hzg (good_insE hr0 ha), tabs1_insE ha hr0] at hsep
    exact emitS_sup (emitS_sup (emitS_mem hsep hk))
  · simp only [oneTwo_insE] at hk
    rw [tabs_insE hzg (good_insE (good_insE hr0 hd) ha), tabs1_insE ha (good_insE hr0 hd), tabs2_insE ha (good_insE hr0 hd),
      tabs1_insE hd hr0, tabs2_insE hd hr0] at hk
    rw [tabs1_insE hzg (good_insE (good_insE hr0 hd) ha), tabs1_insE ha (good_insE hr0 hd), tabs1_insE hd hr0] at hsep
    exact emitS_sup (emitS_sup (emitS_sup (emitS_mem hsep hk)))

theorem notK_sup {M : List ℕ} {k t : ℕ} {S : List (ℕ × ℕ × ℕ)} {a : ℕ × ℕ × ℕ} {acc : List (List ℕ)} {x : List ℕ}
    (h : x ∈ acc) : x ∈ notK M k t S a acc := by
  unfold notK; beta_reduce
  cases orB (Nat.beq t 0) (memW (eNot a).1 S)
  · exact emitS_sup (emitS_sup h)
  · exact h

theorem notK_mem {M : List ℕ} {k t : ℕ} {S : List (ℕ × ℕ × ℕ)} {a : ℕ × ℕ × ℕ} (acc : List (List ℕ))
    (hz : orB (Nat.beq (t + 1) 0) (memW (eNot a).1 S) = false)
    (hr0 : ∀ e ∈ remW a.1 S, GoodE e) (ha : GoodE a) (hzg : GoodE (eNot a)) {L : List (ℕ × ℕ × ℕ)}
    (hL : L = remW a.1 S ∨ L = insE a (remW a.1 S)) (hsep : sepT (tabs (insE (eNot a) L)).1 = true)
    (hk : keepV M S (eNot a).1 k t (insE (eNot a) L) (tabs (insE (eNot a) L)) (oneTwo (insE (eNot a) L)) = true) :
    (t :: wsOf (insE (eNot a) L)) ∈ notK M k (t + 1) S a acc := by
  unfold notK; beta_reduce
  rw [brecF _ _ hz, Nat.add_sub_cancel]
  rcases hL with rfl | rfl
  · simp only [oneTwo_insE] at hk
    rw [tabs_insE hzg hr0] at hk
    rw [tabs1_insE hzg hr0] at hsep
    exact emitS_mem hsep hk
  · simp only [oneTwo_insE] at hk
    rw [tabs_insE hzg (good_insE hr0 ha), tabs1_insE ha hr0, tabs2_insE ha hr0] at hk
    rw [tabs1_insE hzg (good_insE hr0 ha), tabs1_insE ha hr0] at hsep
    exact emitS_sup (emitS_mem hsep hk)

theorem innerK_sup {M : List ℕ} {k t : ℕ} {S : List (ℕ × ℕ × ℕ)} {a : ℕ × ℕ × ℕ} :
    ∀ {l : List (ℕ × ℕ × ℕ)} {acc : List (List ℕ)} {x : List ℕ}, x ∈ acc → x ∈ innerK M k t S a l acc
  | [], _, _, h => h
  | d :: l, acc, x, h => by
    show x ∈ pairK M k t S a d false (pairK M k t S a d true (innerK M k t S a l acc))
    exact pairK_sup (pairK_sup (innerK_sup h))

theorem innerK_mem {M : List ℕ} {k t : ℕ} {S : List (ℕ × ℕ × ℕ)} {a : ℕ × ℕ × ℕ} {x : List ℕ} {d : ℕ × ℕ × ℕ} {c : Bool}
    (H : ∀ acc, x ∈ pairK M k t S a d c acc) :
    ∀ {l : List (ℕ × ℕ × ℕ)} {acc : List (List ℕ)}, d ∈ l → x ∈ innerK M k t S a l acc
  | [], _, h => by cases h
  | d' :: l, acc, h => by
    show x ∈ pairK M k t S a d' false (pairK M k t S a d' true (innerK M k t S a l acc))
    rcases List.mem_cons.mp h with rfl | h'
    · cases c
      · exact H _
      · exact pairK_sup (H _)
    · exact pairK_sup (pairK_sup (innerK_mem H h'))

theorem outerK_sup {M : List ℕ} {k t : ℕ} {S : List (ℕ × ℕ × ℕ)} :
    ∀ {l : List (ℕ × ℕ × ℕ)} {acc : List (List ℕ)} {x : List ℕ}, x ∈ acc → x ∈ outerK M k t S l acc
  | [], _, _, h => h
  | a :: l, acc, x, h => by
    show x ∈ innerK M k t S a l (notK M k t S a (outerK M k t S l acc))
    exact innerK_sup (notK_sup (outerK_sup h))

theorem outerK_pair {M : List ℕ} {k t : ℕ} {S : List (ℕ × ℕ × ℕ)} {x : List ℕ} {a d : ℕ × ℕ × ℕ} {c : Bool}
    (H : ∀ acc, x ∈ pairK M k t S a d c acc) :
    ∀ {l : List (ℕ × ℕ × ℕ)} {acc : List (List ℕ)}, [a, d].Sublist l → x ∈ outerK M k t S l acc
  | [], _, h => by simp at h
  | b :: l, acc, h => by
    show x ∈ innerK M k t S b l (notK M k t S b (outerK M k t S l acc))
    rcases List.sublist_cons_iff.mp h with h' | ⟨r, hr, h'⟩
    · exact innerK_sup (notK_sup (outerK_pair H h'))
    · injection hr with hab hr'
      subst hab; subst hr'
      exact innerK_mem H (List.singleton_sublist.mp h')

theorem outerK_not {M : List ℕ} {k t : ℕ} {S : List (ℕ × ℕ × ℕ)} {x : List ℕ} {a : ℕ × ℕ × ℕ}
    (H : ∀ acc, x ∈ notK M k t S a acc) :
    ∀ {l : List (ℕ × ℕ × ℕ)} {acc : List (List ℕ)}, a ∈ l → x ∈ outerK M k t S l acc
  | [], _, h => by cases h
  | b :: l, acc, h => by
    show x ∈ innerK M k t S b l (notK M k t S b (outerK M k t S l acc))
    rcases List.mem_cons.mp h with rfl | h'
    · exact innerK_sup (H _)
    · exact innerK_sup (notK_sup (outerK_not H h'))

theorem pair_order {x y : ℕ × ℕ × ℕ} : ∀ {l : List (ℕ × ℕ × ℕ)}, x ∈ l → y ∈ l → x ≠ y →
    [x, y].Sublist l ∨ [y, x].Sublist l
  | [], h, _, _ => by cases h
  | b :: l, hx, hy, hne => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hne
      · exact Or.inl (List.Sublist.cons₂ _ (List.singleton_sublist.mpr hy'))
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr (List.Sublist.cons₂ _ (List.singleton_sublist.mpr hx'))
      · rcases pair_order hx' hy' hne with h | h
        · exact Or.inl (List.Sublist.cons _ h)
        · exact Or.inr (List.Sublist.cons _ h)

theorem r_ad {S rest : Finset ℕ} {a d : ℕ} (hs : S = insert a (insert d rest)) (ha : a ∈ rest) (hd : d ∈ rest) :
    insert a (insert d ((S.erase d).erase a)) = rest := by
  subst hs; ext w
  simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (h | h | ⟨h1, h2, h3 | h3 | h3⟩)
    · rw [h]; exact ha
    · rw [h]; exact hd
    · exact absurd h3 h1
    · exact absurd h3 h2
    · exact h3
  · intro h
    by_cases h1 : w = a
    · exact Or.inl h1
    · by_cases h2 : w = d
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h1, h2, Or.inr (Or.inr h)⟩)

theorem r_a {S rest : Finset ℕ} {a d : ℕ} (hs : S = insert a (insert d rest)) (ha : a ∈ rest) (hd : d ∉ rest) :
    insert a ((S.erase d).erase a) = rest := by
  subst hs; ext w
  simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (h | ⟨h1, h2, h3 | h3 | h3⟩)
    · rw [h]; exact ha
    · exact absurd h3 h1
    · exact absurd h3 h2
    · exact h3
  · intro h
    by_cases h1 : w = a
    · exact Or.inl h1
    · exact Or.inr ⟨h1, fun e => hd (e ▸ h), Or.inr (Or.inr h)⟩

theorem r_d {S rest : Finset ℕ} {a d : ℕ} (hs : S = insert a (insert d rest)) (ha : a ∉ rest) (hd : d ∈ rest) :
    insert d ((S.erase d).erase a) = rest := by
  subst hs; ext w
  simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (h | ⟨h1, h2, h3 | h3 | h3⟩)
    · rw [h]; exact hd
    · exact absurd h3 h1
    · exact absurd h3 h2
    · exact h3
  · intro h
    by_cases h2 : w = d
    · exact Or.inl h2
    · exact Or.inr ⟨fun e => ha (e ▸ h), h2, Or.inr (Or.inr h)⟩

theorem r_0 {S rest : Finset ℕ} {a d : ℕ} (hs : S = insert a (insert d rest)) (ha : a ∉ rest) (hd : d ∉ rest) :
    (S.erase d).erase a = rest := by
  subst hs; ext w
  simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨h1, h2, h3 | h3 | h3⟩
    · exact absurd h3 h1
    · exact absurd h3 h2
    · exact h3
  · intro h
    exact ⟨fun e => ha (e ▸ h), fun e => hd (e ▸ h), Or.inr (Or.inr h)⟩

theorem r1_a {S rest : Finset ℕ} {a : ℕ} (hs : S = insert a rest) (ha : a ∈ rest) : insert a (S.erase a) = rest := by
  subst hs; ext w
  simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (h | ⟨h1, h3 | h3⟩)
    · rw [h]; exact ha
    · exact absurd h3 h1
    · exact h3
  · intro h
    by_cases h1 : w = a
    · exact Or.inl h1
    · exact Or.inr ⟨h1, Or.inr h⟩

theorem r1_0 {S rest : Finset ℕ} {a : ℕ} (hs : S = insert a rest) (ha : a ∉ rest) : S.erase a = rest := by
  subst hs; ext w
  simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨h1, h3 | h3⟩
    · exact absurd h3 h1
    · exact h3
  · intro h
    exact ⟨fun e => ha (e ▸ h), Or.inr h⟩

theorem eOp_fst (c : Bool) (a d : ℕ × ℕ × ℕ) : (eOp c a d).1 = opN c a.1 d.1 := by cases c <;> rfl
theorem eNot_fst (a : ℕ × ℕ × ℕ) : (eNot a).1 = Nat.xor F64 a.1 := rfl

/-- the AND/OR step, with `x` before `y` in the state -/
theorem kid_bin_ord {k t : ℕ} {S : List (ℕ × ℕ × ℕ)} (hS : ∀ e ∈ S, GoodE e) (hn : (S.map Prod.fst).Nodup)
    {x y : ℕ × ℕ × ℕ} (hxy : [x, y].Sublist S) (c : Bool) (hok : okW (opN c x.1 y.1))
    (hzs : opN c x.1 y.1 ∉ setOf S) {rest : Finset ℕ} (hs : setOf S = insert x.1 (insert y.1 rest))
    (hlive : live2 TT k t (insert (opN c x.1 y.1) rest)) :
    ∃ ws', (∀ M acc, (t :: ws') ∈ outerK M k t S S acc) ∧ ws'.Nodup ∧ ws'.toFinset = insert (opN c x.1 y.1) rest := by
  have hx : x ∈ S := hxy.subset List.mem_cons_self
  have hy : y ∈ S := hxy.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have hx1y1 : x.1 ≠ y.1 := by
    have h2 := hn.sublist (hxy.map Prod.fst)
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton] at h2
    exact h2.1
  have hz1 := eOp_fst c x y
  have hskip : orB (Nat.beq (eOp c x y).1 0) (orB (Nat.beq (eOp c x y).1 F64) (memW (eOp c x y).1 S)) = false := by
    rw [hz1, beqF hok.1, beqF hok.2, memW_false (fun e he heq => hzs (mem_setOf.mpr ⟨e, he, heq⟩))] <;> rfl
  have hzg : GoodE (eOp c x y) := good_eOp (hS x hx) (hS y hy) c
  set r0 := remW x.1 (remW y.1 S) with hr0
  have hr0g : ∀ e ∈ r0, GoodE e := good_remW (good_remW hS)
  have hr0n : (r0.map Prod.fst).Nodup := nodup_remW (nodup_remW hn)
  have hr0s : setOf r0 = ((setOf S).erase y.1).erase x.1 := by rw [hr0, setOf_remW, setOf_remW]
  have hxr0 : x.1 ∉ setOf r0 := by rw [hr0s]; simp
  have hyr0 : y.1 ∉ setOf r0 := by rw [hr0s]; simp
  have hzS : ∀ L : List (ℕ × ℕ × ℕ), setOf L = rest → (eOp c x y).1 ∉ setOf L := by
    intro L hL hm; rw [hL, hz1] at hm
    exact hzs (by rw [hs]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
  have fin : ∀ L : List (ℕ × ℕ × ℕ), (L = r0 ∨ L = insE y r0 ∨ L = insE x r0 ∨ L = insE x (insE y r0)) →
      (∀ e ∈ L, GoodE e) → (L.map Prod.fst).Nodup → setOf L = rest →
      ∃ ws', (∀ M acc, (t :: ws') ∈ outerK M k t S S acc) ∧ ws'.Nodup ∧
        ws'.toFinset = insert (opN c x.1 y.1) rest := by
    intro L hL hLg hLn hLs
    have hl'g : ∀ e ∈ insE (eOp c x y) L, GoodE e := good_insE hLg hzg
    have hl'n : ((insE (eOp c x y) L).map Prod.fst).Nodup := nodup_insE hLn (hzS L hLs)
    have hl's : setOf (insE (eOp c x y) L) = insert (opN c x.1 y.1) rest := by rw [setOf_insE, hLs, hz1]
    have hlive' : live2 TT k t (setOf (insE (eOp c x y) L)) := by rw [hl's]; exact hlive
    have hk : ∀ M, keepV M S (eOp c x y).1 k t (insE (eOp c x y) L) (tabs (insE (eOp c x y) L)) (oneTwo (insE (eOp c x y) L)) = true :=
      fun M => keep_of_live hl'g hl'n hlive'
    have hsep : sepT (tabs (insE (eOp c x y) L)).1 = true := by
      obtain ⟨_, _, _, _, hgb⟩ := live2_inv k t _ hlive'
      exact sep_ok hl'g hgb.1
    refine ⟨wsOf (insE (eOp c x y) L), fun M acc => outerK_pair (fun acc' => pairK_mem acc' hskip hr0g (hS x hx) (hS y hy)
      hzg hL hsep (hk M)) hxy,
      by rw [wsOf_eq]; exact hl'n, ?_⟩
    rw [wsOf_eq]; exact hl's
  have hS' := hs
  by_cases hxr : x.1 ∈ rest <;> by_cases hyr : y.1 ∈ rest
  · refine fin (insE x (insE y r0)) (Or.inr (Or.inr (Or.inr rfl))) (good_insE (good_insE hr0g (hS y hy)) (hS x hx))
      (nodup_insE (nodup_insE hr0n hyr0) (by rw [setOf_insE]; simp [hx1y1, hxr0])) ?_
    rw [setOf_insE, setOf_insE, hr0s]; exact r_ad hs hxr hyr
  · refine fin (insE x r0) (Or.inr (Or.inr (Or.inl rfl))) (good_insE hr0g (hS x hx)) (nodup_insE hr0n hxr0) ?_
    rw [setOf_insE, hr0s]; exact r_a hs hxr hyr
  · refine fin (insE y r0) (Or.inr (Or.inl rfl)) (good_insE hr0g (hS y hy)) (nodup_insE hr0n hyr0) ?_
    rw [setOf_insE, hr0s]; exact r_d hs hxr hyr
  · refine fin r0 (Or.inl rfl) hr0g hr0n ?_
    rw [hr0s]; exact r_0 hs hxr hyr

theorem kid_bin {k t : ℕ} {S : List (ℕ × ℕ × ℕ)} (hS : ∀ e ∈ S, GoodE e) (hn : (S.map Prod.fst).Nodup)
    {a d : ℕ} (ha : a ∈ setOf S) (hd : d ∈ setOf S) (had : a ≠ d) (c : Bool) (hok : okW (opN c a d))
    (hzs : opN c a d ∉ setOf S) {rest : Finset ℕ} (hs : setOf S = insert a (insert d rest))
    (hlive : live2 TT k t (insert (opN c a d) rest)) :
    ∃ ws', (∀ M acc, (t :: ws') ∈ outerK M k t S S acc) ∧ ws'.Nodup ∧ ws'.toFinset = insert (opN c a d) rest := by
  obtain ⟨x, hx, rfl⟩ := mem_setOf.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_setOf.mp hd
  have hne : x ≠ y := fun e => had (by rw [e])
  rcases pair_order hx hy hne with h | h
  · exact kid_bin_ord hS hn h c hok hzs hs hlive
  · rw [opN_comm] at hok hzs hlive ⊢
    exact kid_bin_ord hS hn h c hok hzs (by rw [hs, Finset.insert_comm]) hlive

/-- the NOT step -/
theorem kid_not {k t' : ℕ} {S : List (ℕ × ℕ × ℕ)} (hS : ∀ e ∈ S, GoodE e) (hn : (S.map Prod.fst).Nodup)
    {a : ℕ} (ha : a ∈ setOf S) (hok : okW (Nat.xor F64 a)) (hzs : Nat.xor F64 a ∉ setOf S) {rest : Finset ℕ}
    (hs : setOf S = insert a rest) (hlive : live2 TT k t' (insert (Nat.xor F64 a) rest)) :
    ∃ ws', (∀ M acc, (t' :: ws') ∈ outerK M k (t' + 1) S S acc) ∧ ws'.Nodup ∧
      ws'.toFinset = insert (Nat.xor F64 a) rest := by
  obtain ⟨x, hx, rfl⟩ := mem_setOf.mp ha
  have hskip : orB (Nat.beq (t' + 1) 0) (memW (eNot x).1 S) = false := by
    rw [beqF (by omega : t' + 1 ≠ 0), eNot_fst, memW_false (fun e he heq => hzs (mem_setOf.mpr ⟨e, he, heq⟩))] <;> rfl
  have hzg : GoodE (eNot x) := good_eNot (hS x hx)
  set r0 := remW x.1 S with hr0
  have hr0g : ∀ e ∈ r0, GoodE e := good_remW hS
  have hr0n : (r0.map Prod.fst).Nodup := nodup_remW hn
  have hr0s : setOf r0 = (setOf S).erase x.1 := by rw [hr0, setOf_remW]
  have hxr0 : x.1 ∉ setOf r0 := by rw [hr0s]; simp
  have hzS : ∀ L : List (ℕ × ℕ × ℕ), setOf L = rest → (eNot x).1 ∉ setOf L := by
    intro L hL hm; rw [hL] at hm
    exact hzs (by rw [hs]; exact Finset.mem_insert_of_mem hm)
  have fin : ∀ L : List (ℕ × ℕ × ℕ), (L = r0 ∨ L = insE x r0) →
      (∀ e ∈ L, GoodE e) → (L.map Prod.fst).Nodup → setOf L = rest →
      ∃ ws', (∀ M acc, (t' :: ws') ∈ outerK M k (t' + 1) S S acc) ∧ ws'.Nodup ∧
        ws'.toFinset = insert (Nat.xor F64 x.1) rest := by
    intro L hL hLg hLn hLs
    have hl'g : ∀ e ∈ insE (eNot x) L, GoodE e := good_insE hLg hzg
    have hl'n : ((insE (eNot x) L).map Prod.fst).Nodup := nodup_insE hLn (hzS L hLs)
    have hl's : setOf (insE (eNot x) L) = insert (Nat.xor F64 x.1) rest := by rw [setOf_insE, hLs, eNot_fst]
    have hlive' : live2 TT k t' (setOf (insE (eNot x) L)) := by rw [hl's]; exact hlive
    have hk : ∀ M, keepV M S (eNot x).1 k t' (insE (eNot x) L) (tabs (insE (eNot x) L)) (oneTwo (insE (eNot x) L)) = true :=
      fun M => keep_of_live hl'g hl'n hlive'
    have hsep : sepT (tabs (insE (eNot x) L)).1 = true := by
      obtain ⟨_, _, _, _, hgb⟩ := live2_inv k t' _ hlive'
      exact sep_ok hl'g hgb.1
    refine ⟨wsOf (insE (eNot x) L), fun M acc => outerK_not (fun acc' => notK_mem acc' hskip hr0g (hS x hx) hzg hL
      hsep (hk M)) hx,
      by rw [wsOf_eq]; exact hl'n, ?_⟩
    rw [wsOf_eq]; exact hl's
  by_cases hxr : x.1 ∈ rest
  · refine fin (insE x r0) (Or.inr rfl) (good_insE hr0g (hS x hx)) (nodup_insE hr0n hxr0) ?_
    rw [setOf_insE, hr0s]; exact r1_a hs hxr
  · refine fin r0 (Or.inl rfl) hr0g hr0n ?_
    rw [hr0s]; exact r1_0 hs hxr
end KidsSem

section Levels
theorem singleton_list {goal : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc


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


theorem all_app {Q : List ℕ → Prop} {A B : List (List ℕ)} (ha : ∀ ws ∈ A, Q ws) (hb : ∀ ws ∈ B, Q ws) :
    ∀ ws ∈ A ++ B, Q ws := by
  intro ws h
  rcases List.mem_append.mp h with h | h
  · exact ha ws h
  · exact hb ws h

theorem all_nil {Q : List ℕ → Prop} : ∀ ws ∈ ([] : List (List ℕ)), Q ws := by
  intro ws h; exact absurd h (by simp)


def smallL (L : List (List ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun key _ ih => andB (List.rec (motive := fun _ => Bool) true (fun w _ ih2 => andB (Nat.ble w F64) ih2) key) ih) L

def noGoalL (L : List (List ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun key _ ih => andB (!(List.rec (motive := fun _ => Bool) false (fun _ ws _ => eqL ws [TT]) key)) ih) L

/-- the states of `L` (at fuel `j + 1`) are small and not the goal, and their kept kids lie in `next` -/
def chkLev (j : ℕ) (L ML next : List (List ℕ)) : Bool :=
  andB (smallL L) (andB (noGoalL L) (subWF FUEL (dedupS (expandL j L ML)) next))

/-- no circuit finishes from this state within the fuel -/
def deadK (k : ℕ) (key : List ℕ) : Prop := ∀ t ws, key = t :: ws → ws.Nodup → ¬ live2 TT k t ws.toFinset

theorem smallL_spec : ∀ {L : List (List ℕ)}, smallL L = true → ∀ key ∈ L, ∀ w ∈ key, w < 2 ^ 64
  | [], _ => by simp
  | key :: L, h => by
    change andB (List.rec (motive := fun _ => Bool) true (fun w _ ih2 => andB (Nat.ble w F64) ih2) key)
      (smallL L) = true at h
    rw [andB_eq, Bool.and_eq_true] at h
    intro key' hk w hw
    rcases List.mem_cons.mp hk with rfl | hk'
    · have aux : ∀ ws : List ℕ, List.rec (motive := fun _ => Bool) true
          (fun w _ ih2 => andB (Nat.ble w F64) ih2) ws = true → ∀ w ∈ ws, w < 2 ^ 64 := by
        intro ws; induction ws with
        | nil => simp
        | cons v vs ih =>
          intro hv w hw
          change andB (Nat.ble v F64) _ = true at hv
          rw [andB_eq, Bool.and_eq_true] at hv
          rcases List.mem_cons.mp hw with rfl | hw'
          · have := Nat.le_of_ble_eq_true hv.1; rw [F64_eq] at this; have := Nat.two_pow_pos 64; omega
          · exact ih hv.2 w hw'
      exact aux _ h.1 w hw
    · exact smallL_spec h.2 key' hk' w hw

theorem noGoalL_spec : ∀ {L : List (List ℕ)}, noGoalL L = true → ∀ key ∈ L, ∀ t ws, key = t :: ws → ws ≠ [TT]
  | [], _ => by simp
  | key :: L, h => by
    change andB (!(List.rec (motive := fun _ => Bool) false (fun _ ws _ => eqL ws [TT]) key)) (noGoalL L) = true at h
    rw [andB_eq, Bool.and_eq_true] at h
    intro key' hk t ws hkey hws
    rcases List.mem_cons.mp hk with rfl | hk'
    · subst hkey; subst hws
      have : eqL [TT] [TT] = true := by decide +kernel
      have h1 := h.1
      change (!(eqL [TT] [TT])) = true at h1
      rw [this] at h1; cases h1
    · exact noGoalL_spec h.2 key' hk' t ws hkey hws

theorem mkL_eq : ∀ ws : List ℕ, mkL ws = ws.map mkD
  | [] => rfl
  | w :: ws => congrArg (List.cons (mkD w)) (mkL_eq ws)

theorem fst_mkL : ∀ ws : List ℕ, (mkL ws).map Prod.fst = ws
  | [] => rfl
  | w :: ws => congrArg (List.cons w) (fst_mkL ws)

theorem setOf_mkL (ws : List ℕ) : setOf (mkL ws) = ws.toFinset := by unfold setOf; rw [fst_mkL]

theorem good_mkL {ws : List ℕ} (h : ∀ w ∈ ws, w < 2 ^ 64) : ∀ e ∈ mkL ws, GoodE e := by
  intro e he; rw [mkL_eq] at he
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp he
  exact good_mkD (h w hw)

theorem mem_expandL {j : ℕ} {x : List ℕ} {t : ℕ} {ws : List ℕ}
    (H : ∀ M acc, x ∈ outerK M j t (mkL ws) (mkL ws) acc) :
    ∀ {L : List (List ℕ)} (ML : List (List ℕ)), (t :: ws) ∈ L → x ∈ expandL j L ML
  | [], _, h => by cases h
  | key :: L, ML, h => by
    show x ∈ List.rec (motive := fun _ => List (List ℕ)) (expandL j L (tlM ML))
        (fun t ws _ => outerK (hdM ML) j t (mkL ws) (mkL ws) (expandL j L (tlM ML))) key
    rcases List.mem_cons.mp h with h' | h'
    · rw [← h']; exact H _ _
    · cases key with
      | nil => exact mem_expandL H _ h'
      | cons t2 ws2 => exact outerK_sup (mem_expandL H _ h')

theorem lev_sound (j : ℕ) (L ML next : List (List ℕ)) (h : chkLev j L ML next = true)
    (hn : ∀ key ∈ next, deadK j key) : ∀ key ∈ L, deadK (j + 1) key := by
  unfold chkLev at h
  rw [andB_eq, andB_eq, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨hsm, hng, hsub⟩ := h
  intro key hkey t ws hk hnd hl
  subst hk
  have hsmall := smallL_spec hsm _ hkey
  have hS : ∀ e ∈ mkL ws, GoodE e := good_mkL (fun w hw => hsmall w (List.mem_cons_of_mem _ hw))
  have hSn : ((mkL ws).map Prod.fst).Nodup := by rw [fst_mkL]; exact hnd
  have hset : setOf (mkL ws) = ws.toFinset := setOf_mkL ws
  rw [← hset] at hl
  have hsub' := subWF_sound _ _ _ hsub
  rcases first_live2 hl with h1 | ⟨a, ha, d, hd, had, c, hc, hzs, rest, hs, tail⟩ |
    ⟨t', rfl, a, ha, hc, hzs, rest, hs, tail⟩
  · rw [hset] at h1
    exact noGoalL_spec hng _ hkey t ws rfl (singleton_list hnd h1)
  · obtain ⟨ws', hmem, hnd', hfs⟩ := kid_bin hS hSn ha hd had c hc hzs hs tail
    have hx := hsub' _ (mem_dedupS (mem_expandL hmem ML hkey))
    exact hn _ hx t ws' rfl hnd' (by rw [hfs]; exact tail)
  · obtain ⟨ws', hmem, hnd', hfs⟩ := kid_not hS hSn ha hc hzs hs tail
    have hx := hsub' _ (mem_dedupS (mem_expandL hmem ML hkey))
    exact hn _ hx t' ws' rfl hnd' (by rw [hfs]; exact tail)

/-- the next level as its chunks, each with its largest key -/
def flatB (B : List (List ℕ × List (List ℕ))) : List (List ℕ) :=
  List.rec (motive := fun _ => List (List ℕ)) [] (fun b _ ih => b.2 ++ ih) B

/-- `xs` (sorted) lies in the chunks `B` (sorted); a chunk whose largest key is below `x` is skipped whole -/
def cmpL : List ℕ → List ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ)
    (fun ys => List.rec (motive := fun _ => ℕ) 1 (fun _ _ _ => 0) ys)
    (fun x _ ih ys => List.rec (motive := fun _ => ℕ) 2
      (fun y ys' _ => Bool.rec (Bool.rec 2 (ih ys') (Nat.beq x y)) 0 (Nat.blt x y)) ys)

theorem cmpL_eq : ∀ (xs ys : List ℕ), cmpL xs ys = 1 → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by change (0 : ℕ) = 1 at h; exact absurd h (by decide)
  | _ :: _, [], h => by change (2 : ℕ) = 1 at h; exact absurd h (by decide)
  | x :: xs, y :: ys, h => by
    change Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ) 2 (cmpL xs ys) (Nat.beq x y)) 0 (Nat.blt x y) = 1 at h
    cases hb : Nat.blt x y
    · rw [hb] at h
      cases he : Nat.beq x y
      · rw [he] at h; change (2 : ℕ) = 1 at h; exact absurd h (by decide)
      · rw [he] at h; change cmpL xs ys = 1 at h
        rw [Nat.eq_of_beq_eq_true he, cmpL_eq xs ys h]
    · rw [hb] at h; change (0 : ℕ) = 1 at h; exact absurd h (by decide)

/-- `xs` (sorted) lies in the chunks `B` (sorted); a chunk whose largest key is below `x` is skipped whole -/
def subWB : ℕ → List (List ℕ) → List (List ℕ × List (List ℕ)) → Bool :=
  Nat.rec (motive := fun _ => List (List ℕ) → List (List ℕ × List (List ℕ)) → Bool)
    (fun xs _ => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) xs)
    (fun _ ih xs B => List.rec (motive := fun _ => Bool) true
      (fun x xs' _ => List.rec (motive := fun _ => Bool) false
        (fun b B' _ => Bool.rec
            (List.rec (motive := fun _ => Bool) (ih (x :: xs') B')
              (fun y ys' _ => (fun c : ℕ => Bool.rec (Bool.rec false (ih (x :: xs') ((b.1, ys') :: B')) (Nat.beq c 2))
                (ih xs' ((b.1, y :: ys') :: B')) (Nat.beq c 1)) (cmpL x y)) b.2)
            (ih (x :: xs') B') (lexLt b.1 x)) B) xs)

theorem subWB_sound : ∀ (n : ℕ) (xs : List (List ℕ)) (B : List (List ℕ × List (List ℕ))),
    subWB n xs B = true → ∀ x ∈ xs, x ∈ flatB B := by
  intro n; induction n with
  | zero =>
    intro xs B h x hx
    cases xs with
    | nil => exact absurd hx (by simp)
    | cons _ _ => change false = true at h; cases h
  | succ n ih =>
    intro xs B h x hx
    cases xs with
    | nil => exact absurd hx (by simp)
    | cons x0 xs' =>
      cases B with
      | nil => change false = true at h; cases h
      | cons b B' =>
        obtain ⟨mx, cs⟩ := b
        change Bool.rec (motive := fun _ => Bool)
            (List.rec (motive := fun _ => Bool) (subWB n (x0 :: xs') B')
              (fun y ys' _ => (fun c : ℕ => Bool.rec (motive := fun _ => Bool)
                (Bool.rec (motive := fun _ => Bool) false (subWB n (x0 :: xs') ((mx, ys') :: B')) (Nat.beq c 2))
                (subWB n xs' ((mx, y :: ys') :: B')) (Nat.beq c 1)) (cmpL x0 y)) cs)
            (subWB n (x0 :: xs') B') (lexLt mx x0) = true at h
        change x ∈ cs ++ flatB B'
        cases hm : lexLt mx x0
        · rw [hm] at h
          cases cs with
          | nil => exact List.mem_append_right _ (ih _ _ h x hx)
          | cons y ys' =>
            change Bool.rec (motive := fun _ => Bool)
                (Bool.rec (motive := fun _ => Bool) false (subWB n (x0 :: xs') ((mx, ys') :: B')) (Nat.beq (cmpL x0 y) 2))
                (subWB n xs' ((mx, y :: ys') :: B')) (Nat.beq (cmpL x0 y) 1) = true at h
            cases he : Nat.beq (cmpL x0 y) 1
            · rw [he] at h
              cases hl : Nat.beq (cmpL x0 y) 2
              · rw [hl] at h; cases h
              · rw [hl] at h
                have h2 : x ∈ ys' ++ flatB B' := ih _ _ h x hx
                rcases List.mem_append.mp h2 with h1 | h1
                · exact List.mem_append_left _ (List.mem_cons_of_mem _ h1)
                · exact List.mem_append_right _ h1
            · rw [he] at h
              rcases List.mem_cons.mp hx with rfl | hx'
              · rw [cmpL_eq _ _ (Nat.eq_of_beq_eq_true he)]; exact List.mem_append_left _ List.mem_cons_self
              · exact ih _ _ h x hx'
        · rw [hm] at h
          exact List.mem_append_right _ (ih _ _ h x hx)

def chkLevB (j : ℕ) (L ML : List (List ℕ)) (W : List (List ℕ × List (List ℕ))) : Bool :=
  andB (smallL L) (andB (noGoalL L) (subWB FUEL (dedupS (expandL j L ML)) W))

theorem dead_flat_nil {k : ℕ} : ∀ key ∈ flatB [], deadK k key := by
  intro key h
  change key ∈ ([] : List (List ℕ)) at h
  exact absurd h (by simp)

theorem dead_flat_cons {k : ℕ} {mx : List ℕ} {c : List (List ℕ)} {B : List (List ℕ × List (List ℕ))}
    (hc : ∀ key ∈ c, deadK k key) (hB : ∀ key ∈ flatB B, deadK k key) :
    ∀ key ∈ flatB ((mx, c) :: B), deadK k key := by
  intro key h
  change key ∈ c ++ flatB B at h
  rcases List.mem_append.mp h with h | h
  · exact hc key h
  · exact hB key h

theorem flatB_app : ∀ (A B : List (List ℕ × List (List ℕ))), flatB (A ++ B) = flatB A ++ flatB B
  | [], _ => rfl
  | b :: A, B => by
    show b.2 ++ flatB (A ++ B) = (b.2 ++ flatB A) ++ flatB B
    rw [flatB_app A B, List.append_assoc]

theorem dead_flat_app {k : ℕ} {A B : List (List ℕ × List (List ℕ))}
    (hA : ∀ key ∈ flatB A, deadK k key) (hB : ∀ key ∈ flatB B, deadK k key) :
    ∀ key ∈ flatB (A ++ B), deadK k key := by
  intro key h
  rw [flatB_app] at h
  rcases List.mem_append.mp h with h | h
  · exact hA key h
  · exact hB key h

theorem lev_soundB (j : ℕ) (L ML : List (List ℕ)) (W : List (List ℕ × List (List ℕ))) (h : chkLevB j L ML W = true)
    (hn : ∀ key ∈ flatB W, deadK j key) : ∀ key ∈ L, deadK (j + 1) key := by
  unfold chkLevB at h
  rw [andB_eq, andB_eq, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨hsm, hng, hsub⟩ := h
  intro key hkey t ws hk hnd hl
  subst hk
  have hsmall := smallL_spec hsm _ hkey
  have hS : ∀ e ∈ mkL ws, GoodE e := good_mkL (fun w hw => hsmall w (List.mem_cons_of_mem _ hw))
  have hSn : ((mkL ws).map Prod.fst).Nodup := by rw [fst_mkL]; exact hnd
  have hset : setOf (mkL ws) = ws.toFinset := setOf_mkL ws
  rw [← hset] at hl
  have hsub' := subWB_sound _ _ _ hsub
  rcases first_live2 hl with h1 | ⟨a, ha, d, hd, had, c, hc, hzs, rest, hs, tail⟩ |
    ⟨t', rfl, a, ha, hc, hzs, rest, hs, tail⟩
  · rw [hset] at h1
    exact noGoalL_spec hng _ hkey t ws rfl (singleton_list hnd h1)
  · obtain ⟨ws', hmem, hnd', hfs⟩ := kid_bin hS hSn ha hd had c hc hzs hs tail
    have hx := hsub' _ (mem_dedupS (mem_expandL hmem ML hkey))
    exact hn _ hx t ws' rfl hnd' (by rw [hfs]; exact tail)
  · obtain ⟨ws', hmem, hnd', hfs⟩ := kid_not hS hSn ha hc hzs hs tail
    have hx := hsub' _ (mem_dedupS (mem_expandL hmem ML hkey))
    exact hn _ hx t' ws' rfl hnd' (by rw [hfs]; exact tail)


theorem all_dead_nil {k : ℕ} : ∀ key ∈ ([] : List (List ℕ)), deadK k key := by
  intro key h; cases h

theorem dead_app {k : ℕ} {A B : List (List ℕ)} (ha : ∀ key ∈ A, deadK k key) (hb : ∀ key ∈ B, deadK k key) :
    ∀ key ∈ A ++ B, deadK k key := by
  intro key h
  rcases List.mem_append.mp h with h | h
  · exact ha key h
  · exact hb key h

/-- states at fuel 0 that are not the goal are dead -/
theorem lev0_sound (L : List (List ℕ)) (h : noGoalL L = true) : ∀ key ∈ L, deadK 0 key := by
  intro key hkey t ws hk hnd hl
  subst hk
  exact noGoalL_spec h _ hkey t ws rfl (singleton_list hnd hl)
end Levels

open PEqualNP.CircuitLowerBounds

section Bridge
/-! From a circuit to a build on the 64 rows. -/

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
def oneRow (p : Fin 6 → Bool) : List Bool := List.ofFn p
def rows64 : List (Fin 6 → Bool) := (List.range 64).map pt
def X64 : List (List Bool) := rows64.map oneRow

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

theorem beh_hi {W : List (List Bool)} (hN : W.length = 64) (i r : ℕ) (hr : 64 ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

theorem beh_lt {W : List (List Bool)} (hN : W.length = 64) (i : ℕ) : beh W i < 2 ^ 64 :=
  lt_of_bits (fun r hr => by
    by_contra h; rw [beh_hi hN i r (by omega)] at hr; cases hr)

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 64) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < 64 → z.testBit r = g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (64 ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

def cntN (gs : List Gate) : ℕ := PEqualNP.NotBracket.notCount ⟨gs, 0⟩

theorem cntN_cons_not {g : Gate} (gs : List Gate) (h : g.op = GateOp.not) : cntN (g :: gs) = cntN gs + 1 := by
  unfold cntN PEqualNP.NotBracket.notCount; simp [List.filter_cons, h]

theorem cntN_cons_other {g : Gate} (gs : List Gate) (h : g.op ≠ GateOp.not) : cntN (g :: gs) = cntN gs := by
  unfold cntN PEqualNP.NotBracket.notCount; simp [List.filter_cons, h]

def okGate (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

/-- a wire value is a constant or a member -/
def avail (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = F64 ∨ x ∈ av

theorem F64_lt : F64 < 2 ^ 64 := by rw [F64_eq]; omega

theorem bit_hi {x : ℕ} (hx : x < 2 ^ 64) {r : ℕ} (hr : 64 ≤ r) : x.testBit r = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hr))

theorem land_F64 {x : ℕ} (hx : x < 2 ^ 64) : F64 &&& x = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_F64]
  by_cases h : r < 64
  · simp [h]
  · simp [h, bit_hi hx (Nat.le_of_not_lt h)]

theorem lor_F64 {x : ℕ} (hx : x < 2 ^ 64) : F64 ||| x = F64 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_F64]
  by_cases h : r < 64
  · simp [h]
  · simp [h, bit_hi hx (Nat.le_of_not_lt h)]

/-- what a fresh wire can be -/
def fresh (av : Finset ℕ) (isNot : Bool) (z : ℕ) : Prop :=
  avail av z ∨ (isNot = false ∧ ∃ a ∈ av, ∃ d ∈ av, a ≠ d ∧ ∃ c : Bool, z = opN c a d ∧ okW z) ∨
    (isNot = true ∧ ∃ a ∈ av, z = Nat.xor F64 a ∧ okW z)

theorem fresh_not {av : Finset ℕ} {x : ℕ} (hx : avail av x) : fresh av true (Nat.xor F64 x) := by
  by_cases h0 : Nat.xor F64 x = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : Nat.xor F64 x = F64
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hx with rfl | rfl | hm
      · exact absurd (by rw [xor_eq, Nat.xor_zero]) h1
      · exact absurd (by rw [xor_eq, Nat.xor_self]) h0
      · exact Or.inr (Or.inr ⟨rfl, x, hm, rfl, h0, h1⟩)

theorem fresh_bin {av : Finset ℕ} {x y : ℕ} (c : Bool) (hx : avail av x) (hy : avail av y)
    (hxl : x < 2 ^ 64) (hyl : y < 2 ^ 64) : fresh av false (opN c x y) := by
  by_cases h0 : opN c x y = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : opN c x y = F64
    · exact Or.inl (Or.inr (Or.inl h1))
    · have hxy : ∀ {a : ℕ}, a ∈ av → ∀ {b : ℕ}, b ∈ av → fresh av false (opN c a b) := by
        intro a ha b hb
        by_cases hab : a = b
        · subst hab
          refine Or.inl (Or.inr (Or.inr ?_))
          cases c
          · show Nat.land a a ∈ av; rw [land_eq, Nat.and_self]; exact ha
          · show Nat.lor a a ∈ av; rw [lor_eq, Nat.or_self]; exact ha
        · by_cases h0' : opN c a b = 0
          · exact Or.inl (Or.inl h0')
          · by_cases h1' : opN c a b = F64
            · exact Or.inl (Or.inr (Or.inl h1'))
            · exact Or.inr (Or.inl ⟨rfl, a, ha, b, hb, hab, c, rfl, h0', h1'⟩)
      rcases hx with rfl | rfl | hxm
      · cases c
        · exact absurd (by show Nat.land 0 y = 0; rw [land_eq, Nat.zero_and]) h0
        · refine Or.inl ?_; show avail av (Nat.lor 0 y); rw [lor_eq, Nat.zero_or]; exact hy
      · cases c
        · refine Or.inl ?_; show avail av (Nat.land F64 y); rw [land_eq, land_F64 hyl]; exact hy
        · exact absurd (by show Nat.lor F64 y = F64; rw [lor_eq, lor_F64 hyl]) h1
      · rcases hy with rfl | rfl | hym
        · cases c
          · exact absurd (by show Nat.land x 0 = 0; rw [land_eq, Nat.and_zero]) h0
          · refine Or.inl ?_; show avail av (Nat.lor x 0); rw [lor_eq, Nat.or_zero]; exact Or.inr (Or.inr hxm)
        · cases c
          · refine Or.inl ?_; show avail av (Nat.land x F64); rw [land_eq, Nat.and_comm, land_F64 hxl]
            exact Or.inr (Or.inr hxm)
          · exact absurd (by show Nat.lor x F64 = F64; rw [lor_eq, Nat.or_comm, lor_F64 hxl]) h1
        · exact hxy hxm hym

theorem gate_step2 {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (hN : W.length = 64)
    (av : Finset ℕ) (hinv : ∀ i, avail av (beh W i)) (g : Gate) (hg : okGate g) :
    ∃ z, beh (W.map (fun w => step w g)) L = z ∧
      ((g.op = GateOp.not ∧ fresh av true z) ∨ (g.op ≠ GateOp.not ∧ fresh av false z)) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_hi hN
  have hbl := beh_lt hN
  have hF1 : ∀ r, r < 64 → F64.testBit r = true := fun r hr => by rw [testBit_F64]; simp [hr]
  have hF0 : ∀ r, 64 ≤ r → F64.testBit r = false := fun r hr => by rw [testBit_F64]; simp; omega
  have hcA : GateOp.and ≠ GateOp.not := fun h => GateOp.noConfusion h
  have hcO : GateOp.or ≠ GateOp.not := fun h => GateOp.noConfusion h
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · exact ⟨F64, beh_new hl hN _ F64 (fun r => ⟨fun hr => by simp [hF1 r hr, GateOp.eval], hF0 r⟩),
        Or.inr ⟨hcA, Or.inl (Or.inr (Or.inl rfl))⟩⟩
    · exact ⟨0, beh_new hl hN _ 0 (fun r => ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩),
        Or.inr ⟨hcO, Or.inl (Or.inl rfl)⟩⟩
    · exact ⟨F64, beh_new hl hN _ F64 (fun r => ⟨fun hr => by simp [hF1 r hr, GateOp.eval], hF0 r⟩),
        Or.inl ⟨rfl, Or.inl (Or.inr (Or.inl rfl))⟩⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · exact ⟨beh W i, beh_new hl hN _ _ (fun r => ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩),
        Or.inr ⟨hcA, Or.inl (hinv i)⟩⟩
    · exact ⟨beh W i, beh_new hl hN _ _ (fun r => ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩),
        Or.inr ⟨hcO, Or.inl (hinv i)⟩⟩
    · refine ⟨F64 ^^^ beh W i, beh_new hl hN _ _ (fun r => ⟨fun hr => by
          simp [Nat.testBit_xor, hF1 r hr, beh_testBit, GateOp.eval],
        fun hr => by simp [Nat.testBit_xor, hF0 r hr, hi i r hr]⟩), Or.inl ⟨rfl, ?_⟩⟩
      exact fresh_not (hinv i)
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, beh_new hl hN _ _ (fun r => ⟨fun _ => by simp [beh_testBit, GateOp.eval],
        fun hr => by simp [hi i r hr]⟩), Or.inr ⟨hcA, ?_⟩⟩
      exact fresh_bin false (hinv i) (hinv j) (hbl i) (hbl j)
    · refine ⟨beh W i ||| beh W j, beh_new hl hN _ _ (fun r => ⟨fun _ => by simp [beh_testBit, GateOp.eval],
        fun hr => by simp [hi i r hr, hi j r hr]⟩), Or.inr ⟨hcO, ?_⟩⟩
      exact fresh_bin true (hinv i) (hinv j) (hbl i) (hbl j)
    · refine ⟨F64 ^^^ beh W i, beh_new hl hN _ _ (fun r => ⟨fun hr => by
          simp [Nat.testBit_xor, hF1 r hr, beh_testBit, GateOp.eval],
        fun hr => by simp [Nat.testBit_xor, hF0 r hr, hi i r hr]⟩), Or.inl ⟨rfl, ?_⟩⟩
      exact fresh_not (hinv i)
  | _ :: _ :: _ :: _, h => simp at h

theorem avail_mono {av av' : Finset ℕ} {x : ℕ} (h : avail av x) (hs : av ⊆ av') : avail av' x := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (hs h))

theorem to_build2 (gs : List Gate) (hg : ∀ g ∈ gs, okGate g) :
    ∀ (L : ℕ) (W : List (List Bool)) (t : ℕ) (av : Finset ℕ), (∀ w ∈ W, w.length = L) →
      W.length = 64 → cntN gs ≤ t → (∀ i, avail av (beh W i)) →
      ∀ o, beh (stepAll gs W) o = TT → build2 TT gs.length t av := by
  induction gs with
  | nil =>
    intro L W t av _ _ _ hinv o ho
    have h := hinv o
    rw [show beh W o = TT from ho] at h
    rcases h with h0 | h1 | hm
    · exact absurd h0 (by decide +kernel)
    · exact absurd h1 (by decide +kernel)
    · exact hm
  | cons g gs ih =>
    intro L W t av hl hN hc hinv o ho
    have hgs : ∀ g' ∈ gs, okGate g' := fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = 64 := by simp [hN]
    have ho' : beh (stepAll gs (W.map (fun w => step w g))) o = TT := ho
    obtain ⟨z, hzdef, hf⟩ := gate_step2 hl hN av hinv g (hg g List.mem_cons_self)
    have hnew : ∀ av' : Finset ℕ, av ⊆ av' → avail av' z →
        ∀ i, avail av' (beh (W.map (fun w => step w g)) i) := by
      intro av' hsub hz i
      by_cases hiL : i = L
      · rw [hiL, hzdef]; exact hz
      · rw [beh_old hl g hiL]; exact avail_mono (hinv i) hsub
    have hskip : ∀ t2, cntN gs ≤ t2 → avail av z → build2 TT gs.length t2 av := fun t2 hc2 hz =>
      ih hgs (L + 1) _ t2 av hl' hN' hc2 (hnew av (subset_refl _) hz) o ho'
    have hadd : ∀ t2, cntN gs ≤ t2 → build2 TT gs.length t2 (insert z av) := fun t2 hc2 =>
      ih hgs (L + 1) _ t2 (insert z av) hl' hN' hc2
        (hnew _ (Finset.subset_insert _ _) (Or.inr (Or.inr (Finset.mem_insert_self _ _)))) o ho'
    rw [List.length_cons]
    rcases hf with ⟨hgn, ha | ⟨hb, _⟩ | ⟨_, a, ha, hz, hok⟩⟩ |
      ⟨hgn, ha | ⟨_, a, ha, d, hd, had, c, hz, hok⟩ | ⟨hb, _⟩⟩
    · rw [cntN_cons_not gs hgn] at hc
      exact Or.inl (hskip t (by omega) ha)
    · cases hb
    · rw [cntN_cons_not gs hgn] at hc
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      subst hz
      exact Or.inr (Or.inr ⟨t', rfl, a, ha, hok, hadd t' (by omega)⟩)
    · rw [cntN_cons_other gs hgn] at hc
      exact Or.inl (hskip t hc ha)
    · rw [cntN_cons_other gs hgn] at hc
      subst hz
      exact Or.inr (Or.inl ⟨a, ha, d, hd, had, c, hok, hadd t hc⟩)
    · cases hb
end Bridge

section Main

def DWN : ℕ := 0xfffffffffffffffafffffffffffffff0ffffffffffffffaaffffffffffffff88ffffffffffffff00fffffffffffffafafffffffffffff0f0ffffffffffffccccffffffffffffcc88ffffffffffffcc00ffffffffffffaaaaffffffffffff8888ffffffffffff0000fffffffffffafffafffffffffffaff00fffffffffff0fff0fffffffffff0ff00ffffffffffccff88ffffffffffccff00ffffffffffc8ffc8ffffffffffc0ffc0ffffffffffaaffaaffffffffffaacc88ffffffffff88ff88ffffffffff00ff00ffffffffff00cc00ffffffffff000000fffffffffafafafafffffffffafa0000fffffffff0f0f0f0fffffffff0f00000ffffffffeeeeeeeeffffffffeeee0000ffffffffccccccccffffffffcccccc88ffffffffcccccc00ffffffffcccc8888ffffffffcccc0000ffffffffccc8ccc8ffffffffccc0ccc0ffffffffcc88cc88ffffffffcc00cc00ffffffffc8c8c8c8ffffffffc0c0c0c0ffffffffaaaaaaaaffffffffaaaa8888ffffffffaaaa0000ffffffff88888888ffffffff88880000ffffffff88008800ffffffff80808080ffffffff00000000fffffffafffffffafffffff0fffffff0ffffffccffffff00ffffffccff00ff00ffffffaaffffffaaffffff88ffffff88ffffff37ffffff00ffffff00ffffff00ffffff00ffffcc00ffffff00ffccff00ffffff00ff00ff00ffffff00cccccc00fffffafafffffafafffffafaffff0000fffff0f0fffff0f0ffffeeeeffffeeeeffffeeeeffffeeaaffffeeeeffffaaaaffffeeaaffffeeaaffffee00ffffee00ffffccccffffccccffffccccffffccc8ffffccccffffccc0ffffccccffffcc88ffffccccffffcc00ffffccccffffc8c8ffffccccffffc0c0ffffccccffff8888ffffccccffff0000ffffccccff00cc00ffffccccccccccccffffcccc00000000ffffccc8ffffccc8ffffcc88ffffcc88ffffcc00ffffcc00ffffc8c8ffffc8c8ffffbfbfffffaaaaffffaaaaffffaaaaffffaaaaffffaa00ffffaaaaffff8888ffffaaaaffff0000ffffaaaaeeeeaaaaffffaaaacccc8888ffffaaaaaaaaaaaaffffaaaa00000000ffff8888ffff8888ffff8888cccc8888ffff888888888888ffff3737ffff0000ffff0000ffff0000ffff0000cccc0000ffff000000000000fffafffafffafffafffafffaff00ff00fffafffaccc8ccc8fffaffaafffaffaafffaff00fffaff00fffaccc8fffaccc8fff8fff8fff8fff8fff0fff0fff0fff0fff0fff0ff00ff00fff0ff00fff0ff00ffeeffaaffeeffaaffeeff00ffeeff00ffccffccffccffccffccffccffccff00ffccffccff00ff00ffccffccccccccccffccff88ffccff88ffccff00ffccff00ffccccccffccccccffc8ffc8ffc8ffc8ffc0ffc0ffc0ffc0ffaaffaaffaaffaaffaaffaaff00ff00ffaaff88ffaaff88ffaaff00ffaaff00ffaaeeaaffaaeeaaffaacc88ffaacc88ffaaaaaaffaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff88ff88ff00ff00ff88ff00ff88ff00ff888888ff888888ff80ff80ff80ff80ff00ff00ff00ff00ff00ff00ff00cc00ff00ff00cc00cc00ff00ff0000000000ff00cc00ff00cc00ff000000ff000000fefefefefefefefefefefefefefeccccfefefefeccccccccfefefefe00000000fefeccccfefeccccfefe0000fefe0000fefafefafefafefafe00fe00fe00fe00fcfcfcfcfcfcfcfcfcfcfcfcccccccccfcfcccccfcfcccccfcf0fcf0fcf0fcf0fc00fc00fc00fc00fafafafafafafafafafafafafafafaf0fafafafafafafaaafafafafafafafa00fafafafafafaf8f8fafafafafafaf0f0fafafafafafaeaeafafafafafafac8c8fafafafafafac800fafafafafafa0000fafafafaf0f0f0f0fafafafac8c8c8c8fafafafaaaaaaaaafafafafa00000000fafaf8f8fafaf8f8fafaf0f0fafaf0f0fafac8c8fafac8c8fafaaaaafafaaaaafafa8888fafa8888fafa3232fafa0000fafa0000fafa0000faf0faf0faf0faf0faaafaaafaaafaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f8f0f0f8f8f0f0f8f88888f8f88888f8f0f8f0f8f0f8f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f000000000f0f00000f0f00000f000f000f000f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaeeeeeeeeeeeecccceeeeeeeeeeeeaaaaeeeeeeeeeeaaeeaaeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeaaeeeeeeaaeeeeee00eeeeee00eeeecccceeeecccceeeeaaaaeeeeaaaaeeee0000eeee0000eeeaeeeaeeeaeeeaeecceecceecceecceeaaeeaaeeaaeeaaee00ee00ee00ee00ececececececececeaeaeaeaeaeaeaeaccccccccccccccccccccccccccccccc8ccccccccccccccc0cccccccccccccc88cccccccccccccc00ccccccccccccc8c8ccccccccccccc0c0cccccccccccc8888cccccccccccc0000ccccccccccc8ccc8ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0cccccccc88888888cccccccc00000000ccccccc8ccccccc8cccccc88cccccc88cccccc00cccccc00ccccc8c8ccccc8c8cccc8888cccc8888cccc888888888888cccc0000cccc0000ccc8ccc8ccc8ccc8ccc8ccc8cc00cc00ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc88cc88cc00cc00cc888888cc888888cc880000cc880000cc00cc00cc00cc00c8c8c8c8c8c8c8c8c8c8c8c800000000c8c88888c8c88888c0c0c0c0c0c0c0c0bfbfbfbfbfbfbfbfbfaabfaabfaabfaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaa00aa00aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa88008800aaaaaaaa00000000aaaa8888aaaa8888aaaa888888888888aaaa0000aaaa0000aa88aa88aa88aa88aa888888aa888888aa00aa00aa00aa00a8a8a8a8a8a8a8a8a8a88888a8a88888a0a0a0a0a0a0a0a08c8c8c8c8c8c8c8c88888888888888888888888800000000888800008888000088008800880088008080808080808080373737373737373737373737000000003700370037003700333337373333373732323232323232320505373705053737050505053737373705050505050537ff05050505050537370000373700003737

def el (i : ℕ) : ℕ := Nat.mod (Nat.shiftRight DWN (Nat.mul 64 i)) 0x10000000000000000

def mapEl (ws : List ℕ) : List ℕ := List.rec (motive := fun _ => List ℕ) [] (fun w _ ih => el w :: ih) ws

def decK (q : List ℕ) : List ℕ := List.rec (motive := fun _ => List ℕ) [] (fun t ws _ => t :: mapEl ws) q

def mapK (Q : List (List ℕ)) : List (List ℕ) := List.rec (motive := fun _ => List (List ℕ)) [] (fun q _ ih => decK q :: ih) Q

def INP : List ℕ := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def f (x : Fin 6 → Bool) : Bool := (361850981887360955 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

theorem hX_len : X64.length = 64 := by simp [X64, rows64]
theorem hX_wlen : ∀ w ∈ X64, w.length = 6 := by simp [X64, oneRow]
theorem hINP_nd : INP.Nodup := by decide +kernel
theorem hINP_lt : ∀ w ∈ INP, w < 2 ^ 64 := by decide +kernel
theorem hINP_cov : (List.range 6).all (fun i => INP.contains (beh X64 i)) = true := by decide +kernel
theorem hGOAL_eq : enc (rows64.map f) = TT := by decide +kernel

def ROOTS : List (List ℕ) := (INP.sublists.filter (fun l => keepV [] [] 0 12 2 (mkL l) (tabs (mkL l)) (oneTwo (mkL l)))).map (fun l => 2 :: l)

def S11_0 : List (List ℕ × List (List ℕ)) := [(decK [2,25,33,71,95,143,181,231], mapK [[2,14,33,71,95,143,181,231], [2,16,33,71,95,143,181,231], [2,19,33,71,95,143,181,231], [2,22,33,71,95,143,181,231], [2,25,33,71,95,143,181,231]]), (decK [2,33,55,71,95,143,181,231], mapK [[2,33,36,71,95,143,181,231], [2,33,40,71,95,143,181,231], [2,33,40,71,95,181,231], [2,33,48,71,95,143,181,231], [2,33,55,71,95,143,181,231]]), (decK [2,33,71,95,124,143,181,231], mapK [[2,33,71,89,95,143,181,231], [2,33,71,90,95,143,181,231], [2,33,71,91,95,143,181,231], [2,33,71,92,95,143,181,231], [2,33,71,95,124,143,181,231]]), (decK [2,33,71,95,143,166,181,231], mapK [[2,33,71,95,129,143,181,231], [2,33,71,95,138,143,181,231], [2,33,71,95,140,143,181,231], [2,33,71,95,143,157,181,231], [2,33,71,95,143,166,181,231]]), (decK [2,33,71,95,143,181,216,231], mapK [[2,33,71,95,143,171,181,231], [2,33,71,95,143,179,181,231], [2,33,71,95,143,181,193,231], [2,33,71,95,143,181,210,231], [2,33,71,95,143,181,216,231]]), (decK [2,33,71,95,143,181,231,258], mapK [[2,33,71,95,143,181,223,231], [2,33,71,95,143,181,231,238], [2,33,71,95,143,181,231,249], [2,33,71,95,143,181,231,253], [2,33,71,95,143,181,231,258]])]

def C11_0 : List (List ℕ) := flatB S11_0

def M11_0 : List (List ℕ) := [[76], [76, 140, 137, 133, 13], [76, 140, 133, 13], [140, 133, 13, 137, 76], [76, 136], [138, 70, 11, 131], [74, 138, 131, 11], [74, 42], [138, 11, 131], [74], [70, 134], [70, 134, 131, 7], [134, 66, 131, 7, 133], [70, 134, 131, 7], [134, 70, 148], [70, 134, 131, 7], [70, 131, 134, 7], [70, 134, 131, 7], [70, 134], [70, 134, 131, 7], [70, 134, 131, 7], [70, 131, 134, 7], [134, 196], [38, 194, 134], [134, 131, 7], [134, 131, 7], [38, 70], [38, 70], [38, 70], [38]]

def S11_1 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,95,181,223,231], mapK [[2,33,71,95,143,181,231,270], [2,33,71,95,143,181,270], [2,33,71,95,157,181,231], [2,33,71,95,171,181,231], [2,33,71,95,181,223,231]]), (decK [2,33,95,143,181,210,231], mapK [[2,33,71,95,181,231,258], [2,33,71,124,143,181,231], [2,33,95,143,181,210,231]])]

def C11_1 : List (List ℕ) := flatB S11_1

def M11_1 : List (List ℕ) := [[134, 70], [70], [38], [70, 38], [70], [22], [0], [98]]

def W11 : List (List ℕ × List (List ℕ)) := S11_0 ++ (S11_1)

def S10_0 : List (List ℕ × List (List ℕ)) := [(decK [2,13,33,71,95,143,181,231], mapK [[2,10,14,33,71,95,143,181,231], [2,11,14,33,71,95,143,181,231], [2,12,14,33,71,95,143,181,231], [2,13,14,33,71,95,143,181,231], [2,13,33,71,95,143,181,231]]), (decK [2,14,33,36,71,95,143,181,231], mapK [[2,14,16,33,71,95,143,181,231], [2,14,19,33,71,95,143,181,231], [2,14,22,33,71,95,143,181,231], [2,14,25,33,71,95,143,181,231], [2,14,33,36,71,95,143,181,231]]), (decK [2,14,33,71,89,95,143,181,231], mapK [[2,14,33,40,71,95,143,181,231], [2,14,33,40,71,95,181,231], [2,14,33,48,71,95,143,181,231], [2,14,33,55,71,95,143,181,231], [2,14,33,71,89,95,143,181,231]]), (decK [2,14,33,71,95,124,143,181,231], mapK [[2,14,33,71,90,95,143,181,231], [2,14,33,71,91,95,143,181,231], [2,14,33,71,92,95,143,181,231], [2,14,33,71,95,100,143,181,231], [2,14,33,71,95,124,143,181,231]]), (decK [2,14,33,71,95,143,157,181,231], mapK [[2,14,33,71,95,129,143,181,231], [2,14,33,71,95,138,143,181,231], [2,14,33,71,95,140,143,181,231], [2,14,33,71,95,143,148,181,231], [2,14,33,71,95,143,157,181,231]]), (decK [2,14,33,71,95,143,181,193,231], mapK [[2,14,33,71,95,143,166,181,231], [2,14,33,71,95,143,171,181,231], [2,14,33,71,95,143,179,181,231], [2,14,33,71,95,143,181,185,231], [2,14,33,71,95,143,181,193,231]])]

def C10_0 : List (List ℕ) := flatB S10_0

def M10_0 : List (List ℕ) := [[144, 257], [144, 257], [129, 272, 17], [136, 257], [140, 68, 5], [144, 257], [144, 257], [384, 144, 1], [144, 257, 264], [132, 256, 1], [144, 257, 132], [84, 145, 66], [272, 17], [132, 144], [132, 257, 264], [136, 257], [384, 12, 1], [136, 256, 1], [136, 257], [136, 257], [136, 256, 1], [136, 257], [136, 257], [136, 257], [136, 257], [136, 257], [136, 257], [136, 257], [257, 264], [264, 9]]

def S10_1 : List (List ℕ × List (List ℕ)) := [(decK [2,14,33,71,95,143,181,231,238], mapK [[2,14,33,71,95,143,181,210,231], [2,14,33,71,95,143,181,216,231], [2,14,33,71,95,143,181,223,231], [2,14,33,71,95,143,181,231,235], [2,14,33,71,95,143,181,231,238]]), (decK [2,14,33,71,95,143,181,235], mapK [[2,14,33,71,95,143,181,231,249], [2,14,33,71,95,143,181,231,253], [2,14,33,71,95,143,181,231,258], [2,14,33,71,95,143,181,231,270], [2,14,33,71,95,143,181,235]]), (decK [2,14,33,71,95,181,223,231], mapK [[2,14,33,71,95,143,181,270], [2,14,33,71,95,148,181,231], [2,14,33,71,95,157,181,231], [2,14,33,71,95,171,181,231], [2,14,33,71,95,181,223,231]]), (decK [2,14,33,95,143,181,231,249], mapK [[2,14,33,71,95,181,231,258], [2,14,33,71,100,143,181,231], [2,14,33,71,124,143,181,231], [2,14,33,95,143,181,210,231], [2,14,33,95,143,181,231,249]]), (decK [2,16,33,71,124,143,181,231], mapK [[2,14,71,89,95,143,181,231], [2,14,71,95,124,143,181,231], [2,14,71,124,143,181,231], [2,16,33,71,95,157,181,231], [2,16,33,71,124,143,181,231]]), (decK [2,22,33,71,89,95,143,181,231], mapK [[2,18,33,71,95,143,181,231], [2,19,33,71,124,143,181,231], [2,21,33,71,95,143,181,231], [2,22,33,55,71,95,143,181,231], [2,22,33,71,89,95,143,181,231]])]

def C10_1 : List (List ℕ) := flatB S10_1

def M10_1 : List (List ℕ) := [[68, 257], [264, 9], [264, 9], [72], [72], [68, 128], [68], [68], [260, 72, 12, 132], [76, 128], [140], [76, 128], [76, 128], [76, 128], [136, 132, 12], [44], [76, 128], [72, 128], [36, 128], [32], [68, 5, 132], [68, 128], [0], [72, 136, 129, 9, 68], [72, 136, 129, 9], [76, 136, 129, 9], [72, 136, 129, 9], [76, 136, 129, 9], [132, 144, 5], [257, 132, 264]]

def S10_2 : List (List ℕ × List (List ℕ)) := [(decK [2,22,33,71,95,181,231,258], mapK [[2,22,33,71,95,143,181,231,249], [2,22,33,71,95,143,231,270], [2,22,33,71,95,143,270], [2,22,33,71,95,157,181,231], [2,22,33,71,95,181,231,258]]), (decK [2,25,33,40,71,95,181,231], mapK [[2,22,33,71,124,143,181,231], [2,24,33,71,95,143,181,210,231], [2,24,33,71,95,143,181,231], [2,24,33,95,143,181,210,231], [2,25,33,40,71,95,181,231]]), (decK [2,25,33,71,95,157,181,231], mapK [[2,25,33,71,95,143,181,231,270], [2,25,33,71,95,143,181,238], [2,25,33,71,95,143,181,270], [2,25,33,71,95,156,181,231], [2,25,33,71,95,157,181,231]]), (decK [2,25,33,71,124,143,181,231], mapK [[2,25,33,71,95,171,181,231], [2,25,33,71,95,181,223,231], [2,25,33,71,95,181,231,258], [2,25,33,71,114,143,181,231], [2,25,33,71,124,143,181,231]]), (decK [2,29,33,71,95,143,181,231], mapK [[2,25,33,95,143,181,210,231], [2,27,33,71,95,143,181,231], [2,27,33,71,95,143,181,231,249], [2,28,33,71,95,143,181,231], [2,29,33,71,95,143,181,231]]), (decK [2,33,36,71,95,157,181,231], mapK [[2,29,33,71,95,181,231,258], [2,30,33,71,95,143,181,231], [2,30,33,71,95,143,181,231,270], [2,30,33,71,95,143,181,270], [2,33,36,71,95,157,181,231]])]

def C10_2 : List (List ℕ) := flatB S10_2

def M10_2 : List (List ℕ) := [[68, 136], [140, 129], [76, 69], [76, 69], [44, 37, 13], [72, 136, 129, 9], [320, 68, 1, 384], [76, 192, 66, 133], [192, 36, 34], [84, 144, 17], [12], [72, 136, 68, 9], [140, 129, 9], [76, 136, 9], [76, 136, 9], [76, 136, 9], [140, 9, 129], [44], [76, 136, 9], [72, 136, 129, 9], [196, 36, 65, 33], [76, 136, 129, 9], [72, 68, 65], [76, 136, 9], [76, 136, 9], [44], [76, 136, 129, 9], [12, 1, 64, 264], [140, 129, 9], [74, 136, 9]]

def S10_3 : List (List ℕ × List (List ℕ)) := [(decK [2,33,39,71,95,143,181,231], mapK [[2,33,36,71,95,181,231,258], [2,33,36,71,124,143,181,231], [2,33,36,71,129,143,181,231], [2,33,39,71,95,124,143,181,231], [2,33,39,71,95,143,181,231]]), (decK [2,33,40,71,95,124,181,231], mapK [[2,33,39,71,124,143,181,231], [2,33,40,55,71,95,181,231], [2,33,40,71,75,95,181,231], [2,33,40,71,89,95,181,231], [2,33,40,71,95,124,181,231]]), (decK [2,33,40,71,95,181,231,270], mapK [[2,33,40,71,95,157,181,231], [2,33,40,71,95,181,193,231], [2,33,40,71,95,181,210,231], [2,33,40,71,95,181,231,249], [2,33,40,71,95,181,231,270]]), (decK [2,33,40,95,181,210,231], mapK [[2,33,40,71,95,181,241], [2,33,40,71,95,181,270], [2,33,40,71,124,143,181,231], [2,33,40,71,124,181,231], [2,33,40,95,181,210,231]]), (decK [2,33,48,55,71,95,143,181,231], mapK [[2,33,44,71,95,143,181,231], [2,33,44,71,95,157,181,231], [2,33,44,71,95,181,231], [2,33,45,71,95,181,231], [2,33,48,55,71,95,143,181,231]]), (decK [2,33,48,71,95,143,270], mapK [[2,33,48,71,89,95,143,181,231], [2,33,48,71,95,143,181,231,249], [2,33,48,71,95,143,210,231], [2,33,48,71,95,143,231,270], [2,33,48,71,95,143,270]])]

def C10_3 : List (List ℕ) := flatB S10_3

def M10_3 : List (List ℕ) := [[42], [136, 64, 9, 129], [72, 9, 136], [130, 264, 9, 288], [74, 136], [136, 68], [82], [72, 66, 136, 65, 9], [66, 136], [74, 136, 129, 9], [74, 136, 9], [136, 9, 129, 34, 10], [34, 130, 3], [34, 72], [10, 136, 72, 3, 34], [42, 74, 67, 11], [74, 67, 11], [72, 136, 129, 9], [72, 40], [98, 18, 35], [74, 128], [74, 128], [42], [42, 74, 67, 11], [18], [258], [10, 3], [10, 128], [10, 130], [74]]

def S10_4 : List (List ℕ × List (List ℕ)) := [(decK [2,33,50,71,95,143,181,231], mapK [[2,33,48,71,95,157,181,231], [2,33,48,71,95,181,231,258], [2,33,48,71,124,143,181,231], [2,33,50,71,95,143,181,193,231], [2,33,50,71,95,143,181,231]]), (decK [2,33,55,71,95,143,181,216,231], mapK [[2,33,52,71,95,181,231], [2,33,55,71,95,124,143,181,231], [2,33,55,71,95,143,181,193,231], [2,33,55,71,95,143,181,202,231], [2,33,55,71,95,143,181,216,231]]), (decK [2,33,55,71,95,157,181,231], mapK [[2,33,55,71,95,143,181,223,231], [2,33,55,71,95,143,181,231,270], [2,33,55,71,95,143,181,249], [2,33,55,71,95,143,181,270], [2,33,55,71,95,157,181,231]]), (decK [2,33,55,71,124,143,181,231], mapK [[2,33,55,71,95,164,181,231], [2,33,55,71,95,171,181,231], [2,33,55,71,95,181,223,231], [2,33,55,71,95,181,231,258], [2,33,55,71,124,143,181,231]]), (decK [2,33,59,71,95,181,231], mapK [[2,33,55,95,143,181,210,231], [2,33,56,71,95,143,181,231], [2,33,57,71,95,143,181,231], [2,33,59,71,95,143,181,231], [2,33,59,71,95,181,231]]), (decK [2,33,71,72,95,143,181,231], mapK [[2,33,59,71,95,181,231,258], [2,33,63,71,95,143,181,231], [2,33,63,71,95,143,181,231,270], [2,33,63,71,95,143,181,270], [2,33,71,72,95,143,181,231]])]

def C10_4 : List (List ℕ) := flatB S10_4

def M10_4 : List (List ℕ) := [[10, 136, 129], [10, 3], [136, 9, 129], [257, 9, 264], [136, 130, 10], [74, 11, 67], [130, 136], [258, 136], [66], [10], [10], [66, 10], [66, 10], [10, 130], [74], [66], [74], [10, 130], [34], [72], [34], [74], [74, 11], [74], [42], [42], [11, 66], [10], [138], [132, 70, 129, 5]]

def S10_5 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,75,95,181,231], mapK [[2,33,71,73,95,143,181,231], [2,33,71,74,89,95,181,231], [2,33,71,74,95,181,231], [2,33,71,75,95,143,181,231], [2,33,71,75,95,181,231]]), (decK [2,33,71,83,95,143,181,231], mapK [[2,33,71,76,95,143,181,231], [2,33,71,78,89,95,143,181,231], [2,33,71,79,95,143,181,231], [2,33,71,80,95,143,181,231], [2,33,71,83,95,143,181,231]]), (decK [2,33,71,89,95,143,181,223,231], mapK [[2,33,71,84,95,143,181,231], [2,33,71,89,95,124,143,181,231], [2,33,71,89,95,143,181,193,231], [2,33,71,89,95,143,181,216,231], [2,33,71,89,95,143,181,223,231]]), (decK [2,33,71,89,95,181,223,231], mapK [[2,33,71,89,95,143,181,231,270], [2,33,71,89,95,143,181,270], [2,33,71,89,95,157,181,231], [2,33,71,89,95,171,181,231], [2,33,71,89,95,181,223,231]]), (decK [2,33,71,91,95,181,231,258], mapK [[2,33,71,89,95,181,231,258], [2,33,71,89,124,143,181,231], [2,33,71,90,124,143,181,231], [2,33,71,91,95,157,181,231], [2,33,71,91,95,181,231,258]]), (decK [2,33,71,95,112,143,181,231], mapK [[2,33,71,91,124,143,181,231], [2,33,71,92,124,143,181,231], [2,33,71,95,102,143,181,231], [2,33,71,95,107,143,181,231], [2,33,71,95,112,143,181,231]])]

def C10_5 : List (List ℕ) := flatB S10_5

def M10_5 : List (List ℕ) := [[70, 130, 3], [66, 132], [38, 70, 67, 7], [70, 132, 5], [38, 76], [70, 130, 3], [258, 257, 130], [132, 129, 5, 66, 6], [74, 134, 3], [70], [70, 128], [260, 130, 1], [260, 66, 1], [258, 260], [258], [6, 258, 130], [134], [66, 132], [66, 134], [134], [38], [132, 68], [68, 132, 129, 5], [70, 132, 129], [38, 33], [132, 64, 129, 5], [132, 68, 129, 5], [70, 132, 129, 5], [132, 70, 80, 129, 5], [70, 132, 129, 5]]

def S10_6 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,95,124,157,181,231], mapK [[2,33,71,95,124,143,181,210,231], [2,33,71,95,124,143,181,231,249], [2,33,71,95,124,143,181,231,270], [2,33,71,95,124,143,181,270], [2,33,71,95,124,157,181,231]]), (decK [2,33,71,95,125,181,231], mapK [[2,33,71,95,124,171,181,231], [2,33,71,95,124,178,181,231], [2,33,71,95,124,181,223,231], [2,33,71,95,124,181,231,258], [2,33,71,95,125,181,231]]), (decK [2,33,71,95,139,181,210,231], mapK [[2,33,71,95,126,181,231], [2,33,71,95,127,143,181,231], [2,33,71,95,128,143,181,231], [2,33,71,95,138,157,181,231], [2,33,71,95,139,181,210,231]]), (decK [2,33,71,95,143,157,181,270], mapK [[2,33,71,95,139,181,231], [2,33,71,95,141,181,231], [2,33,71,95,141,181,231,249], [2,33,71,95,143,151,181,231], [2,33,71,95,143,157,181,270]]), (decK [2,33,71,95,143,181,186,231], mapK [[2,33,71,95,143,160,181,231], [2,33,71,95,143,163,181,231], [2,33,71,95,143,180,181,231,249], [2,33,71,95,143,181,185,231], [2,33,71,95,143,181,186,231]]), (decK [2,33,71,95,143,181,193,231,238], mapK [[2,33,71,95,143,181,187,231], [2,33,71,95,143,181,190,231], [2,33,71,95,143,181,193,210,231], [2,33,71,95,143,181,193,215,231], [2,33,71,95,143,181,193,231,238]])]

def C10_6 : List (List ℕ) := flatB S10_6

def M10_6 : List (List ℕ) := [[66, 384, 260, 1], [66, 132], [6, 1, 64, 260, 132], [134, 129], [70, 132, 129, 5], [70, 132, 129, 5], [132, 68, 129, 5, 66], [134, 129, 5], [38], [38, 70, 67, 7], [38, 70, 67, 7], [70, 146, 3], [70, 130, 3], [70, 67], [34, 194, 3], [38, 67, 70, 7], [38, 70, 67, 7], [34, 68], [70, 132, 129, 5], [134, 129], [98, 134, 3], [70, 130, 3], [6, 3, 66], [132, 131, 6], [38, 132, 5], [38, 132, 129, 5], [134, 7, 129, 34], [257, 34, 384, 288, 260], [260, 1, 2], [132, 6, 1, 260]]

def S10_7 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,95,143,181,193,231,272], mapK [[2,33,71,95,143,181,193,231,249], [2,33,71,95,143,181,193,231,253], [2,33,71,95,143,181,193,231,258], [2,33,71,95,143,181,193,231,270], [2,33,71,95,143,181,193,231,272]]), (decK [2,33,71,95,143,181,210,231,270], mapK [[2,33,71,95,143,181,193,270], [2,33,71,95,143,181,199,231], [2,33,71,95,143,181,200,231], [2,33,71,95,143,181,202,231], [2,33,71,95,143,181,210,231,270]]), (decK [2,33,71,95,143,181,223,231,249], mapK [[2,33,71,95,143,181,210,270], [2,33,71,95,143,181,215,231], [2,33,71,95,143,181,216,231,249], [2,33,71,95,143,181,218,231], [2,33,71,95,143,181,223,231,249]]), (decK [2,33,71,95,143,181,231,251], mapK [[2,33,71,95,143,181,226,231], [2,33,71,95,143,181,231,239], [2,33,71,95,143,181,231,245], [2,33,71,95,143,181,231,249,270], [2,33,71,95,143,181,231,251]]), (decK [2,33,71,95,143,181,231,276], mapK [[2,33,71,95,143,181,231,252], [2,33,71,95,143,181,231,270,275], [2,33,71,95,143,181,231,272], [2,33,71,95,143,181,231,275], [2,33,71,95,143,181,231,276]]), (decK [2,33,71,95,143,181,238,270], mapK [[2,33,71,95,143,181,231,278], [2,33,71,95,143,181,235], [2,33,71,95,143,181,236], [2,33,71,95,143,181,238,249], [2,33,71,95,143,181,238,270]])]

def C10_7 : List (List ℕ) := flatB S10_7

def M10_7 : List (List ℕ) := [[130, 132, 64], [6, 1, 132], [6, 1, 132], [6, 132, 1, 260], [6, 1, 128, 260], [132, 129, 6], [35, 38], [98, 134, 3], [7, 131, 34], [34, 66, 6], [194, 134], [38, 128], [6], [6, 129, 132], [130], [6, 132, 129], [38], [6, 34, 132], [6, 34], [70, 34, 3], [38], [6, 33, 5], [6, 132, 3, 66], [38, 37, 70], [6, 68, 3], [70, 3], [38, 68], [38, 70, 67, 7], [38, 33], [38, 134, 3]]

def S10_8 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,95,143,181,249,258], mapK [[2,33,71,95,143,181,239], [2,33,71,95,143,181,241], [2,33,71,95,143,181,245], [2,33,71,95,143,181,249,253], [2,33,71,95,143,181,249,258]]), (decK [2,33,71,95,143,181,258,270], mapK [[2,33,71,95,143,181,249,270], [2,33,71,95,143,181,252], [2,33,71,95,143,181,253,270], [2,33,71,95,143,181,256], [2,33,71,95,143,181,258,270]]), (decK [2,33,71,95,148,181,231], mapK [[2,33,71,95,143,181,270,272], [2,33,71,95,143,181,270,275], [2,33,71,95,143,181,270,276], [2,33,71,95,143,181,270,278], [2,33,71,95,148,181,231]]), (decK [2,33,71,95,157,181,193,231], mapK [[2,33,71,95,149,181,231], [2,33,71,95,150,157,181,231], [2,33,71,95,154,181,231], [2,33,71,95,156,181,231], [2,33,71,95,157,181,193,231]]), (decK [2,33,71,95,157,181,231,249], mapK [[2,33,71,95,157,181,210,231], [2,33,71,95,157,181,216,231], [2,33,71,95,157,181,223,231], [2,33,71,95,157,181,226,231], [2,33,71,95,157,181,231,249]]), (decK [2,33,71,95,164,181,231], mapK [[2,33,71,95,157,181,231,270], [2,33,71,95,157,181,270], [2,33,71,95,158,181,231], [2,33,71,95,161,181,231], [2,33,71,95,164,181,231]])]

def C10_8 : List (List ℕ) := flatB S10_8

def M10_8 : List (List ℕ) := [[70, 34, 67, 7], [38, 70, 67, 7], [70, 67, 7], [34, 7], [38], [134, 7], [70, 34, 67, 7], [7, 132, 34], [38, 70, 67, 7], [7, 132, 34], [6, 132, 3, 66], [70], [6, 68, 3], [70, 3], [38, 68], [38, 70, 67, 7], [70, 67, 5], [38, 70, 67, 7], [38, 70, 67, 7], [132, 129, 5, 34, 6], [34, 128, 3], [6, 132, 129], [134, 129], [6, 129, 132], [38], [6, 132, 68, 3, 34], [68, 6], [38, 70, 67, 7], [70, 67, 7], [38]]

def S10_9 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,95,171,181,231,249], mapK [[2,33,71,95,169,181,231], [2,33,71,95,170,181,231], [2,33,71,95,171,181,193,231], [2,33,71,95,171,181,210,231], [2,33,71,95,171,181,231,249]]), (decK [2,33,71,95,181,193,226,231], mapK [[2,33,71,95,171,181,231,270], [2,33,71,95,171,181,270], [2,33,71,95,178,181,231], [2,33,71,95,181,193,223,231], [2,33,71,95,181,193,226,231]]), (decK [2,33,71,95,181,216,231,258], mapK [[2,33,71,95,181,193,231,258], [2,33,71,95,181,196,231], [2,33,71,95,181,210,223,231], [2,33,71,95,181,210,231,258], [2,33,71,95,181,216,231,258]]), (decK [2,33,71,95,181,223,231,253], mapK [[2,33,71,95,181,220,231], [2,33,71,95,181,223,226,231], [2,33,71,95,181,223,231,238], [2,33,71,95,181,223,231,249], [2,33,71,95,181,223,231,253]]), (decK [2,33,71,95,181,226,231], mapK [[2,33,71,95,181,223,231,258], [2,33,71,95,181,223,231,270], [2,33,71,95,181,223,231,278], [2,33,71,95,181,223,270], [2,33,71,95,181,226,231]]), (decK [2,33,71,95,181,231,258,278], mapK [[2,33,71,95,181,229,231], [2,33,71,95,181,231,241], [2,33,71,95,181,231,249,258], [2,33,71,95,181,231,258,270], [2,33,71,95,181,231,258,278]])]

def C10_9 : List (List ℕ) := flatB S10_9

def M10_9 : List (List ℕ) := [[38, 70, 67, 7], [38, 70, 67, 7], [132, 129, 5, 34, 6], [34, 194, 3, 134], [34, 70], [6, 132, 68, 3, 34], [70, 67], [38, 68], [132, 129, 5, 6], [132, 129, 5, 6], [6, 20, 18], [70, 67, 7], [162, 3, 134], [18, 3], [6, 3], [22, 70, 67, 7], [6, 132, 129], [6, 132, 3, 66], [70], [6, 68, 3], [70, 3], [6, 132, 68, 3], [70, 3], [70, 67], [68, 6], [70, 67, 7], [22], [22], [6, 20, 3, 18], [22, 3]]

def S10_10 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,95,181,241], mapK [[2,33,71,95,181,231,261], [2,33,71,95,181,231,267], [2,33,71,95,181,231,270,278], [2,33,71,95,181,231,278], [2,33,71,95,181,241]]), (decK [2,33,71,101,124,143,181,231], mapK [[2,33,71,95,181,249,258], [2,33,71,95,181,258,270], [2,33,71,95,181,270,278], [2,33,71,100,143,181,231], [2,33,71,101,124,143,181,231]]), (decK [2,33,71,114,143,181,231], mapK [[2,33,71,103,143,181,231], [2,33,71,104,124,143,181,231], [2,33,71,109,143,181,231], [2,33,71,111,124,143,181,231], [2,33,71,114,143,181,231]]), (decK [2,33,71,124,143,157,181,231], mapK [[2,33,71,124,129,143,181,231], [2,33,71,124,137,143,181,231], [2,33,71,124,138,143,181,231], [2,33,71,124,140,143,181,231], [2,33,71,124,143,157,181,231]]), (decK [2,33,71,124,143,181,193,231], mapK [[2,33,71,124,143,166,181,231], [2,33,71,124,143,171,181,231], [2,33,71,124,143,178,181,231], [2,33,71,124,143,179,181,231], [2,33,71,124,143,181,193,231]]), (decK [2,33,71,124,143,181,231,238], mapK [[2,33,71,124,143,181,210,231], [2,33,71,124,143,181,216,231], [2,33,71,124,143,181,218,231], [2,33,71,124,143,181,223,231], [2,33,71,124,143,181,231,238]])]

def C10_10 : List (List ℕ) := flatB S10_10

def M10_10 : List (List ℕ) := [[22], [22], [6, 3], [6], [38, 22], [22], [70, 22], [6], [38, 68], [68, 132, 129, 5], [38, 70, 67, 7], [132, 129, 5], [38, 69, 67, 7, 70], [68], [38, 68], [70, 132, 129, 5], [68, 132, 129, 5], [68, 129, 132, 5], [68, 132, 129, 5], [68, 132, 129, 5], [68, 132, 129, 5], [134, 68, 129, 5], [68, 132, 129, 5], [68, 129, 132, 5], [132, 129, 5], [36, 192], [134, 129, 5], [132, 129, 5, 36], [132, 129, 5], [36]]

def S10_11 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,124,143,181,231,270], mapK [[2,33,71,124,143,181,231,249], [2,33,71,124,143,181,231,253], [2,33,71,124,143,181,231,255], [2,33,71,124,143,181,231,258], [2,33,71,124,143,181,231,270]]), (decK [2,33,71,124,181,223,231], mapK [[2,33,71,124,143,181,270], [2,33,71,124,157,181,231], [2,33,71,124,171,181,231], [2,33,71,124,178,181,231], [2,33,71,124,181,223,231]]), (decK [2,33,95,127,143,181,231], mapK [[2,33,71,124,181,231,258], [2,33,80,95,143,181,231], [2,33,89,95,143,181,210,231], [2,33,95,124,143,181,210,231], [2,33,95,127,143,181,231]]), (decK [2,33,95,143,181,199,210,231], mapK [[2,33,95,139,181,210,231], [2,33,95,143,157,181,210,231], [2,33,95,143,160,181,231], [2,33,95,143,181,193,210,231], [2,33,95,143,181,199,210,231]]), (decK [2,33,95,143,181,210,231,253], mapK [[2,33,95,143,181,200,231], [2,33,95,143,181,210,215,231], [2,33,95,143,181,210,231,238], [2,33,95,143,181,210,231,249], [2,33,95,143,181,210,231,253]]), (decK [2,33,95,157,181,210,231], mapK [[2,33,95,143,181,210,231,258], [2,33,95,143,181,210,231,270], [2,33,95,143,181,210,231,275], [2,33,95,143,181,210,270], [2,33,95,157,181,210,231]])]

def C10_11 : List (List ℕ) := flatB S10_11

def M10_11 : List (List ℕ) := [[36, 68], [38, 68], [36, 68], [36], [132, 68], [68], [68, 36], [76, 38], [68, 36], [68], [20], [38, 70, 67, 7], [35, 194], [192, 34, 65], [74, 34, 67, 11], [98, 18, 35], [66, 192, 34], [50, 82, 67, 19], [192, 65, 66, 18], [18], [50, 98, 67, 35], [18, 162], [34, 18], [19, 98], [34, 18], [34, 18], [34, 160, 96, 18], [18, 98, 17], [98], [96, 18, 34]]

def S10_12 : List (List ℕ × List (List ℕ)) := [(decK [2,71,95,107,143,181,231], mapK [[2,33,95,171,181,210,231], [2,33,95,181,210,223,231], [2,33,95,181,210,231,258], [2,33,124,143,181,210,231], [2,71,95,107,143,181,231]]), (decK [2,71,124,143,181,193,231], mapK [[2,71,95,124,143,181,193,231], [2,71,124,143,181,193,231]])]

def C10_12 : List (List ℕ) := flatB S10_12

def M10_12 : List (List ℕ) := [[98, 18, 35], [82, 19], [10, 18], [96], [74, 40, 73, 11], [131], [66]]

def W10 : List (List ℕ × List (List ℕ)) := S10_0 ++ (S10_1 ++ (S10_2 ++ (S10_3 ++ (S10_4 ++ (S10_5 ++ (S10_6 ++ (S10_7 ++ (S10_8 ++ (S10_9 ++ (S10_10 ++ (S10_11 ++ (S10_12))))))))))))

def S9_0 : List (List ℕ × List (List ℕ)) := [(decK [2,10,14,71,124,143,181,231], mapK [[1,9,33,39,71,124,143,181,231], [1,9,33,71,95,124,143,181,231], [1,9,33,71,95,143,181,231], [1,9,33,71,124,143,181,231], [2,10,14,71,124,143,181,231]]), (decK [2,13,33,71,124,143,181,231], mapK [[2,11,14,71,124,143,181,231], [2,12,14,33,71,95,143,270], [2,12,14,71,124,143,181,231], [2,13,14,71,124,143,181,231], [2,13,33,71,124,143,181,231]]), (decK [2,14,25,71,124,143,181,231], mapK [[2,14,16,71,124,143,181,231], [2,14,19,71,124,143,181,231], [2,14,22,33,71,95,143,270], [2,14,22,71,124,143,181,231], [2,14,25,71,124,143,181,231]]), (decK [2,14,33,40,71,95,181,235], mapK [[2,14,30,71,95,143,181,231], [2,14,30,71,95,143,181,231,270], [2,14,30,71,95,143,181,270], [2,14,33,40,71,95,181,231,270], [2,14,33,40,71,95,181,235]]), (decK [2,14,33,40,95,181,210,231], mapK [[2,14,33,40,71,95,181,241], [2,14,33,40,71,95,181,270], [2,14,33,40,71,100,181,231], [2,14,33,40,71,124,181,231], [2,14,33,40,95,181,210,231]]), (decK [2,14,33,48,71,95,143,270], mapK [[2,14,33,40,95,181,231,249], [2,14,33,44,71,95,181,231], [2,14,33,45,71,95,181,231], [2,14,33,48,71,95,143,231,270], [2,14,33,48,71,95,143,270]])]

def C9_0 : List (List ℕ) := flatB S9_0

def M9_0 : List (List ℕ) := [[128, 256, 1], [132, 256, 1], [68, 128], [72, 130], [129, 64], [129, 64], [144, 17], [129, 64], [129, 64], [129, 72], [129, 72], [129, 72], [144, 17], [129, 64], [129, 72], [65, 128], [65], [129, 9], [68, 1], [129, 68], [80, 129, 68], [144, 17], [65, 128, 68], [65, 128, 17], [36, 129], [36], [65, 128, 68], [68, 129], [272], [144, 17]]

def S9_1 : List (List ℕ × List (List ℕ)) := [(decK [2,14,33,55,71,95,181,223,231], mapK [[2,14,33,48,71,95,181,231,258], [2,14,33,48,95,143,181,231,249], [2,14,33,52,71,95,181,231], [2,14,33,55,71,95,143,181,270], [2,14,33,55,71,95,181,223,231]]), (decK [2,14,33,71,75,95,181,231], mapK [[2,14,33,59,71,95,181,231], [2,14,33,63,71,95,143,181,231], [2,14,33,63,71,95,143,181,270], [2,14,33,71,74,95,181,231], [2,14,33,71,75,95,181,231]]), (decK [2,14,33,71,95,143,181,202,231], mapK [[2,14,33,71,95,125,181,231], [2,14,33,71,95,126,181,231], [2,14,33,71,95,139,181,231], [2,14,33,71,95,141,181,231], [2,14,33,71,95,143,181,202,231]]), (decK [2,14,33,71,95,143,181,231,276], mapK [[2,14,33,71,95,143,181,231], [2,14,33,71,95,143,181,231,245], [2,14,33,71,95,143,181,231,271], [2,14,33,71,95,143,181,231,272], [2,14,33,71,95,143,181,231,276]]), (decK [2,14,33,71,95,143,181,235], mapK [[2,14,33,71,95,143,181,231,278], [2,14,33,71,95,143,181,232], [2,14,33,71,95,143,181,233], [2,14,33,71,95,143,181,234], [2,14,33,71,95,143,181,235]]), (decK [2,14,33,71,95,143,181,239], mapK [[2,14,33,71,95,143,181,235,270], [2,14,33,71,95,143,181,235,271], [2,14,33,71,95,143,181,236], [2,14,33,71,95,143,181,238,270], [2,14,33,71,95,143,181,239]])]

def C9_1 : List (List ℕ) := flatB S9_1

def M9_1 : List (List ℕ) := [[16], [1], [129, 20], [4, 16], [4, 16], [68, 65], [5, 16], [260, 16], [72, 129], [72, 129], [72, 129], [72, 129], [68, 129], [72, 129], [5, 256], [72, 129], [68], [72], [8], [136], [136], [72, 129], [72, 129], [72, 129], [136, 65], [72, 1, 256], [72, 256], [72, 129], [72, 256], [68, 129]]

def S9_2 : List (List ℕ × List (List ℕ)) := [(decK [2,14,33,71,95,143,181,253,270], mapK [[2,14,33,71,95,143,181,241], [2,14,33,71,95,143,181,245], [2,14,33,71,95,143,181,249,270], [2,14,33,71,95,143,181,252], [2,14,33,71,95,143,181,253,270]]), (decK [2,14,33,71,95,143,181,270,275], mapK [[2,14,33,71,95,143,181,256], [2,14,33,71,95,143,181,258,270], [2,14,33,71,95,143,181,270,271], [2,14,33,71,95,143,181,270,272], [2,14,33,71,95,143,181,270,275]]), (decK [2,14,33,71,95,146,181,231], mapK [[2,14,33,71,95,143,181,270,276], [2,14,33,71,95,143,181,270,278], [2,14,33,71,95,143,181,271], [2,14,33,71,95,144,181,231], [2,14,33,71,95,146,181,231]]), (decK [2,14,33,71,95,148,181,270], mapK [[2,14,33,71,95,147,181,231], [2,14,33,71,95,148,181,231], [2,14,33,71,95,148,181,231,270], [2,14,33,71,95,148,181,235], [2,14,33,71,95,148,181,270]]), (decK [2,14,33,71,95,157,181,231,270], mapK [[2,14,33,71,95,149,181,231], [2,14,33,71,95,154,181,231], [2,14,33,71,95,156,181,231], [2,14,33,71,95,157,181,231], [2,14,33,71,95,157,181,231,270]]), (decK [2,14,33,71,95,164,181,231], mapK [[2,14,33,71,95,157,181,235], [2,14,33,71,95,157,181,270], [2,14,33,71,95,158,181,231], [2,14,33,71,95,161,181,231], [2,14,33,71,95,164,181,231]])]

def C9_2 : List (List ℕ) := flatB S9_2

def M9_2 : List (List ℕ) := [[72, 129], [136, 9], [260, 1], [68, 129], [68], [72, 129], [68], [264, 128], [8], [4, 128], [136], [136], [136], [72, 129], [72, 129], [72, 129], [72, 129], [68], [129, 72], [136, 9], [72, 129], [72, 129], [72, 129], [72, 129], [68], [129, 72], [136, 9], [72, 129], [136, 9], [72]]

def S9_3 : List (List ℕ × List (List ℕ)) := [(decK [2,14,33,71,95,171,181,270], mapK [[2,14,33,71,95,169,181,231], [2,14,33,71,95,170,181,231], [2,14,33,71,95,171,181,231,270], [2,14,33,71,95,171,181,235], [2,14,33,71,95,171,181,270]]), (decK [2,14,33,71,95,181,196,231], mapK [[2,14,33,71,95,172,181,231], [2,14,33,71,95,178,181,231], [2,14,33,71,95,181,185,231,258], [2,14,33,71,95,181,193,231,258], [2,14,33,71,95,181,196,231]]), (decK [2,14,33,71,95,181,223,231,249], mapK [[2,14,33,71,95,181,216,231,258], [2,14,33,71,95,181,220,231], [2,14,33,71,95,181,223,231,235], [2,14,33,71,95,181,223,231,238], [2,14,33,71,95,181,223,231,249]]), (decK [2,14,33,71,95,181,223,235], mapK [[2,14,33,71,95,181,223,231,253], [2,14,33,71,95,181,223,231,258], [2,14,33,71,95,181,223,231,270], [2,14,33,71,95,181,223,231,278], [2,14,33,71,95,181,223,235]]), (decK [2,14,33,71,95,181,231,241], mapK [[2,14,33,71,95,181,223,270], [2,14,33,71,95,181,225,231], [2,14,33,71,95,181,226,231], [2,14,33,71,95,181,229,231], [2,14,33,71,95,181,231,241]]), (decK [2,14,33,71,95,181,231,267], mapK [[2,14,33,71,95,181,231,258,270], [2,14,33,71,95,181,231,258,278], [2,14,33,71,95,181,231,259], [2,14,33,71,95,181,231,261], [2,14,33,71,95,181,231,267]])]

def C9_3 : List (List ℕ) := flatB S9_3

def M9_3 : List (List ℕ) := [[72, 129], [72, 129], [68], [136, 65], [136, 9], [72, 129], [72, 129], [64, 32], [8], [129, 12], [8], [40, 129], [8], [8], [4, 128], [4], [136], [132], [136], [136, 1], [136, 9], [129, 12], [129, 12], [136, 9], [40], [36], [36], [40], [40], [40]]

def S9_4 : List (List ℕ × List (List ℕ)) := [(decK [2,14,33,71,95,181,241], mapK [[2,14,33,71,95,181,231,270,278], [2,14,33,71,95,181,231,278], [2,14,33,71,95,181,235,258], [2,14,33,71,95,181,235,259], [2,14,33,71,95,181,241]]), (decK [2,14,33,71,98,143,181,231], mapK [[2,14,33,71,95,181,249,258], [2,14,33,71,95,181,258,270], [2,14,33,71,95,181,270,278], [2,14,33,71,96,143,181,231], [2,14,33,71,98,143,181,231]]), (decK [2,14,33,71,100,143,181,270], mapK [[2,14,33,71,99,143,181,231], [2,14,33,71,100,143,181,231], [2,14,33,71,100,143,181,231,270], [2,14,33,71,100,143,181,235], [2,14,33,71,100,143,181,270]]), (decK [2,14,33,71,100,181,223,231], mapK [[2,14,33,71,100,148,181,231], [2,14,33,71,100,157,181,231], [2,14,33,71,100,171,181,231], [2,14,33,71,100,172,181,231], [2,14,33,71,100,181,223,231]]), (decK [2,14,33,71,124,143,181,231], mapK [[2,14,33,71,100,181,231,258], [2,14,33,71,103,143,181,231], [2,14,33,71,109,143,181,231], [2,14,33,71,114,143,181,231], [2,14,33,71,124,143,181,231]]), (decK [2,14,33,71,124,157,181,231], mapK [[2,14,33,71,124,143,181,231,270], [2,14,33,71,124,143,181,235], [2,14,33,71,124,143,181,270], [2,14,33,71,124,148,181,231], [2,14,33,71,124,157,181,231]])]

def C9_4 : List (List ℕ) := flatB S9_4

def M9_4 : List (List ℕ) := [[4], [12], [40], [40], [44, 64], [36], [12, 128, 32], [12], [72, 129], [72, 129], [72, 129], [72, 129], [72, 256], [129, 72], [136, 9], [65, 128, 9], [65, 128, 9], [72, 129], [65, 128, 9], [129, 9, 136], [40], [72, 129], [72, 129], [72, 129], [72, 129], [264, 64], [129, 72], [136, 9], [65, 128, 9], [65, 128, 9]]

def S9_5 : List (List ℕ × List (List ℕ)) := [(decK [2,14,33,80,95,143,181,231], mapK [[2,14,33,71,124,171,181,231], [2,14,33,71,124,178,181,231], [2,14,33,71,124,181,223,231], [2,14,33,71,124,181,231,258], [2,14,33,80,95,143,181,231]]), (decK [2,14,33,95,141,181,231,249], mapK [[2,14,33,84,95,143,181,231], [2,14,33,95,127,143,181,231], [2,14,33,95,128,143,181,231], [2,14,33,95,139,181,210,231], [2,14,33,95,141,181,231,249]]), (decK [2,14,33,95,143,181,193,231,249], mapK [[2,14,33,95,143,160,181,231], [2,14,33,95,143,163,181,231], [2,14,33,95,143,180,181,231,249], [2,14,33,95,143,181,185,231,249], [2,14,33,95,143,181,193,231,249]]), (decK [2,14,33,95,143,181,210,270], mapK [[2,14,33,95,143,181,200,231], [2,14,33,95,143,181,210,231], [2,14,33,95,143,181,210,231,270], [2,14,33,95,143,181,210,235], [2,14,33,95,143,181,210,270]]), (decK [2,14,33,95,143,181,231,270,275], mapK [[2,14,33,95,143,181,216,231,249], [2,14,33,95,143,181,223,231,249], [2,14,33,95,143,181,231,249], [2,14,33,95,143,181,231,249,270], [2,14,33,95,143,181,231,270,275]]), (decK [2,14,33,95,143,181,249,258], mapK [[2,14,33,95,143,181,231,275], [2,14,33,95,143,181,235,249], [2,14,33,95,143,181,238,249], [2,14,33,95,143,181,249,253], [2,14,33,95,143,181,249,258]])]

def C9_5 : List (List ℕ) := flatB S9_5

def M9_5 : List (List ℕ) := [[72, 129], [65, 128, 9], [129, 9, 136], [40], [72, 129], [129, 64], [68, 129], [65, 128], [36, 129], [32], [96, 129], [129, 64], [1], [32], [0], [96, 129], [36, 129], [36], [192, 32, 1], [192, 65], [0], [0], [32], [32], [32], [32], [32], [32], [32], [32]]

def S9_6 : List (List ℕ × List (List ℕ)) := [(decK [2,14,33,95,157,181,210,231], mapK [[2,14,33,95,143,181,249,270], [2,14,33,95,143,181,270,275], [2,14,33,95,148,181,210,231], [2,14,33,95,148,181,231,249], [2,14,33,95,157,181,210,231]]), (decK [2,14,33,95,181,210,231,258], mapK [[2,14,33,95,157,181,231,249], [2,14,33,95,171,181,210,231], [2,14,33,95,171,181,231,249], [2,14,33,95,181,210,223,231], [2,14,33,95,181,210,231,258]]), (decK [2,14,33,100,143,181,231,249], mapK [[2,14,33,95,181,223,231,249], [2,14,33,95,181,231,249,258], [2,14,33,95,181,249,258], [2,14,33,100,143,181,210,231], [2,14,33,100,143,181,231,249]]), (decK [2,14,40,71,95,124,181,231], mapK [[2,14,33,124,143,181,210,231], [2,14,33,124,143,181,231,249], [2,14,36,71,124,143,181,231], [2,14,39,71,124,143,181,231], [2,14,40,71,95,124,181,231]]), (decK [2,14,71,72,95,143,181,231], mapK [[2,14,40,71,124,143,181,231], [2,14,40,71,124,181,231], [2,14,48,71,124,143,181,231], [2,14,55,71,124,143,181,231], [2,14,71,72,95,143,181,231]]), (decK [2,14,71,95,102,143,181,231], mapK [[2,14,71,89,124,143,181,231], [2,14,71,90,124,143,181,231], [2,14,71,91,124,143,181,231], [2,14,71,92,124,143,181,231], [2,14,71,95,102,143,181,231]])]

def C9_6 : List (List ℕ) := flatB S9_6

def M9_6 : List (List ℕ) := [[128], [0], [36, 129], [32], [36, 129, 192], [32], [36, 128, 1], [32], [160, 33], [20], [0], [16], [20], [36, 129], [32], [192, 32, 65], [32], [64, 128, 1], [64, 128, 1], [129, 64], [129, 64], [32, 64], [129, 9], [64], [129, 64], [64, 128, 1], [129, 64], [65, 128], [129, 64], [129, 64]]

def S9_7 : List (List ℕ × List (List ℕ)) := [(decK [2,14,71,95,124,143,181,235], mapK [[2,14,71,95,107,143,181,231], [2,14,71,95,112,143,181,231], [2,14,71,95,124,143,181,231], [2,14,71,95,124,143,181,231,270], [2,14,71,95,124,143,181,235]]), (decK [2,14,71,95,124,178,181,231], mapK [[2,14,71,95,124,143,181,270], [2,14,71,95,124,148,181,231], [2,14,71,95,124,157,181,231], [2,14,71,95,124,171,181,231], [2,14,71,95,124,178,181,231]]), (decK [2,14,71,104,124,143,181,231], mapK [[2,14,71,95,124,181,223,231], [2,14,71,95,124,181,231,258], [2,14,71,100,124,143,181,231], [2,14,71,101,124,143,181,231], [2,14,71,104,124,143,181,231]]), (decK [2,14,71,124,140,143,181,231], mapK [[2,14,71,111,124,143,181,231], [2,14,71,124,129,143,181,231], [2,14,71,124,137,143,181,231], [2,14,71,124,138,143,181,231], [2,14,71,124,140,143,181,231]]), (decK [2,14,71,124,143,178,181,231], mapK [[2,14,71,124,143,148,181,231], [2,14,71,124,143,157,181,231], [2,14,71,124,143,166,181,231], [2,14,71,124,143,171,181,231], [2,14,71,124,143,178,181,231]]), (decK [2,14,71,124,143,181,216,231], mapK [[2,14,71,124,143,179,181,231], [2,14,71,124,143,181,185,231], [2,14,71,124,143,181,193,231], [2,14,71,124,143,181,210,231], [2,14,71,124,143,181,216,231]])]

def C9_7 : List (List ℕ) := flatB S9_7

def M9_7 : List (List ℕ) := [[80, 129], [65, 128], [129, 64], [64, 256], [129, 64], [129], [129, 64], [129, 64], [129, 64], [129, 64], [129], [32], [129, 64], [129, 64], [129, 64], [64], [64, 128, 1], [64, 128, 1], [65, 128], [129, 64], [129, 64], [129, 64], [64, 128, 1], [129, 64], [129, 64], [129, 64], [129], [129, 5, 132], [32, 128, 1], [129]]

def S9_8 : List (List ℕ × List (List ℕ)) := [(decK [2,14,71,124,143,181,231,238], mapK [[2,14,71,124,143,181,218,231], [2,14,71,124,143,181,223,231], [2,14,71,124,143,181,231], [2,14,71,124,143,181,231,235], [2,14,71,124,143,181,231,238]]), (decK [2,14,71,124,143,181,231,270], mapK [[2,14,71,124,143,181,231,249], [2,14,71,124,143,181,231,253], [2,14,71,124,143,181,231,255], [2,14,71,124,143,181,231,258], [2,14,71,124,143,181,231,270]]), (decK [2,14,71,124,171,181,231], mapK [[2,14,71,124,143,181,235], [2,14,71,124,143,181,270], [2,14,71,124,148,181,231], [2,14,71,124,157,181,231], [2,14,71,124,171,181,231]]), (decK [2,14,95,124,143,181,231,249], mapK [[2,14,71,124,178,181,231], [2,14,71,124,181,223,231], [2,14,71,124,181,231,258], [2,14,95,124,143,181,210,231], [2,14,95,124,143,181,231,249]]), (decK [2,17,33,95,127,143,181,231], mapK [[2,14,124,143,181,210,231], [2,14,124,143,181,231,249], [2,16,33,44,71,95,181,231], [2,17,33,71,95,143,181,231], [2,17,33,95,127,143,181,231]]), (decK [2,22,33,44,71,95,181,231], mapK [[2,18,71,124,143,181,231], [2,20,33,71,95,143,181,231], [2,20,33,95,143,160,181,231], [2,21,71,124,143,181,231], [2,22,33,44,71,95,181,231]])]

def C9_8 : List (List ℕ) := flatB S9_8

def M9_8 : List (List ℕ) := [[129, 32], [129], [32, 64], [32], [32], [32, 64], [32], [32, 64], [32], [128, 32], [64, 32], [64], [32, 64], [32, 64], [40, 64], [32, 64], [64], [16], [32, 128, 1], [32], [16, 64], [16], [80, 129, 132], [68, 129], [68, 129], [36, 68, 65, 5], [68, 129], [96, 129], [36, 68, 65, 5], [68, 17]]

def S9_9 : List (List ℕ × List (List ℕ)) := [(decK [2,22,33,71,95,143,202,231], mapK [[2,22,33,59,71,95,181,231], [2,22,33,63,71,95,143,270], [2,22,33,71,89,95,143,270], [2,22,33,71,95,143,185,231], [2,22,33,71,95,143,202,231]]), (decK [2,22,33,71,95,270,278], mapK [[2,22,33,71,95,143,249,270], [2,22,33,71,95,143,270,275], [2,22,33,71,95,157,270], [2,22,33,71,95,181,249,258], [2,22,33,71,95,270,278]]), (decK [2,24,33,40,95,181,210,231], mapK [[2,22,33,71,124,143,270], [2,23,33,71,95,143,181,231], [2,23,33,95,143,181,200,231], [2,24,33,40,71,95,181,231], [2,24,33,40,95,181,210,231]]), (decK [2,24,33,71,95,143,181,270], mapK [[2,24,33,71,95,139,181,231], [2,24,33,71,95,143,181,231], [2,24,33,71,95,143,181,231,270], [2,24,33,71,95,143,181,237], [2,24,33,71,95,143,181,270]]), (decK [2,24,33,71,95,181,231,258], mapK [[2,24,33,71,95,155,181,231], [2,24,33,71,95,157,181,231], [2,24,33,71,95,171,181,231], [2,24,33,71,95,181,223,231], [2,24,33,71,95,181,231,258]]), (decK [2,24,33,95,143,181,210,231], mapK [[2,24,33,71,110,143,181,231], [2,24,33,71,124,143,181,231], [2,24,33,80,95,143,181,231], [2,24,33,95,139,181,210,231], [2,24,33,95,143,181,210,231]])]

def C9_9 : List (List ℕ) := flatB S9_9

def M9_9 : List (List ℕ) := [[68, 5], [20], [136], [132, 9], [5, 64], [132, 9], [68, 9], [72, 5, 12], [36, 9], [12, 5], [72, 65], [68, 129], [96, 129], [80, 129, 68], [129, 36, 192], [65, 136, 68], [72, 129], [68, 256], [129, 72], [136, 129, 9], [65, 136, 9], [65, 136, 9], [72, 129], [129, 12], [40, 33], [65, 136, 9], [65, 136, 9], [72, 129], [129, 36, 192], [192, 36, 1]]

def S9_10 : List (List ℕ × List (List ℕ)) := [(decK [2,24,33,95,143,181,231,275], mapK [[2,24,33,95,143,181,210,231,270], [2,24,33,95,143,181,210,237], [2,24,33,95,143,181,210,270], [2,24,33,95,143,181,231,249], [2,24,33,95,143,181,231,275]]), (decK [2,24,33,95,181,210,231,258], mapK [[2,24,33,95,155,181,210,231], [2,24,33,95,157,181,210,231], [2,24,33,95,171,181,210,231], [2,24,33,95,181,210,223,231], [2,24,33,95,181,210,231,258]]), (decK [2,24,71,124,143,181,231], mapK [[2,24,33,110,143,181,210,231], [2,24,33,124,143,181,210,231], [2,24,71,95,124,143,181,231], [2,24,71,124,143,181,210,231], [2,24,71,124,143,181,231]]), (decK [2,25,33,71,95,181,241], mapK [[2,24,95,124,143,181,210,231], [2,24,95,143,181,193,210,231], [2,24,124,143,181,210,231], [2,25,33,71,95,181,231,278], [2,25,33,71,95,181,241]]), (decK [2,27,33,71,95,181,223,231,249], mapK [[2,25,33,71,95,181,258,270], [2,25,33,71,95,181,270,278], [2,26,33,71,95,181,241], [2,27,33,71,95,143,181,249,270], [2,27,33,71,95,181,223,231,249]]), (decK [2,29,33,71,95,181,258,270], mapK [[2,27,33,71,95,181,249,258], [2,27,71,124,143,181,231], [2,27,71,124,143,181,231,249], [2,29,33,71,95,181,231,278], [2,29,33,71,95,181,258,270]])]

def C9_10 : List (List ℕ) := flatB S9_10

def M9_10 : List (List ℕ) := [[36, 256], [192, 32, 1], [192, 65], [32], [32], [129, 36, 192], [129, 36, 192], [192, 36, 1], [160, 33], [20, 36], [129, 32, 65, 192], [192, 32, 65], [192, 1], [36, 128, 1], [32, 64], [34, 128, 1], [129, 16, 192], [16, 64], [12], [44, 9, 72], [12], [12], [44, 9, 72], [260, 1], [12, 1], [36, 9], [36, 68, 65, 5], [36], [12], [12]]

def S9_11 : List (List ℕ × List (List ℕ)) := [(decK [2,30,33,71,95,143,181,270,275], mapK [[2,30,33,55,71,95,143,181,270], [2,30,33,63,71,95,143,181,231], [2,30,33,63,71,95,143,181,270], [2,30,33,71,95,143,181,249,270], [2,30,33,71,95,143,181,270,275]]), (decK [2,31,71,95,143,181,270], mapK [[2,30,33,71,95,181,231,278], [2,30,33,71,95,181,258,270], [2,30,33,71,95,181,270,278], [2,31,33,71,95,143,181,270,275], [2,31,71,95,143,181,270]]), (decK [2,33,36,71,124,181,231,258], mapK [[2,31,71,95,143,181,270,275], [2,31,95,143,181,210,231], [2,32,33,71,95,181,231,278], [2,32,33,71,95,181,270,278], [2,33,36,71,124,181,231,258]]), (decK [2,33,39,71,95,181,223,231], mapK [[2,33,37,71,95,143,181,231], [2,33,38,71,124,143,181,231], [2,33,39,40,71,124,181,231], [2,33,39,71,95,143,181,270], [2,33,39,71,95,181,223,231]]), (decK [2,33,39,71,124,157,181,231], mapK [[2,33,39,71,124,143,181,231], [2,33,39,71,124,143,181,231,270], [2,33,39,71,124,143,181,240], [2,33,39,71,124,143,181,270], [2,33,39,71,124,157,181,231]]), (decK [2,33,39,71,124,181,231,258], mapK [[2,33,39,71,124,159,181,231], [2,33,39,71,124,171,181,231], [2,33,39,71,124,178,181,231], [2,33,39,71,124,181,223,231], [2,33,39,71,124,181,231,258]])]

def C9_11 : List (List ℕ) := flatB S9_11

def M9_11 : List (List ℕ) := [[20], [20], [20], [12], [12], [12, 1], [12, 1, 32], [12, 1], [12, 2], [6, 65, 68], [6], [34, 96], [12, 1], [12, 1], [40], [72, 129], [129, 72], [129, 64, 17], [10, 128], [10, 128], [136, 64, 9], [72, 256], [136, 64, 1], [136, 9], [136, 64, 9], [64, 128, 9], [136, 64, 9], [64, 128, 9], [136, 9], [40]]

def S9_12 : List (List ℕ × List (List ℕ)) := [(decK [2,33,40,55,71,95,181,193,231], mapK [[2,33,39,89,124,143,181,231], [2,33,39,124,143,181,210,231], [2,33,39,124,143,181,231,249], [2,33,40,50,71,95,181,231], [2,33,40,55,71,95,181,193,231]]), (decK [2,33,40,71,89,95,181,270], mapK [[2,33,40,55,71,95,181,270], [2,33,40,55,71,124,181,231], [2,33,40,63,71,95,181,231], [2,33,40,63,71,95,181,270], [2,33,40,71,89,95,181,270]]), (decK [2,33,40,71,95,181,249,270], mapK [[2,33,40,71,89,124,181,231], [2,33,40,71,95,181,185,231], [2,33,40,71,95,181,193,231,249], [2,33,40,71,95,181,202,231], [2,33,40,71,95,181,249,270]]), (decK [2,33,40,71,124,181,241], mapK [[2,33,40,71,95,181,270,275], [2,33,40,71,124,181,210,231], [2,33,40,71,124,181,231,249], [2,33,40,71,124,181,231,270], [2,33,40,71,124,181,241]]), (decK [2,33,43,71,95,181,231], mapK [[2,33,40,71,124,181,270], [2,33,40,124,181,210,231], [2,33,41,44,71,95,181,231], [2,33,42,71,95,143,181,231], [2,33,43,71,95,181,231]]), (decK [2,33,44,71,95,150,181,231], mapK [[2,33,44,48,71,95,181,231], [2,33,44,71,91,95,181,231], [2,33,44,71,95,124,181,231], [2,33,44,71,95,143,181,270], [2,33,44,71,95,150,181,231]])]

def C9_12 : List (List ℕ) := flatB S9_12

def M9_12 : List (List ℕ) := [[128, 1, 64], [192, 32, 65], [32], [129, 17], [2, 1], [3], [80], [3], [18], [130], [72, 128, 1], [129, 9], [130], [3], [10], [66, 9], [40, 128, 1], [40], [9, 32], [72, 32, 65, 9], [72, 65, 9], [96, 16, 33], [66, 17], [72, 129], [42, 66, 3], [130, 17], [66, 65, 9], [72, 129], [130, 10], [66, 9]]

def S9_13 : List (List ℕ × List (List ℕ)) := [(decK [2,33,44,71,95,181,223,231], mapK [[2,33,44,71,95,157,181,270], [2,33,44,71,95,181,193,231], [2,33,44,71,95,181,197,231], [2,33,44,71,95,181,216,231], [2,33,44,71,95,181,223,231]]), (decK [2,33,44,71,95,181,270], mapK [[2,33,44,71,95,181,226,231], [2,33,44,71,95,181,231], [2,33,44,71,95,181,231,270], [2,33,44,71,95,181,242], [2,33,44,71,95,181,270]]), (decK [2,33,44,95,181,210,231], mapK [[2,33,44,71,124,143,181,231], [2,33,44,71,124,157,181,231], [2,33,44,71,124,181,231], [2,33,44,89,95,181,231], [2,33,44,95,181,210,231]]), (decK [2,33,47,71,124,143,181,231], mapK [[2,33,44,95,181,231,249], [2,33,45,71,124,181,231], [2,33,47,71,95,124,181,231], [2,33,47,71,95,181,231], [2,33,47,71,124,143,181,231]]), (decK [2,33,48,59,71,95,181,231], mapK [[2,33,47,71,124,178,181,231], [2,33,47,71,124,181,231], [2,33,48,55,71,95,143,270], [2,33,48,55,71,124,143,181,231], [2,33,48,59,71,95,181,231]]), (decK [2,33,48,71,95,181,249,258], mapK [[2,33,48,63,71,95,143,270], [2,33,48,71,89,95,143,270], [2,33,48,71,95,143,270,275], [2,33,48,71,95,157,270], [2,33,48,71,95,181,249,258]])]

def C9_13 : List (List ℕ) := flatB S9_13

def M9_13 : List (List ℕ) := [[10, 128], [129, 9, 130, 136], [130, 136, 34], [130, 10], [130, 10], [10, 128], [42, 64], [34, 10], [34, 72], [66, 72, 10], [72, 129], [129, 72], [40, 64], [66, 3], [18, 64], [18], [72, 32, 9, 65], [66, 160, 9, 136], [34, 64], [136, 64, 9], [64, 128, 9], [48, 72], [18], [16], [3], [18], [130], [66, 9], [10, 72], [10]]

def S9_14 : List (List ℕ × List (List ℕ)) := [(decK [2,33,48,71,124,143,231,270], mapK [[2,33,48,71,95,258,270], [2,33,48,71,95,270,278], [2,33,48,71,124,143,181,231,249], [2,33,48,71,124,143,210,231], [2,33,48,71,124,143,231,270]]), (decK [2,33,50,71,95,143,181,231], mapK [[2,33,48,71,124,143,270], [2,33,48,71,124,181,231,258], [2,33,49,71,95,143,181,231], [2,33,50,55,71,95,143,181,231], [2,33,50,71,95,143,181,231]]), (decK [2,33,50,71,95,143,181,231,258], mapK [[2,33,50,71,95,143,181,231,238], [2,33,50,71,95,143,181,231,246], [2,33,50,71,95,143,181,231,249], [2,33,50,71,95,143,181,231,253], [2,33,50,71,95,143,181,231,258]]), (decK [2,33,50,71,95,157,181,231], mapK [[2,33,50,71,95,143,181,231,270], [2,33,50,71,95,143,181,231,272], [2,33,50,71,95,143,181,246], [2,33,50,71,95,143,181,270], [2,33,50,71,95,157,181,231]]), (decK [2,33,50,71,95,181,226,231], mapK [[2,33,50,71,95,162,181,231], [2,33,50,71,95,171,181,231], [2,33,50,71,95,181,193,231,258], [2,33,50,71,95,181,223,231], [2,33,50,71,95,181,226,231]]), (decK [2,33,50,95,143,181,231,249], mapK [[2,33,50,71,95,181,231,258], [2,33,50,71,124,143,181,231], [2,33,50,95,143,181,193,231,249], [2,33,50,95,143,181,210,231], [2,33,50,95,143,181,231,249]])]

def C9_14 : List (List ℕ) := flatB S9_14

def M9_14 : List (List ℕ) := [[10], [10], [9], [8, 128], [136], [72], [9], [72, 129], [2], [129, 10], [136], [8], [2, 128], [2], [2], [130, 64], [8], [129, 136], [136, 9], [129, 10], [129, 9], [129, 10], [8], [129, 10], [129, 9], [40, 10], [136, 9], [0], [34, 129], [32]]

def S9_15 : List (List ℕ × List (List ℕ)) := [(decK [2,33,52,71,95,181,231,249], mapK [[2,33,51,71,95,143,181,231], [2,33,51,71,124,143,181,231], [2,33,52,55,71,95,181,231], [2,33,52,71,89,95,181,231], [2,33,52,71,95,181,231,249]]), (decK [2,33,53,71,95,181,223,231], mapK [[2,33,52,71,124,181,231], [2,33,53,71,95,143,181,231], [2,33,53,71,95,157,181,231], [2,33,53,71,95,181,193,231], [2,33,53,71,95,181,223,231]]), (decK [2,33,55,71,95,124,181,223,231], mapK [[2,33,53,71,95,181,226,231], [2,33,53,71,95,181,231], [2,33,55,71,79,95,143,181,231], [2,33,55,71,95,124,143,181,270], [2,33,55,71,95,124,181,223,231]]), (decK [2,33,55,71,95,157,181,193,231], mapK [[2,33,55,71,95,143,181,185,231], [2,33,55,71,95,143,181,193,270], [2,33,55,71,95,143,181,245], [2,33,55,71,95,143,181,270], [2,33,55,71,95,157,181,193,231]]), (decK [2,33,55,71,95,171,181,193,231], mapK [[2,33,55,71,95,157,181,270], [2,33,55,71,95,161,181,231], [2,33,55,71,95,164,181,193,231], [2,33,55,71,95,164,181,270], [2,33,55,71,95,171,181,193,231]]), (decK [2,33,55,71,95,181,196,231], mapK [[2,33,55,71,95,171,181,270], [2,33,55,71,95,181,193,223,231], [2,33,55,71,95,181,193,226,231], [2,33,55,71,95,181,193,231,258], [2,33,55,71,95,181,196,231]])]

def C9_15 : List (List ℕ) := flatB S9_15

def M9_15 : List (List ℕ) := [[130, 10], [136, 9], [3], [130], [66], [72, 9, 65], [130, 10], [66, 136, 9], [129, 9, 130, 136], [130, 10], [10, 128], [66, 72, 34, 10], [2, 8], [10, 128], [10], [2], [2, 8], [10], [10], [2, 8], [10], [10], [2], [2], [2, 8], [10], [2, 8], [264], [2], [3]]

def S9_16 : List (List ℕ × List (List ℕ)) := [(decK [2,33,55,71,95,181,231,278], mapK [[2,33,55,71,95,181,223,270], [2,33,55,71,95,181,226,231], [2,33,55,71,95,181,228,231], [2,33,55,71,95,181,229,231], [2,33,55,71,95,181,231,278]]), (decK [2,33,55,71,124,143,181,193,231], mapK [[2,33,55,71,95,181,258,270], [2,33,55,71,95,181,270,278], [2,33,55,71,104,124,143,181,231], [2,33,55,71,111,124,143,181], [2,33,55,71,124,143,181,193,231]]), (decK [2,33,55,71,124,143,181,231,270], mapK [[2,33,55,71,124,143,181,202,231], [2,33,55,71,124,143,181,216,231], [2,33,55,71,124,143,181,218,231], [2,33,55,71,124,143,181,223,231], [2,33,55,71,124,143,181,231,270]]), (decK [2,33,55,71,124,171,181,231], mapK [[2,33,55,71,124,143,181,249], [2,33,55,71,124,143,181,270], [2,33,55,71,124,157,181,231], [2,33,55,71,124,164,181,231], [2,33,55,71,124,171,181,231]]), (decK [2,33,55,95,143,181,210,270], mapK [[2,33,55,71,124,178,181,231], [2,33,55,71,124,181,223,231], [2,33,55,71,124,181,231,258], [2,33,55,95,143,181,193,210,231], [2,33,55,95,143,181,210,270]]), (decK [2,33,56,71,95,181,223,231], mapK [[2,33,55,95,181,210,223,231], [2,33,55,124,143,181,210,231], [2,33,56,71,95,143,181,193,231], [2,33,56,71,95,143,181,270], [2,33,56,71,95,181,223,231]])]

def C9_16 : List (List ℕ) := flatB S9_16

def M9_16 : List (List ℕ) := [[10], [10], [2], [10], [2], [2], [2], [136, 1], [136], [264], [64], [72], [72], [8], [8], [8, 64], [136, 64], [72], [64], [72], [72], [136], [32], [2, 128], [66], [34], [32], [264, 2], [10, 128], [10, 128]]

def S9_17 : List (List ℕ × List (List ℕ)) := [(decK [2,33,57,71,124,143,181,231], mapK [[2,33,56,71,124,143,181,231], [2,33,57,71,95,143,181,193,231], [2,33,57,71,95,143,181,270], [2,33,57,71,95,181,223,231], [2,33,57,71,124,143,181,231]]), (decK [2,33,59,71,95,181,193,231], mapK [[2,33,58,71,124,143,181,231], [2,33,59,71,95,124,181,231], [2,33,59,71,95,143,181,193,231], [2,33,59,71,95,143,181,270], [2,33,59,71,95,181,193,231]]), (decK [2,33,59,71,95,181,231], mapK [[2,33,59,71,95,181,193,231,258], [2,33,59,71,95,181,206,231], [2,33,59,71,95,181,216,231], [2,33,59,71,95,181,223,231], [2,33,59,71,95,181,231]]), (decK [2,33,59,71,95,181,258,270], mapK [[2,33,59,71,95,181,231,270], [2,33,59,71,95,181,231,278], [2,33,59,71,95,181,241], [2,33,59,71,95,181,249], [2,33,59,71,95,181,258,270]]), (decK [2,33,59,89,95,181,231], mapK [[2,33,59,71,95,181,270], [2,33,59,71,124,143,181,231], [2,33,59,71,124,181,231], [2,33,59,71,124,181,231,258], [2,33,59,89,95,181,231]]), (decK [2,33,61,71,95,181,231], mapK [[2,33,59,95,181,210,231], [2,33,59,95,181,231,249], [2,33,59,95,181,249,258], [2,33,60,71,95,181,231], [2,33,61,71,95,181,231]])]

def C9_17 : List (List ℕ) := flatB S9_17

def M9_17 : List (List ℕ) := [[72], [72, 2], [10], [10], [72, 9], [72, 9], [66, 72], [72, 2], [10], [40, 130, 9, 34], [2, 256, 8], [34], [10], [10], [42], [34, 10, 130], [34, 130, 10], [34], [34, 10], [130, 34, 10], [11, 66], [72], [40], [40], [34], [18, 35], [34, 3], [66, 3], [42], [34, 11]]

def S9_18 : List (List ℕ × List (List ℕ)) := [(decK [2,33,63,71,95,143,181,231], mapK [[2,33,63,71,95,124,143,181,231], [2,33,63,71,95,124,143,181,270], [2,33,63,71,95,143,181,193,231], [2,33,63,71,95,143,181,193,270], [2,33,63,71,95,143,181,231]]), (decK [2,33,63,71,95,165,181,231], mapK [[2,33,63,71,95,143,181,245], [2,33,63,71,95,143,181,270], [2,33,63,71,95,157,181,231], [2,33,63,71,95,157,181,270], [2,33,63,71,95,165,181,231]]), (decK [2,33,63,71,95,181,223,270], mapK [[2,33,63,71,95,165,181,270], [2,33,63,71,95,171,181,231], [2,33,63,71,95,171,181,270], [2,33,63,71,95,181,223,231], [2,33,63,71,95,181,223,270]]), (decK [2,33,63,71,124,143,181,231], mapK [[2,33,63,71,95,181,231,258], [2,33,63,71,95,181,231,278], [2,33,63,71,95,181,258,270], [2,33,63,71,95,181,270,278], [2,33,63,71,124,143,181,231]]), (decK [2,33,64,71,95,143,181,231], mapK [[2,33,63,71,124,143,181,231,270], [2,33,63,71,124,143,181,270], [2,33,63,95,143,181,210,270], [2,33,64,71,95,143,181,193,231], [2,33,64,71,95,143,181,231]]), (decK [2,33,67,71,95,143,181,270], mapK [[2,33,64,71,95,143,181,270], [2,33,65,71,95,143,181,231], [2,33,65,71,95,143,181,270], [2,33,67,71,95,143,181,231], [2,33,67,71,95,143,181,270]])]

def C9_18 : List (List ℕ) := flatB S9_18

def M9_18 : List (List ℕ) := [[10], [10], [264, 2], [264, 2], [10], [10], [10], [10], [10], [10], [10], [10], [10], [10], [10], [10], [10], [10], [10], [72, 9], [8], [136], [66], [264, 2], [10, 128], [10, 128], [10], [10], [10], [10]]

def S9_19 : List (List ℕ × List (List ℕ)) := [(decK [2,33,67,71,95,181,231,278], mapK [[2,33,67,71,95,181,223,231], [2,33,67,71,95,181,231], [2,33,67,71,95,181,231,258], [2,33,67,71,95,181,231,270], [2,33,67,71,95,181,231,278]]), (decK [2,33,71,74,89,95,181,270], mapK [[2,33,67,71,95,181,270], [2,33,67,71,95,181,270,278], [2,33,71,72,95,181,231,258], [2,33,71,73,124,143,181,231], [2,33,71,74,89,95,181,270]]), (decK [2,33,71,75,95,181,241], mapK [[2,33,71,74,89,124,181,231], [2,33,71,74,124,181,231], [2,33,71,75,95,181,231], [2,33,71,75,95,181,231,270], [2,33,71,75,95,181,241]]), (decK [2,33,71,78,89,95,143,270], mapK [[2,33,71,75,95,181,270], [2,33,71,75,124,181,231], [2,33,71,76,124,143,181,231], [2,33,71,77,95,181,231], [2,33,71,78,89,95,143,270]]), (decK [2,33,71,82,95,181,231], mapK [[2,33,71,79,95,143,181,231,249], [2,33,71,79,95,181,231,258], [2,33,71,80,124,143,181,231], [2,33,71,81,89,95,181,231], [2,33,71,82,95,181,231]]), (decK [2,33,71,84,124,143,181,231], mapK [[2,33,71,83,95,143,181,270], [2,33,71,83,95,181,223,231], [2,33,71,84,95,143,181,270], [2,33,71,84,95,181,223,231], [2,33,71,84,124,143,181,231]])]

def C9_19 : List (List ℕ) := flatB S9_19

def M9_19 : List (List ℕ) := [[10], [11, 66, 34], [10, 130, 34], [10, 130, 66], [130, 10], [11, 66], [10, 130], [36], [132, 1, 64], [130], [132, 1, 64], [36, 68, 65, 5], [36, 34, 5, 68], [6], [36, 34, 5, 68], [68, 6, 65], [36, 68, 65, 5], [132, 1, 64], [34, 68, 5], [130], [130], [36, 6], [72, 132, 1], [130], [68, 34, 5, 6], [6], [6], [130], [130], [68, 128, 1]]

def S9_20 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,89,95,143,181,245], mapK [[2,33,71,85,95,181,231], [2,33,71,86,95,143,181,231], [2,33,71,86,95,143,181,270], [2,33,71,87,95,143,181,270], [2,33,71,89,95,143,181,245]]), (decK [2,33,71,89,95,171,181,270], mapK [[2,33,71,89,95,143,181,250], [2,33,71,89,95,157,181,270], [2,33,71,89,95,161,181,231], [2,33,71,89,95,167,181,231], [2,33,71,89,95,171,181,270]]), (decK [2,33,71,89,95,181,226,231], mapK [[2,33,71,89,95,181,193,231,258], [2,33,71,89,95,181,196,231], [2,33,71,89,95,181,211,231], [2,33,71,89,95,181,223,270], [2,33,71,89,95,181,226,231]]), (decK [2,33,71,89,95,181,270,278], mapK [[2,33,71,89,95,181,229,231], [2,33,71,89,95,181,231,278], [2,33,71,89,95,181,241], [2,33,71,89,95,181,258,270], [2,33,71,89,95,181,270,278]]), (decK [2,33,71,89,124,157,181,231], mapK [[2,33,71,89,100,143,181,231], [2,33,71,89,109,143,181,231], [2,33,71,89,124,143,181,231,270], [2,33,71,89,124,143,181,270], [2,33,71,89,124,157,181,231]]), (decK [2,33,71,91,124,181,231,258], mapK [[2,33,71,89,124,171,181,231], [2,33,71,89,124,178,181,231], [2,33,71,89,124,181,223,231], [2,33,71,89,124,181,231,258], [2,33,71,91,124,181,231,258]])]

def C9_20 : List (List ℕ) := flatB S9_20

def M9_20 : List (List ℕ) := [[36, 34], [6], [6], [130, 5], [130], [130], [132, 130], [130], [130], [130], [36, 2], [130], [130], [130], [130, 132], [130], [6], [34, 68], [6, 128], [6], [132, 65], [132, 65], [68, 256], [132], [132, 1, 64], [132, 1, 64], [132, 1, 64], [132, 1], [36], [36]]

def S9_21 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,95,107,181,231,258], mapK [[2,33,71,93,143,181,270,275], [2,33,71,94,181,231,278], [2,33,71,94,181,270,278], [2,33,71,95,97,143,181,231], [2,33,71,95,107,181,231,258]]), (decK [2,33,71,95,124,143,181,249,270], mapK [[2,33,71,95,108,143,181,231], [2,33,71,95,115,143,181,231], [2,33,71,95,115,143,181,270], [2,33,71,95,124,143,181,202,231], [2,33,71,95,124,143,181,249,270]]), (decK [2,33,71,95,124,181,249,258], mapK [[2,33,71,95,124,143,181,270,275], [2,33,71,95,124,181,223,231,249], [2,33,71,95,124,181,231,278], [2,33,71,95,124,181,241], [2,33,71,95,124,181,249,258]]), (decK [2,33,71,95,142,181,270,275], mapK [[2,33,71,95,124,181,258,270], [2,33,71,95,124,181,270,278], [2,33,71,95,141,181,193,231,249], [2,33,71,95,141,181,249,270], [2,33,71,95,142,181,270,275]]), (decK [2,33,71,95,143,181,185,231,238], mapK [[2,33,71,95,143,145,181,231], [2,33,71,95,143,181,183,231], [2,33,71,95,143,181,185,231], [2,33,71,95,143,181,185,231,235], [2,33,71,95,143,181,185,231,238]]), (decK [2,33,71,95,143,181,185,231,271], mapK [[2,33,71,95,143,181,185,231,249], [2,33,71,95,143,181,185,231,253], [2,33,71,95,143,181,185,231,258], [2,33,71,95,143,181,185,231,270], [2,33,71,95,143,181,185,231,271]])]

def C9_21 : List (List ℕ) := flatB S9_21

def M9_21 : List (List ℕ) := [[6, 5], [6, 3], [6, 3], [66, 129], [36, 48], [66, 132], [68, 5], [132, 3], [6, 1], [6], [6], [130], [6, 1], [68, 36, 65, 5, 34], [34, 5], [6, 1, 32], [6, 1], [130], [6], [66, 5], [66, 129], [34, 129], [129, 6], [36], [34], [6, 128], [2], [2], [130], [2, 128]]

def S9_22 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,95,143,181,189,231,249], mapK [[2,33,71,95,143,181,185,235], [2,33,71,95,143,181,185,270], [2,33,71,95,143,181,185,271], [2,33,71,95,143,181,188,231,249], [2,33,71,95,143,181,189,231,249]]), (decK [2,33,71,95,143,181,193,238,249], mapK [[2,33,71,95,143,181,191,231,249], [2,33,71,95,143,181,193,199,231], [2,33,71,95,143,181,193,202,231], [2,33,71,95,143,181,193,231,275], [2,33,71,95,143,181,193,238,249]]), (decK [2,33,71,95,143,181,193,270,275], mapK [[2,33,71,95,143,181,193,249,253], [2,33,71,95,143,181,193,249,258], [2,33,71,95,143,181,193,249,270], [2,33,71,95,143,181,193,249,272], [2,33,71,95,143,181,193,270,275]]), (decK [2,33,71,95,143,181,202,270], mapK [[2,33,71,95,143,181,195,231], [2,33,71,95,143,181,197,231], [2,33,71,95,143,181,199,270], [2,33,71,95,143,181,202,231], [2,33,71,95,143,181,202,270]]), (decK [2,33,71,95,143,181,215,270], mapK [[2,33,71,95,143,181,203,231], [2,33,71,95,143,181,204,231], [2,33,71,95,143,181,206,231], [2,33,71,95,143,181,213,231], [2,33,71,95,143,181,215,270]]), (decK [2,33,71,95,143,181,249,276], mapK [[2,33,71,95,143,181,240], [2,33,71,95,143,181,245,249], [2,33,71,95,143,181,246], [2,33,71,95,143,181,249,272], [2,33,71,95,143,181,249,276]])]

def C9_22 : List (List ℕ) := flatB S9_22

def M9_22 : List (List ℕ) := [[129, 6], [129, 6], [129, 132], [6], [130], [6, 1], [260, 2], [260, 2], [130, 32], [6], [6], [6], [6], [6], [130], [130, 6], [130, 6], [3, 6], [3, 6], [3, 6], [130, 6], [3, 6], [6, 129], [6], [130], [6, 65, 68], [66], [6, 65, 68], [6], [3]]

def S9_23 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,95,143,181,275,276], mapK [[2,33,71,95,143,181,249,278], [2,33,71,95,143,181,270,275], [2,33,71,95,143,181,271], [2,33,71,95,143,181,272,275], [2,33,71,95,143,181,275,276]]), (decK [2,33,71,95,152,181,231], mapK [[2,33,71,95,143,181,275,278], [2,33,71,95,148,181,185,231], [2,33,71,95,148,181,270], [2,33,71,95,150,157,270], [2,33,71,95,152,181,231]]), (decK [2,33,71,95,157,181,202,231], mapK [[2,33,71,95,153,181,231], [2,33,71,95,157,181,185,231], [2,33,71,95,157,181,193,231,249], [2,33,71,95,157,181,197,231], [2,33,71,95,157,181,202,231]]), (decK [2,33,71,95,157,181,252], mapK [[2,33,71,95,157,181,210,270], [2,33,71,95,157,181,239], [2,33,71,95,157,181,245], [2,33,71,95,157,181,249,270], [2,33,71,95,157,181,252]]), (decK [2,33,71,95,164,181,202,231], mapK [[2,33,71,95,157,181,270,275], [2,33,71,95,161,181,231,249], [2,33,71,95,162,181,231], [2,33,71,95,164,181,193,231], [2,33,71,95,164,181,202,231]]), (decK [2,33,71,95,168,181,231], mapK [[2,33,71,95,164,181,249], [2,33,71,95,164,181,270], [2,33,71,95,165,181,231], [2,33,71,95,165,181,270], [2,33,71,95,168,181,231]])]

def C9_23 : List (List ℕ) := flatB S9_23

def M9_23 : List (List ℕ) := [[3], [66, 5], [68, 3, 6], [6, 1], [3], [3], [129, 6], [6, 65, 68], [6, 65, 68], [38, 64], [36, 34, 5, 68], [129, 6], [6], [34, 132, 5], [6, 129], [2, 128], [34, 68, 5], [6, 65, 68], [6], [34, 68, 5], [6, 5], [66], [6, 65, 68], [6, 1], [6, 3], [34, 6], [6, 3], [6, 3], [6, 3], [6, 65, 68]]

def S9_24 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,95,171,181,270,275], mapK [[2,33,71,95,171,181,185,231], [2,33,71,95,171,181,193,231,249], [2,33,71,95,171,181,202,231], [2,33,71,95,171,181,249,270], [2,33,71,95,171,181,270,275]]), (decK [2,33,71,95,181,185,231,258], mapK [[2,33,71,95,178,181,270], [2,33,71,95,180,181,249,258], [2,33,71,95,181,185,223,231], [2,33,71,95,181,185,225,231], [2,33,71,95,181,185,231,258]]), (decK [2,33,71,95,181,193,223,231,249], mapK [[2,33,71,95,181,190,231,258], [2,33,71,95,181,192,231,258], [2,33,71,95,181,193,210,231,258], [2,33,71,95,181,193,215,231,258], [2,33,71,95,181,193,223,231,249]]), (decK [2,33,71,95,181,193,231,267], mapK [[2,33,71,95,181,193,226,231,249], [2,33,71,95,181,193,231,241], [2,33,71,95,181,193,231,249,258], [2,33,71,95,181,193,231,261], [2,33,71,95,181,193,231,267]]), (decK [2,33,71,95,181,193,258,270], mapK [[2,33,71,95,181,193,231,278], [2,33,71,95,181,193,231,280], [2,33,71,95,181,193,241], [2,33,71,95,181,193,249,258], [2,33,71,95,181,193,258,270]]), (decK [2,33,71,95,181,201,231], mapK [[2,33,71,95,181,193,270,278], [2,33,71,95,181,196,231,249], [2,33,71,95,181,197,231], [2,33,71,95,181,199,223,231], [2,33,71,95,181,201,231]])]

def C9_24 : List (List ℕ) := flatB S9_24

def M9_24 : List (List ℕ) := [[129, 6], [130], [3, 6], [6], [66, 5], [6, 65, 68], [3, 34, 18], [129, 6], [129, 5], [6, 18], [6], [6], [18], [4, 2], [130], [6], [6, 1, 132], [6, 64], [6, 1], [6, 1], [6, 1], [5, 2], [68, 65, 5, 18, 6], [6, 128, 32, 5], [6, 1], [6, 1], [66], [66, 68, 6], [3, 6], [22]]

def S9_25 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,95,181,206,231,258], mapK [[2,33,71,95,181,202,223,231], [2,33,71,95,181,202,228,231], [2,33,71,95,181,202,231,258], [2,33,71,95,181,206,231], [2,33,71,95,181,206,231,258]]), (decK [2,33,71,95,181,210,258,270], mapK [[2,33,71,95,181,210,226,231], [2,33,71,95,181,210,231,278], [2,33,71,95,181,210,241], [2,33,71,95,181,210,257], [2,33,71,95,181,210,258,270]]), (decK [2,33,71,95,181,216,249,258], mapK [[2,33,71,95,181,210,270,278], [2,33,71,95,181,212,231], [2,33,71,95,181,215,223,231], [2,33,71,95,181,215,226,231], [2,33,71,95,181,216,249,258]]), (decK [2,33,71,95,181,223,235], mapK [[2,33,71,95,181,219,231,249], [2,33,71,95,181,221,231,249], [2,33,71,95,181,222,231,249], [2,33,71,95,181,223,231,275], [2,33,71,95,181,223,235]]), (decK [2,33,71,95,181,223,249,278], mapK [[2,33,71,95,181,223,238,249], [2,33,71,95,181,223,249,253], [2,33,71,95,181,223,249,258], [2,33,71,95,181,223,249,270], [2,33,71,95,181,223,249,278]]), (decK [2,33,71,95,181,226,270], mapK [[2,33,71,95,181,223,270,275], [2,33,71,95,181,225,231], [2,33,71,95,181,226,231], [2,33,71,95,181,226,231,249], [2,33,71,95,181,226,270]])]

def C9_25 : List (List ℕ) := flatB S9_25

def M9_25 : List (List ℕ) := [[3, 6], [3, 6], [6, 3], [7, 66], [18, 6, 130], [18, 128], [18], [18, 3, 64], [18, 3, 64], [18], [2], [6, 65, 5, 68], [130], [130, 132], [3], [66], [66], [66], [66, 5], [6, 65, 68], [3, 5], [3], [3], [6], [3], [66, 5], [6, 65, 68], [6, 65, 68], [6], [6, 65, 68]]

def S9_26 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,95,181,231,247], mapK [[2,33,71,95,181,228,231], [2,33,71,95,181,229,231,249], [2,33,71,95,181,230,231], [2,33,71,95,181,231,243], [2,33,71,95,181,231,247]]), (decK [2,33,71,95,181,231,278], mapK [[2,33,71,95,181,231,249,278], [2,33,71,95,181,231,264], [2,33,71,95,181,231,273], [2,33,71,95,181,231,275,278], [2,33,71,95,181,231,278]]), (decK [2,33,71,95,181,241], mapK [[2,33,71,95,181,231,280], [2,33,71,95,181,231,281], [2,33,71,95,181,239,258], [2,33,71,95,181,239,262], [2,33,71,95,181,241]]), (decK [2,33,71,95,181,243], mapK [[2,33,71,95,181,241,249], [2,33,71,95,181,241,270], [2,33,71,95,181,241,273], [2,33,71,95,181,242], [2,33,71,95,181,243]]), (decK [2,33,71,95,181,249,258,278], mapK [[2,33,71,95,181,245,258], [2,33,71,95,181,245,264], [2,33,71,95,181,247], [2,33,71,95,181,249,258,270], [2,33,71,95,181,249,258,278]]), (decK [2,33,71,95,181,252,258], mapK [[2,33,71,95,181,249,261], [2,33,71,95,181,249,267], [2,33,71,95,181,249,270,278], [2,33,71,95,181,249,278], [2,33,71,95,181,252,258]])]

def C9_26 : List (List ℕ) := flatB S9_26

def M9_26 : List (List ℕ) := [[6, 3], [66], [6, 65, 68], [18, 6], [6, 68, 3], [6, 34], [6, 3], [6, 68, 3], [6, 5, 34], [6, 3], [6, 3], [6, 3], [18, 6], [18, 6], [18, 36, 7, 35], [18, 36], [7, 36, 18], [38, 68, 3, 18], [36, 18, 6], [18, 36, 7, 35], [6, 18], [6, 3], [7, 36, 35], [6, 18, 130], [18, 6, 130, 66], [22], [18, 7], [6, 66], [7, 66], [18, 6]]

def S9_27 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,95,181,261,270], mapK [[2,33,71,95,181,252,266], [2,33,71,95,181,257], [2,33,71,95,181,258,270,275], [2,33,71,95,181,258,275], [2,33,71,95,181,261,270]]), (decK [2,33,71,95,181,270,280], mapK [[2,33,71,95,181,267,270], [2,33,71,95,181,270,273], [2,33,71,95,181,270,275,278], [2,33,71,95,181,270,278], [2,33,71,95,181,270,280]]), (decK [2,33,71,100,143,181,210,231], mapK [[2,33,71,95,181,270,281], [2,33,71,95,181,273], [2,33,71,95,181,275,278], [2,33,71,100,143,181,185,231], [2,33,71,100,143,181,210,231]]), (decK [2,33,71,104,124,143,231,270], mapK [[2,33,71,100,143,181,235], [2,33,71,100,143,181,270], [2,33,71,100,181,223,231], [2,33,71,104,124,143,181,231,249], [2,33,71,104,124,143,231,270]]), (decK [2,33,71,109,157,181,231], mapK [[2,33,71,104,124,143,270], [2,33,71,104,124,181,231,258], [2,33,71,104,124,223,231], [2,33,71,108,124,143,181,231], [2,33,71,109,157,181,231]]), (decK [2,33,71,111,124,181,258], mapK [[2,33,71,110,143,181,210,231], [2,33,71,110,143,181,231], [2,33,71,111,124,143,181,270], [2,33,71,111,124,181,223,231], [2,33,71,111,124,181,258]])]

def C9_27 : List (List ℕ) := flatB S9_27

def M9_27 : List (List ℕ) := [[18, 6], [18, 36, 7, 35], [6, 17, 5, 66], [22, 17], [6, 3, 18], [6, 3, 18], [6, 68, 3], [6, 5, 34], [6, 3], [6, 3], [6, 3], [38, 35], [7, 66], [129, 5, 132], [34], [36, 65, 5, 68], [68, 3, 6], [6, 65, 68], [68], [132, 1], [68, 65], [5, 36], [68, 65, 5], [129, 68, 5], [36, 6, 65], [36, 129, 192], [36, 5, 65, 68], [132, 1], [132, 1], [36]]

def S9_28 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,115,124,143,181,270], mapK [[2,33,71,113,124,143,181,231], [2,33,71,114,143,181,270], [2,33,71,114,181,223,231], [2,33,71,115,124,143,181,231], [2,33,71,115,124,143,181,270]]), (decK [2,33,71,124,126,181,231], mapK [[2,33,71,119,143,181,231], [2,33,71,119,143,181,231,270], [2,33,71,119,143,181,270], [2,33,71,124,125,181,231], [2,33,71,124,126,181,231]]), (decK [2,33,71,124,132,143,231], mapK [[2,33,71,124,127,143,181,231], [2,33,71,124,128,143,181,231], [2,33,71,124,130,181,231], [2,33,71,124,131,181,231], [2,33,71,124,132,143,231]]), (decK [2,33,71,124,139,181,231], mapK [[2,33,71,124,133,143,181,231], [2,33,71,124,134,143,181], [2,33,71,124,135,143,181,231], [2,33,71,124,139,181,210,231], [2,33,71,124,139,181,231]]), (decK [2,33,71,124,143,180,181,231,249], mapK [[2,33,71,124,141,181,231], [2,33,71,124,141,181,231,249], [2,33,71,124,143,160,181,231], [2,33,71,124,143,163,181,231], [2,33,71,124,143,180,181,231,249]]), (decK [2,33,71,124,143,181,200,231], mapK [[2,33,71,124,143,181,185,231], [2,33,71,124,143,181,193,231,249], [2,33,71,124,143,181,195,231], [2,33,71,124,143,181,199,231], [2,33,71,124,143,181,200,231]])]

def C9_28 : List (List ℕ) := flatB S9_28

def M9_28 : List (List ℕ) := [[68, 5], [68, 3, 6], [6, 65, 68], [68, 5], [132, 1], [36, 68, 65, 5], [5, 32], [68, 65], [36, 68, 65, 5], [68, 36, 65, 5], [68, 144, 1], [132, 64, 1], [36, 68, 65, 5], [36, 68, 65, 5], [20, 68, 65, 5], [132, 64, 1, 144], [68, 20, 17, 5], [68], [36, 192, 1], [36, 65, 68, 5], [36, 68, 65, 5], [36], [96, 132, 1], [68, 128, 1], [5, 64], [129, 132, 5], [128], [129, 5, 132], [33, 36], [96, 132, 1]]

def S9_29 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,124,143,181,216,231,249], mapK [[2,33,71,124,143,181,202,231], [2,33,71,124,143,181,210,231,270], [2,33,71,124,143,181,210,270], [2,33,71,124,143,181,215,231], [2,33,71,124,143,181,216,231,249]]), (decK [2,33,71,124,143,181,231,239], mapK [[2,33,71,124,143,181,217,231], [2,33,71,124,143,181,218,231,249], [2,33,71,124,143,181,223,231,249], [2,33,71,124,143,181,231], [2,33,71,124,143,181,231,239]]), (decK [2,33,71,124,143,181,231,252], mapK [[2,33,71,124,143,181,231,240], [2,33,71,124,143,181,231,245], [2,33,71,124,143,181,231,249,270], [2,33,71,124,143,181,231,251], [2,33,71,124,143,181,231,252]]), (decK [2,33,71,124,143,181,231,276], mapK [[2,33,71,124,143,181,231,254], [2,33,71,124,143,181,231,270,275], [2,33,71,124,143,181,231,272], [2,33,71,124,143,181,231,275], [2,33,71,124,143,181,231,276]]), (decK [2,33,71,124,143,181,238,249], mapK [[2,33,71,124,143,181,231,277], [2,33,71,124,143,181,231,278], [2,33,71,124,143,181,235], [2,33,71,124,143,181,236], [2,33,71,124,143,181,238,249]]), (decK [2,33,71,124,143,181,245], mapK [[2,33,71,124,143,181,238,270], [2,33,71,124,143,181,239], [2,33,71,124,143,181,240], [2,33,71,124,143,181,241], [2,33,71,124,143,181,245]])]

def C9_29 : List (List ℕ) := flatB S9_29

def M9_29 : List (List ℕ) := [[36, 64, 129, 5], [32, 64, 4], [192, 132], [132, 1, 32], [36], [5, 132, 32], [4], [128], [36, 68, 65, 5], [36], [36], [36], [36], [68, 1, 32], [36], [36], [4], [68, 1], [36], [5, 68], [5], [5, 68], [36, 68, 65, 5], [36, 68, 65, 5], [36], [5, 132, 32], [68, 40, 65, 5], [68, 32, 65, 5], [36, 68, 65, 5], [68, 65, 5]]

def S9_30 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,124,143,181,252], mapK [[2,33,71,124,143,181,249,253], [2,33,71,124,143,181,249,255], [2,33,71,124,143,181,249,258], [2,33,71,124,143,181,249,270], [2,33,71,124,143,181,252]]), (decK [2,33,71,124,143,181,258,270], mapK [[2,33,71,124,143,181,253,270], [2,33,71,124,143,181,254], [2,33,71,124,143,181,255,270], [2,33,71,124,143,181,256], [2,33,71,124,143,181,258,270]]), (decK [2,33,71,124,143,181,270,278], mapK [[2,33,71,124,143,181,270,272], [2,33,71,124,143,181,270,275], [2,33,71,124,143,181,270,276], [2,33,71,124,143,181,270,277], [2,33,71,124,143,181,270,278]]), (decK [2,33,71,124,157,181,210,231], mapK [[2,33,71,124,148,181,231], [2,33,71,124,149,181,231], [2,33,71,124,154,181,231], [2,33,71,124,156,181,231], [2,33,71,124,157,181,210,231]]), (decK [2,33,71,124,159,181,231], mapK [[2,33,71,124,157,181,231,249], [2,33,71,124,157,181,231,270], [2,33,71,124,157,181,270], [2,33,71,124,158,181,231], [2,33,71,124,159,181,231]]), (decK [2,33,71,124,171,181,210,231], mapK [[2,33,71,124,161,181,231], [2,33,71,124,164,181,231], [2,33,71,124,169,181,231], [2,33,71,124,170,181,231], [2,33,71,124,171,181,210,231]])]

def C9_30 : List (List ℕ) := flatB S9_30

def M9_30 : List (List ℕ) := [[32, 5], [32, 5], [36], [132, 5], [68, 32, 65, 5], [5, 32, 132], [68, 32, 65, 5], [5, 32, 132], [36, 68, 65, 5], [5, 32], [68, 1], [68], [5, 68], [5], [5, 68], [36, 68, 65, 5], [36, 68, 65, 5], [36, 68, 65, 5], [36, 68, 65, 5], [36, 128, 1], [36], [5, 32], [68, 65], [68, 36, 65, 5], [36, 68, 65, 5], [68, 65, 5], [36], [36, 68, 65, 5], [36, 68, 65, 5], [36, 192, 1, 132]]

def S9_31 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,124,177,181,231], mapK [[2,33,71,124,171,181,231,249], [2,33,71,124,171,181,231,270], [2,33,71,124,171,181,270], [2,33,71,124,174,181,231], [2,33,71,124,177,181,231]]), (decK [2,33,71,124,178,181,270], mapK [[2,33,71,124,178,181,210,231], [2,33,71,124,178,181,231], [2,33,71,124,178,181,231,249], [2,33,71,124,178,181,231,270], [2,33,71,124,178,181,270]]), (decK [2,33,71,124,181,216,231,258], mapK [[2,33,71,124,181,193,231,258], [2,33,71,124,181,196,231], [2,33,71,124,181,210,223,231], [2,33,71,124,181,210,231,258], [2,33,71,124,181,216,231,258]]), (decK [2,33,71,124,181,223,231,253], mapK [[2,33,71,124,181,218,231,258], [2,33,71,124,181,220,231], [2,33,71,124,181,223,231,238], [2,33,71,124,181,223,231,249], [2,33,71,124,181,223,231,253]]), (decK [2,33,71,124,181,223,270], mapK [[2,33,71,124,181,223,231,255], [2,33,71,124,181,223,231,258], [2,33,71,124,181,223,231,270], [2,33,71,124,181,223,231,278], [2,33,71,124,181,223,270]]), (decK [2,33,71,124,181,231,249,258], mapK [[2,33,71,124,181,226,231], [2,33,71,124,181,229,231], [2,33,71,124,181,230,231], [2,33,71,124,181,231,241], [2,33,71,124,181,231,249,258]])]

def C9_31 : List (List ℕ) := flatB S9_31

def M9_31 : List (List ℕ) := [[36, 68], [5, 32], [68, 65], [36, 68, 65, 5], [36, 68, 65, 5], [36, 128, 1], [36, 68, 65, 5], [36], [5, 32], [68, 65], [5, 16], [68, 65, 5], [160, 1, 132], [20], [5, 20], [5, 20], [20, 68, 65, 5], [5, 64], [68], [5, 68], [5, 68], [5, 68], [5], [5, 68], [68, 65], [68, 65, 5], [68, 65, 5], [68, 65, 5], [20], [20]]

def S9_32 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,124,181,231,269], mapK [[2,33,71,124,181,231,258,270], [2,33,71,124,181,231,258,278], [2,33,71,124,181,231,261], [2,33,71,124,181,231,267], [2,33,71,124,181,231,269]]), (decK [2,33,71,124,181,258,270], mapK [[2,33,71,124,181,231,270,278], [2,33,71,124,181,231,278], [2,33,71,124,181,241], [2,33,71,124,181,249,258], [2,33,71,124,181,258,270]]), (decK [2,33,89,95,181,210,223,231], mapK [[2,33,71,124,181,270,278], [2,33,75,95,181,210,231], [2,33,80,124,143,181,231], [2,33,89,95,143,181,210,270], [2,33,89,95,181,210,223,231]]), (decK [2,33,95,127,181,231,258], mapK [[2,33,89,124,143,181,210,231], [2,33,95,108,143,181,210,231], [2,33,95,124,181,210,231,258], [2,33,95,127,157,181,231], [2,33,95,127,181,231,258]]), (decK [2,33,95,143,181,193,210,231,275], mapK [[2,33,95,143,181,185,210,231], [2,33,95,143,181,185,231,249], [2,33,95,143,181,193,199,210,231], [2,33,95,143,181,193,210,231,249], [2,33,95,143,181,193,210,231,275]]), (decK [2,33,95,143,181,210,235], mapK [[2,33,95,143,181,199,210,270], [2,33,95,143,181,202,210,231], [2,33,95,143,181,202,210,270], [2,33,95,143,181,210,215,270], [2,33,95,143,181,210,235]])]

def C9_32 : List (List ℕ) := flatB S9_32

def M9_32 : List (List ℕ) := [[5, 16], [5, 20], [20], [20], [20], [5], [4], [36, 20], [20], [68, 20], [4], [96, 18, 33], [36, 68, 65, 5], [130], [130], [129, 32, 192], [34, 192], [34, 16], [34, 72, 9], [18, 10], [129, 66], [32, 16], [2, 128], [130, 1], [130, 1], [66], [66], [66], [130], [34, 96]]

def S9_33 : List (List ℕ × List (List ℕ)) := [(decK [2,33,95,152,181,210,231], mapK [[2,33,95,143,181,210,237], [2,33,95,143,181,210,249,270], [2,33,95,143,181,210,270,275], [2,33,95,148,181,210,231], [2,33,95,152,181,210,231]]), (decK [2,33,95,178,181,210,231], mapK [[2,33,95,153,181,210,231], [2,33,95,155,181,210,231], [2,33,95,157,181,210,270], [2,33,95,164,181,210,231], [2,33,95,178,181,210,231]]), (decK [2,33,95,181,210,223,231,249], mapK [[2,33,95,181,193,210,231,258], [2,33,95,181,199,210,223,231], [2,33,95,181,201,210,231], [2,33,95,181,210,215,223,231], [2,33,95,181,210,223,231,249]]), (decK [2,33,95,181,210,231,257], mapK [[2,33,95,181,210,223,231,275], [2,33,95,181,210,226,231], [2,33,95,181,210,227,231], [2,33,95,181,210,231,241], [2,33,95,181,210,231,257]]), (decK [2,33,95,181,210,249,258], mapK [[2,33,95,181,210,231,261], [2,33,95,181,210,231,267], [2,33,95,181,210,231,278], [2,33,95,181,210,241], [2,33,95,181,210,249,258]]), (decK [2,33,100,143,181,210,231], mapK [[2,33,95,181,210,257], [2,33,95,181,210,258,270], [2,33,95,181,210,258,275], [2,33,95,181,210,270,278], [2,33,100,143,181,210,231]])]

def C9_33 : List (List ℕ) := flatB S9_33

def M9_33 : List (List ℕ) := [[34, 96], [130, 33], [66, 33], [34, 96, 18], [18, 64], [96, 18, 33], [34, 96, 18], [34, 96], [34, 18], [34, 96, 18], [34], [34], [10, 35], [130], [66], [66, 17], [18, 80], [18, 10], [10, 18], [10, 18], [18, 10], [18, 10], [18], [10, 48, 19], [10, 19], [10, 48, 19], [18, 10], [10, 9, 19], [18], [34, 96]]

def S9_34 : List (List ℕ × List (List ℕ)) := [(decK [2,33,124,127,143,181,231], mapK [[2,33,108,124,143,181,210,231], [2,33,110,143,181,210,231], [2,33,111,124,143,181,210,231], [2,33,114,143,181,210,231], [2,33,124,127,143,181,231]]), (decK [2,33,124,143,181,200,231], mapK [[2,33,124,133,143,181,231], [2,33,124,139,181,210,231], [2,33,124,143,160,181,231], [2,33,124,143,181,199,210,231], [2,33,124,143,181,200,231]]), (decK [2,33,124,143,181,210,231,255], mapK [[2,33,124,143,181,210,215,231], [2,33,124,143,181,210,231,238], [2,33,124,143,181,210,231,249], [2,33,124,143,181,210,231,253], [2,33,124,143,181,210,231,255]]), (decK [2,33,124,157,181,210,231], mapK [[2,33,124,143,181,210,231,258], [2,33,124,143,181,210,231,270], [2,33,124,143,181,210,231,275], [2,33,124,143,181,210,270], [2,33,124,157,181,210,231]]), (decK [2,37,71,95,107,143,181,231], mapK [[2,33,124,171,181,210,231], [2,33,124,178,181,210,231], [2,33,124,181,210,223,231], [2,33,124,181,210,231,258], [2,37,71,95,107,143,181,231]]), (decK [2,50,71,124,143,181,231], mapK [[2,39,71,124,143,181,193,231], [2,40,71,124,181,193,231], [2,50,71,95,124,143,181,231], [2,50,71,124,143,181,193,231], [2,50,71,124,143,181,231]])]

def C9_34 : List (List ℕ) := flatB S9_34

def M9_34 : List (List ℕ) := [[192, 32, 65], [96, 34], [192, 32], [34, 96, 17], [72, 32, 65, 9], [72, 32, 65, 9], [96, 16, 33], [48, 80, 65, 17], [16], [48, 96, 65, 33], [160, 1, 16], [96, 16], [17, 96], [96, 16], [32, 16], [32, 16], [32, 16], [16, 96], [96], [96, 16, 33], [96, 16, 33], [96, 16, 33], [80, 17], [16, 8], [80, 129], [132, 5], [68, 5, 65], [129], [129, 5, 132], [64]]

def S9_35 : List (List ℕ × List (List ℕ)) := [(decK [2,71,95,107,157,181,231], mapK [[2,55,71,95,124,143,181,193,231], [2,55,71,124,143,181,193,231], [2,71,79,124,143,181,231], [2,71,89,124,143,181,193,231], [2,71,95,107,157,181,231]]), (decK [2,71,95,124,181,193,231,258], mapK [[2,71,95,107,175,181,231], [2,71,95,107,181,231,258], [2,71,95,124,143,181,185,231], [2,71,95,124,143,181,193,231,249], [2,71,95,124,181,193,231,258]]), (decK [2,71,124,143,181,185,231], mapK [[2,71,104,124,143,193,231], [2,71,107,124,143,181,231], [2,71,111,124,143,181,193,231], [2,71,124,143,151,181,231], [2,71,124,143,181,185,231]]), (decK [2,71,124,143,181,193,231,249], mapK [[2,71,124,143,181,187,231], [2,71,124,143,181,193,210,231], [2,71,124,143,181,193,215,231], [2,71,124,143,181,193,231,238], [2,71,124,143,181,193,231,249]]), (decK [2,71,124,143,181,193,231,272], mapK [[2,71,124,143,181,193,231,253], [2,71,124,143,181,193,231,255], [2,71,124,143,181,193,231,258], [2,71,124,143,181,193,231,270], [2,71,124,143,181,193,231,272]]), (decK [2,71,124,181,193,223,231], mapK [[2,71,124,143,181,193,270], [2,71,124,157,181,193,231], [2,71,124,171,181,193,231], [2,71,124,178,181,193,231], [2,71,124,181,193,223,231]])]

def C9_35 : List (List ℕ) := flatB S9_35

def M9_35 : List (List ℕ) := [[4, 1], [132, 32], [66, 65, 3], [130, 1], [40, 66, 3], [40, 66, 3], [24, 10], [129], [3], [3], [66, 65, 3], [66, 32, 65, 3], [130, 1], [34, 66, 65, 3], [66], [18, 66, 65, 3], [192, 1, 130], [130, 1], [66, 1], [66, 16], [3], [66, 1], [3], [3], [66, 1], [66, 65], [66, 65, 3], [66, 65, 3], [66, 65, 3], [66, 65, 3]]

def S9_36 : List (List ℕ × List (List ℕ)) := [(decK [2,124,143,181,193,210,231], mapK [[2,71,124,181,193,226,231], [2,71,124,181,193,231,258], [2,124,143,181,193,210,231]])]

def C9_36 : List (List ℕ) := flatB S9_36

def M9_36 : List (List ℕ) := [[66, 65, 3], [2], [96, 33]]

def W9 : List (List ℕ × List (List ℕ)) := S9_0 ++ (S9_1 ++ (S9_2 ++ (S9_3 ++ (S9_4 ++ (S9_5 ++ (S9_6 ++ (S9_7 ++ (S9_8 ++ (S9_9 ++ (S9_10 ++ (S9_11 ++ (S9_12 ++ (S9_13 ++ (S9_14 ++ (S9_15 ++ (S9_16 ++ (S9_17 ++ (S9_18 ++ (S9_19 ++ (S9_20 ++ (S9_21 ++ (S9_22 ++ (S9_23 ++ (S9_24 ++ (S9_25 ++ (S9_26 ++ (S9_27 ++ (S9_28 ++ (S9_29 ++ (S9_30 ++ (S9_31 ++ (S9_32 ++ (S9_33 ++ (S9_34 ++ (S9_35 ++ (S9_36))))))))))))))))))))))))))))))))))))

def S8_0 : List (List ℕ × List (List ℕ)) := [(decK [1,4,33,71,124,143,181,231], mapK [[1,0,33,71,95,143,181,231], [1,0,33,71,124,143,181,231], [1,3,33,71,124,143,181,231], [1,4,33,71,95,143,181,231], [1,4,33,71,124,143,181,231]]), (decK [1,6,33,71,124,143,181,231], mapK [[1,4,33,95,143,181,210,231], [1,4,33,124,143,181,210,231], [1,5,9,33,71,143,181,231], [1,6,33,71,95,143,181,231], [1,6,33,71,124,143,181,231]]), (decK [1,9,33,71,95,143,181,270], mapK [[1,7,9,33,71,124,181,231], [1,8,9,33,71,124,143,181], [1,9,14,71,124,143,181,231], [1,9,33,40,71,124,181,231], [1,9,33,71,95,143,181,270]]), (decK [1,9,33,71,124,143,181,270], mapK [[1,9,33,71,95,181,223,231], [1,9,33,71,124,143,181,231], [1,9,33,71,124,143,181,231,270], [1,9,33,71,124,143,181,240], [1,9,33,71,124,143,181,270]]), (decK [1,9,33,71,124,181,223,231], mapK [[1,9,33,71,124,157,181,231], [1,9,33,71,124,159,181,231], [1,9,33,71,124,171,181,231], [1,9,33,71,124,178,181,231], [1,9,33,71,124,181,223,231]]), (decK [2,12,14,33,95,143,270,275], mapK [[1,9,33,71,124,181,231,258], [1,9,35,71,124,143,181,231], [1,9,71,124,143,181,193,231], [2,12,14,33,71,95,270,278], [2,12,14,33,95,143,270,275]])]

def C8_0 : List (List ℕ) := flatB S8_0

def M8_0 : List (List ℕ) := [[4, 128], [128, 1], [72], [4, 128], [128, 64, 1], [4, 128], [128, 32, 1], [65, 128], [4, 128], [128, 1], [128, 1, 64], [128, 1, 2], [64, 128, 1], [129, 64], [4, 128], [4, 128], [128, 1, 64], [64], [128, 1, 64], [128, 1], [128, 1, 64], [128, 1, 64], [128, 1, 64], [128, 1, 64], [128, 1], [32], [65, 128], [128, 1], [16], [0]]

def S8_1 : List (List ℕ × List (List ℕ)) := [(decK [2,14,30,71,95,181,231,278], mapK [[2,12,14,71,124,143,270], [2,14,22,33,71,95,270,278], [2,14,22,33,95,143,270,275], [2,14,22,71,124,143,270], [2,14,30,71,95,181,231,278]]), (decK [2,14,31,95,143,181,270,275], mapK [[2,14,30,71,95,181,258,270], [2,14,30,71,95,181,270,278], [2,14,30,95,143,181,249,270], [2,14,30,95,143,181,270,275], [2,14,31,95,143,181,270,275]]), (decK [2,14,33,48,71,95,258,270], mapK [[2,14,32,71,95,181,231,278], [2,14,32,71,95,181,270,278], [2,14,33,40,95,181,249,270], [2,14,33,40,95,181,270,275], [2,14,33,48,71,95,258,270]]), (decK [2,14,33,59,71,95,181,270], mapK [[2,14,33,48,71,95,270,278], [2,14,33,48,95,143,270,275], [2,14,33,48,95,181,249,258], [2,14,33,52,95,181,231,249], [2,14,33,59,71,95,181,270]]), (decK [2,14,33,71,95,164,181,270], mapK [[2,14,33,67,71,95,181,231], [2,14,33,67,71,95,181,270], [2,14,33,71,94,181,231,278], [2,14,33,71,94,181,270,278], [2,14,33,71,95,164,181,270]]), (decK [2,14,33,71,95,181,231,247], mapK [[2,14,33,71,95,165,181,231], [2,14,33,71,95,165,181,270], [2,14,33,71,95,181,206,231], [2,14,33,71,95,181,228,231], [2,14,33,71,95,181,231,247]])]

def C8_1 : List (List ℕ) := flatB S8_1

def M8_1 : List (List ℕ) := [[64, 1], [16], [0], [65], [1], [33], [1], [0], [0], [0], [1], [1], [4], [4], [16], [16], [0], [0], [4], [5], [5], [5], [8], [8], [8], [8], [8], [5], [8], [8]]

def S8_2 : List (List ℕ × List (List ℕ)) := [(decK [2,14,33,71,95,181,231,280], mapK [[2,14,33,71,95,181,231,264], [2,14,33,71,95,181,231,273], [2,14,33,71,95,181,231,278], [2,14,33,71,95,181,231,279], [2,14,33,71,95,181,231,280]]), (decK [2,14,33,71,95,181,241,270], mapK [[2,14,33,71,95,181,231,281], [2,14,33,71,95,181,235,278], [2,14,33,71,95,181,235,279], [2,14,33,71,95,181,241], [2,14,33,71,95,181,241,270]]), (decK [2,14,33,71,95,181,245,264], mapK [[2,14,33,71,95,181,241,273], [2,14,33,71,95,181,242], [2,14,33,71,95,181,243], [2,14,33,71,95,181,245,258], [2,14,33,71,95,181,245,264]]), (decK [2,14,33,71,95,181,259,270], mapK [[2,14,33,71,95,181,247], [2,14,33,71,95,181,249,278], [2,14,33,71,95,181,257], [2,14,33,71,95,181,258,271], [2,14,33,71,95,181,259,270]]), (decK [2,14,33,71,95,181,270,278], mapK [[2,14,33,71,95,181,259,271], [2,14,33,71,95,181,261,270], [2,14,33,71,95,181,267,270], [2,14,33,71,95,181,270,273], [2,14,33,71,95,181,270,278]]), (decK [2,14,33,71,95,181,271,279], mapK [[2,14,33,71,95,181,270,279], [2,14,33,71,95,181,270,280], [2,14,33,71,95,181,270,281], [2,14,33,71,95,181,271,278], [2,14,33,71,95,181,271,279]])]

def C8_2 : List (List ℕ) := flatB S8_2

def M8_2 : List (List ℕ) := [[8], [8], [8], [8], [8], [8], [8], [8], [40, 65], [40, 1], [36], [65, 40], [36, 65], [40], [8], [65, 12], [5], [40, 65], [36], [36], [8, 32], [36], [36], [136], [8], [8], [8], [8], [8], [8]]

def S8_3 : List (List ℕ × List (List ℕ)) := [(decK [2,14,33,71,100,181,258,270], mapK [[2,14,33,71,95,181,273], [2,14,33,71,95,181,275,278], [2,14,33,71,100,181,231,278], [2,14,33,71,100,181,241], [2,14,33,71,100,181,258,270]]), (decK [2,14,33,71,124,181,270,278], mapK [[2,14,33,71,100,181,270,278], [2,14,33,71,124,181,231,278], [2,14,33,71,124,181,241], [2,14,33,71,124,181,258,270], [2,14,33,71,124,181,270,278]]), (decK [2,14,33,95,143,181,249,270], mapK [[2,14,33,93,143,181,270,275], [2,14,33,95,141,181,249,270], [2,14,33,95,142,181,270,275], [2,14,33,95,143,181,245,249], [2,14,33,95,143,181,249,270]]), (decK [2,14,33,95,143,181,270,275], mapK [[2,14,33,95,143,181,249,271], [2,14,33,95,143,181,249,272], [2,14,33,95,143,181,249,276], [2,14,33,95,143,181,249,278], [2,14,33,95,143,181,270,275]]), (decK [2,14,33,95,148,181,249,270], mapK [[2,14,33,95,143,181,271,275], [2,14,33,95,143,181,272,275], [2,14,33,95,143,181,275,276], [2,14,33,95,143,181,275,278], [2,14,33,95,148,181,249,270]]), (decK [2,14,33,95,171,181,249,270], mapK [[2,14,33,95,148,181,270,275], [2,14,33,95,157,181,249,270], [2,14,33,95,157,181,270,275], [2,14,33,95,161,181,231,249], [2,14,33,95,171,181,249,270]])]

def C8_3 : List (List ℕ) := flatB S8_3

def M8_3 : List (List ℕ) := [[72, 9], [5], [8], [33, 64, 9], [8, 32], [8], [8], [33, 64, 9], [136, 32], [8], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0]]

def S8_4 : List (List ℕ × List (List ℕ)) := [(decK [2,14,33,95,181,196,231,249], mapK [[2,14,33,95,171,181,270,275], [2,14,33,95,180,181,249,258], [2,14,33,95,181,185,249,258], [2,14,33,95,181,193,249,258], [2,14,33,95,181,196,231,249]]), (decK [2,14,33,95,181,210,270,278], mapK [[2,14,33,95,181,210,231,278], [2,14,33,95,181,210,241], [2,14,33,95,181,210,257], [2,14,33,95,181,210,258,270], [2,14,33,95,181,210,270,278]]), (decK [2,14,33,95,181,223,231,249], mapK [[2,14,33,95,181,216,249,258], [2,14,33,95,181,219,231,249], [2,14,33,95,181,221,231,249], [2,14,33,95,181,222,231,249], [2,14,33,95,181,223,231,249]]), (decK [2,14,33,95,181,223,249,258], mapK [[2,14,33,95,181,223,231,275], [2,14,33,95,181,223,235,249], [2,14,33,95,181,223,238,249], [2,14,33,95,181,223,249,253], [2,14,33,95,181,223,249,258]]), (decK [2,14,33,95,181,226,231,249], mapK [[2,14,33,95,181,223,249,270], [2,14,33,95,181,223,249,278], [2,14,33,95,181,223,270,275], [2,14,33,95,181,225,231,249], [2,14,33,95,181,226,231,249]]), (decK [2,14,33,95,181,249,258], mapK [[2,14,33,95,181,229,231,249], [2,14,33,95,181,231,249,278], [2,14,33,95,181,231,275,278], [2,14,33,95,181,241,249], [2,14,33,95,181,249,258]])]

def C8_4 : List (List ℕ) := flatB S8_4

def M8_4 : List (List ℕ) := [[0], [1], [16], [0], [4], [32], [20, 65], [20, 65], [20], [32], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [16], [16]]

def S8_5 : List (List ℕ × List (List ℕ)) := [(decK [2,14,33,95,181,249,267], mapK [[2,14,33,95,181,249,258,270], [2,14,33,95,181,249,258,278], [2,14,33,95,181,249,259], [2,14,33,95,181,249,261], [2,14,33,95,181,249,267]]), (decK [2,14,33,95,181,270,275,278], mapK [[2,14,33,95,181,249,270,278], [2,14,33,95,181,249,278], [2,14,33,95,181,258,270,275], [2,14,33,95,181,258,275], [2,14,33,95,181,270,275,278]]), (decK [2,14,33,100,181,249,258], mapK [[2,14,33,95,181,275,278], [2,14,33,100,143,181,249,270], [2,14,33,100,143,181,270,275], [2,14,33,100,181,223,231,249], [2,14,33,100,181,249,258]]), (decK [2,14,40,71,124,181,231], mapK [[2,14,33,124,143,181,249,270], [2,14,33,124,143,181,270,275], [2,14,33,124,181,223,231,249], [2,14,33,124,181,249,258], [2,14,40,71,124,181,231]]), (decK [2,14,40,124,181,210,231], mapK [[2,14,40,71,124,181,231,270], [2,14,40,71,124,181,235], [2,14,40,71,124,181,241], [2,14,40,71,124,181,270], [2,14,40,124,181,210,231]]), (decK [2,14,48,71,124,143,231,270], mapK [[2,14,40,124,181,231,249], [2,14,44,71,124,181,231], [2,14,45,71,124,181,231], [2,14,47,71,124,181,231], [2,14,48,71,124,143,231,270]])]

def C8_5 : List (List ℕ) := flatB S8_5

def M8_5 : List (List ℕ) := [[16], [20], [16], [16], [16], [0], [64], [16], [16], [0], [64], [0], [0], [0], [16], [128], [0], [0], [16], [65, 32], [32], [65, 32], [65, 32], [65], [16, 64, 1], [16], [65, 32], [32, 64, 1], [32, 64, 1], [128]]

def S8_6 : List (List ℕ × List (List ℕ)) := [(decK [2,14,55,71,124,143,181,270], mapK [[2,14,48,71,124,143,270], [2,14,48,71,124,181,231,258], [2,14,48,124,143,181,231,249], [2,14,52,71,124,181,231], [2,14,55,71,124,143,181,270]]), (decK [2,14,71,74,124,181,231], mapK [[2,14,55,71,124,181,223,231], [2,14,59,71,124,181,231], [2,14,63,71,124,143,181,231], [2,14,63,71,124,143,181,270], [2,14,71,74,124,181,231]]), (decK [2,14,71,95,124,181,258,270], mapK [[2,14,71,75,124,181,231], [2,14,71,95,115,143,181,270], [2,14,71,95,124,181,231,278], [2,14,71,95,124,181,241], [2,14,71,95,124,181,258,270]]), (decK [2,14,71,104,124,223,231], mapK [[2,14,71,95,124,181,270,278], [2,14,71,104,124,143,231,270], [2,14,71,104,124,143,270], [2,14,71,104,124,181,231,258], [2,14,71,104,124,223,231]]), (decK [2,14,71,119,143,181,231], mapK [[2,14,71,111,124,143,181,270], [2,14,71,111,124,181,223,231], [2,14,71,111,124,181,258], [2,14,71,115,124,143,181,270], [2,14,71,119,143,181,231]]), (decK [2,14,71,124,130,181,231], mapK [[2,14,71,119,143,181,231,270], [2,14,71,119,143,181,270], [2,14,71,124,125,181,231], [2,14,71,124,126,181,231], [2,14,71,124,130,181,231]])]

def C8_6 : List (List ℕ) := flatB S8_6

def M8_6 : List (List ℕ) := [[64, 1], [1], [1], [65], [0], [0], [32], [1], [128], [65, 32], [65, 32], [128], [0], [65, 32], [32], [0], [128], [65], [32, 1], [65], [128], [128], [32], [128], [65, 32], [32], [65], [65, 32], [65, 32], [65, 32]]

def S8_7 : List (List ℕ × List (List ℕ)) := [(decK [2,14,71,124,141,181,231], mapK [[2,14,71,124,131,181,231], [2,14,71,124,132,143,231], [2,14,71,124,134,143,181], [2,14,71,124,139,181,231], [2,14,71,124,141,181,231]]), (decK [2,14,71,124,143,181,231,270], mapK [[2,14,71,124,143,181,202,231], [2,14,71,124,143,181,217,231], [2,14,71,124,143,181,231], [2,14,71,124,143,181,231,245], [2,14,71,124,143,181,231,270]]), (decK [2,14,71,124,143,181,231,278], mapK [[2,14,71,124,143,181,231,271], [2,14,71,124,143,181,231,272], [2,14,71,124,143,181,231,276], [2,14,71,124,143,181,231,277], [2,14,71,124,143,181,231,278]]), (decK [2,14,71,124,143,181,235,270], mapK [[2,14,71,124,143,181,232], [2,14,71,124,143,181,233], [2,14,71,124,143,181,234], [2,14,71,124,143,181,235], [2,14,71,124,143,181,235,270]]), (decK [2,14,71,124,143,181,240], mapK [[2,14,71,124,143,181,235,271], [2,14,71,124,143,181,236], [2,14,71,124,143,181,238,270], [2,14,71,124,143,181,239], [2,14,71,124,143,181,240]]), (decK [2,14,71,124,143,181,253,270], mapK [[2,14,71,124,143,181,241], [2,14,71,124,143,181,245], [2,14,71,124,143,181,249,270], [2,14,71,124,143,181,252], [2,14,71,124,143,181,253,270]])]

def C8_7 : List (List ℕ) := flatB S8_7

def M8_7 : List (List ℕ) := [[65, 32], [65, 16], [65, 16], [65, 32], [65, 32], [129], [1, 128, 32], [65, 32], [32], [32], [32], [0], [64], [0], [64], [65, 32], [65, 32], [65, 32], [65, 32], [1, 128, 32], [128, 32], [65, 32], [32, 128], [32, 64, 1], [64, 32, 1], [65, 32], [65], [128, 1], [65, 32], [32]]

def S8_8 : List (List ℕ × List (List ℕ)) := [(decK [2,14,71,124,143,181,270], mapK [[2,14,71,124,143,181,254], [2,14,71,124,143,181,255,270], [2,14,71,124,143,181,256], [2,14,71,124,143,181,258,270], [2,14,71,124,143,181,270]]), (decK [2,14,71,124,143,181,270,277], mapK [[2,14,71,124,143,181,270,271], [2,14,71,124,143,181,270,272], [2,14,71,124,143,181,270,275], [2,14,71,124,143,181,270,276], [2,14,71,124,143,181,270,277]]), (decK [2,14,71,124,147,181,231], mapK [[2,14,71,124,143,181,270,278], [2,14,71,124,143,181,271], [2,14,71,124,144,181,231], [2,14,71,124,146,181,231], [2,14,71,124,147,181,231]]), (decK [2,14,71,124,149,181,231], mapK [[2,14,71,124,148,181,231], [2,14,71,124,148,181,231,270], [2,14,71,124,148,181,235], [2,14,71,124,148,181,270], [2,14,71,124,149,181,231]]), (decK [2,14,71,124,157,181,235], mapK [[2,14,71,124,154,181,231], [2,14,71,124,156,181,231], [2,14,71,124,157,181,231], [2,14,71,124,157,181,231,270], [2,14,71,124,157,181,235]]), (decK [2,14,71,124,164,181,231], mapK [[2,14,71,124,157,181,270], [2,14,71,124,158,181,231], [2,14,71,124,159,181,231], [2,14,71,124,161,181,231], [2,14,71,124,164,181,231]])]

def C8_8 : List (List ℕ) := flatB S8_8

def M8_8 : List (List ℕ) := [[65, 32], [32, 128], [65, 32], [32], [65], [0], [0], [64], [64], [0], [64], [64], [65, 32], [65, 32], [65, 32], [65, 32], [32], [65, 32], [65], [65, 32], [65, 32], [65, 32], [65, 32], [32], [65, 32], [65], [65, 32], [65, 32], [65], [32]]

def S8_9 : List (List ℕ × List (List ℕ)) := [(decK [2,14,71,124,171,181,235], mapK [[2,14,71,124,169,181,231], [2,14,71,124,170,181,231], [2,14,71,124,171,181,231], [2,14,71,124,171,181,231,270], [2,14,71,124,171,181,235]]), (decK [2,14,71,124,178,181,231], mapK [[2,14,71,124,171,181,270], [2,14,71,124,172,181,231], [2,14,71,124,174,181,231], [2,14,71,124,177,181,231], [2,14,71,124,178,181,231]]), (decK [2,14,71,124,181,193,231,258], mapK [[2,14,71,124,178,181,231,270], [2,14,71,124,178,181,235], [2,14,71,124,178,181,270], [2,14,71,124,181,185,231,258], [2,14,71,124,181,193,231,258]]), (decK [2,14,71,124,181,223,231], mapK [[2,14,71,124,181,196,231], [2,14,71,124,181,216,231,258], [2,14,71,124,181,218,231,258], [2,14,71,124,181,220,231], [2,14,71,124,181,223,231]]), (decK [2,14,71,124,181,223,231,255], mapK [[2,14,71,124,181,223,231,235], [2,14,71,124,181,223,231,238], [2,14,71,124,181,223,231,249], [2,14,71,124,181,223,231,253], [2,14,71,124,181,223,231,255]]), (decK [2,14,71,124,181,223,270], mapK [[2,14,71,124,181,223,231,258], [2,14,71,124,181,223,231,270], [2,14,71,124,181,223,231,278], [2,14,71,124,181,223,235], [2,14,71,124,181,223,270]])]

def C8_9 : List (List ℕ) := flatB S8_9

def M8_9 : List (List ℕ) := [[65, 32], [65, 32], [65, 32], [32], [65, 32], [65], [65, 32], [65, 32], [65, 32], [65, 32], [32], [65, 32], [65], [16], [4], [65], [0], [16], [65, 16], [65], [0], [0], [64], [0], [64], [64], [0], [64], [65], [65]]

def S8_10 : List (List ℕ × List (List ℕ)) := [(decK [2,14,71,124,181,231,241], mapK [[2,14,71,124,181,225,231], [2,14,71,124,181,226,231], [2,14,71,124,181,229,231], [2,14,71,124,181,230,231], [2,14,71,124,181,231,241]]), (decK [2,14,71,124,181,231,261], mapK [[2,14,71,124,181,231,258], [2,14,71,124,181,231,258,270], [2,14,71,124,181,231,258,278], [2,14,71,124,181,231,259], [2,14,71,124,181,231,261]]), (decK [2,14,71,124,181,235,258], mapK [[2,14,71,124,181,231,267], [2,14,71,124,181,231,269], [2,14,71,124,181,231,270,278], [2,14,71,124,181,231,278], [2,14,71,124,181,235,258]]), (decK [2,14,71,124,181,270,278], mapK [[2,14,71,124,181,235,259], [2,14,71,124,181,241], [2,14,71,124,181,249,258], [2,14,71,124,181,258,270], [2,14,71,124,181,270,278]]), (decK [2,14,95,124,181,223,231,249], mapK [[2,14,80,124,143,181,231], [2,14,84,124,143,181,231], [2,14,95,124,143,181,249,270], [2,14,95,124,143,181,270,275], [2,14,95,124,181,223,231,249]]), (decK [2,14,124,133,143,181,231], mapK [[2,14,95,124,181,249,258], [2,14,104,124,143,181,231,249], [2,14,124,127,143,181,231], [2,14,124,128,143,181,231], [2,14,124,133,143,181,231]])]

def C8_10 : List (List ℕ) := flatB S8_10

def M8_10 : List (List ℕ) := [[65], [65], [65], [65], [16], [16], [16], [16], [16], [16], [16], [16], [0], [0], [16], [16], [16, 32], [16], [64, 16], [0], [65, 32], [65, 32], [0], [0], [0], [16], [32], [65, 32], [65, 32], [65, 32]]

def S8_11 : List (List ℕ × List (List ℕ)) := [(decK [2,14,124,143,163,181,231], mapK [[2,14,124,135,143,181,231], [2,14,124,139,181,210,231], [2,14,124,141,181,231,249], [2,14,124,143,160,181,231], [2,14,124,143,163,181,231]]), (decK [2,14,124,143,181,210,231], mapK [[2,14,124,143,180,181,231,249], [2,14,124,143,181,185,231,249], [2,14,124,143,181,193,231,249], [2,14,124,143,181,200,231], [2,14,124,143,181,210,231]]), (decK [2,14,124,143,181,218,231,249], mapK [[2,14,124,143,181,210,231,270], [2,14,124,143,181,210,235], [2,14,124,143,181,210,270], [2,14,124,143,181,216,231,249], [2,14,124,143,181,218,231,249]]), (decK [2,14,124,143,181,231,275], mapK [[2,14,124,143,181,223,231,249], [2,14,124,143,181,231,249], [2,14,124,143,181,231,249,270], [2,14,124,143,181,231,270,275], [2,14,124,143,181,231,275]]), (decK [2,14,124,143,181,249,258], mapK [[2,14,124,143,181,235,249], [2,14,124,143,181,238,249], [2,14,124,143,181,249,253], [2,14,124,143,181,249,255], [2,14,124,143,181,249,258]]), (decK [2,14,124,157,181,210,231], mapK [[2,14,124,143,181,249,270], [2,14,124,143,181,270,275], [2,14,124,148,181,210,231], [2,14,124,148,181,231,249], [2,14,124,157,181,210,231]])]

def C8_11 : List (List ℕ) := flatB S8_11

def M8_11 : List (List ℕ) := [[32], [16, 64, 1], [16], [65, 32], [65, 32], [1], [16], [0], [65, 16], [16, 64, 1], [16], [64, 16, 1], [64, 1], [0], [0], [0], [16], [16], [0], [16], [16], [16], [16], [16], [16], [64], [0], [16, 64, 1], [16], [16, 64, 1]]

def S8_12 : List (List ℕ × List (List ℕ)) := [(decK [2,14,124,178,181,231,249], mapK [[2,14,124,157,181,231,249], [2,14,124,171,181,210,231], [2,14,124,171,181,231,249], [2,14,124,178,181,210,231], [2,14,124,178,181,231,249]]), (decK [2,14,124,181,249,258], mapK [[2,14,124,181,210,223,231], [2,14,124,181,210,231,258], [2,14,124,181,223,231,249], [2,14,124,181,231,249,258], [2,14,124,181,249,258]]), (decK [2,22,33,44,71,95,270], mapK [[2,17,71,124,143,181,231], [2,17,124,127,143,181,231], [2,20,71,124,143,181,231], [2,20,124,143,160,181,231], [2,22,33,44,71,95,270]]), (decK [2,22,33,71,95,206,231], mapK [[2,22,33,63,71,124,143,270], [2,22,33,67,71,95,270], [2,22,33,71,89,95,270,278], [2,22,33,71,95,197,231], [2,22,33,71,95,206,231]]), (decK [2,23,124,143,181,200,231], mapK [[2,22,33,71,95,275,278], [2,22,33,71,124,143,270,275], [2,22,33,71,124,270,278], [2,23,71,124,143,181,231], [2,23,124,143,181,200,231]]), (decK [2,24,33,71,95,181,270,278], mapK [[2,24,33,71,95,181,231,278], [2,24,33,71,95,181,241], [2,24,33,71,95,181,257], [2,24,33,71,95,181,258,270], [2,24,33,71,95,181,270,278]])]

def C8_12 : List (List ℕ) := flatB S8_12

def M8_12 : List (List ℕ) := [[16], [16, 64, 1], [16], [16, 64, 1], [16], [64, 1], [8], [0], [8], [8], [65, 32], [65, 32], [65, 32], [65, 32], [68, 17], [16], [20, 12], [8, 5], [68, 9], [36, 9], [5], [8], [9], [65, 32], [65, 16], [4], [33, 72, 9], [33, 72, 9], [36], [4]]

def S8_13 : List (List ℕ × List (List ℕ)) := [(decK [2,24,33,95,181,210,257], mapK [[2,24,33,95,143,181,249,270], [2,24,33,95,143,181,270,275], [2,24,33,95,181,210,231,278], [2,24,33,95,181,210,241], [2,24,33,95,181,210,257]]), (decK [2,24,33,95,181,249,258], mapK [[2,24,33,95,181,210,258,270], [2,24,33,95,181,210,270,278], [2,24,33,95,181,223,231,249], [2,24,33,95,181,223,231,275], [2,24,33,95,181,249,258]]), (decK [2,24,71,124,143,181,231], mapK [[2,24,33,95,181,258,275], [2,24,40,71,124,181,231], [2,24,40,124,181,210,231], [2,24,71,124,139,181,231], [2,24,71,124,143,181,231]]), (decK [2,24,71,124,157,181,231], mapK [[2,24,71,124,143,181,231,270], [2,24,71,124,143,181,237], [2,24,71,124,143,181,270], [2,24,71,124,155,181,231], [2,24,71,124,157,181,231]]), (decK [2,24,80,124,143,181,231], mapK [[2,24,71,124,171,181,231], [2,24,71,124,178,181,231], [2,24,71,124,181,223,231], [2,24,71,124,181,231,258], [2,24,80,124,143,181,231]]), (decK [2,24,124,143,181,210,231,270], mapK [[2,24,95,181,193,210,231,258], [2,24,124,133,143,181,231], [2,24,124,139,181,210,231], [2,24,124,143,181,210,231], [2,24,124,143,181,210,231,270]])]

def C8_13 : List (List ℕ) := flatB S8_13

def M8_13 : List (List ℕ) := [[0], [0], [32], [65, 36, 16], [65, 36, 16], [20], [32], [0], [0], [16], [16], [65, 32], [16, 64, 1], [65, 32], [65, 32], [32], [65, 32], [65], [65, 32], [65, 32], [65, 32], [65, 32], [65], [16], [65, 32], [32, 8], [65, 32], [16, 64, 1], [16, 64, 1], [16]]

def S8_14 : List (List ℕ × List (List ℕ)) := [(decK [2,24,124,155,181,210,231], mapK [[2,24,124,143,181,210,237], [2,24,124,143,181,210,270], [2,24,124,143,181,231,249], [2,24,124,143,181,231,275], [2,24,124,155,181,210,231]]), (decK [2,24,124,181,210,231,258], mapK [[2,24,124,157,181,210,231], [2,24,124,171,181,210,231], [2,24,124,178,181,210,231], [2,24,124,181,210,223,231], [2,24,124,181,210,231,258]]), (decK [2,27,71,124,181,249,258], mapK [[2,27,33,71,95,181,249,278], [2,27,71,124,143,181,240], [2,27,71,124,143,181,249,270], [2,27,71,124,181,223,231,249], [2,27,71,124,181,249,258]]), (decK [2,30,33,71,95,181,275,278], mapK [[2,30,33,59,71,95,181,270], [2,30,33,67,71,95,181,231], [2,30,33,67,71,95,181,270], [2,30,33,71,95,181,249,278], [2,30,33,71,95,181,275,278]]), (decK [2,32,33,67,71,95,181,231], mapK [[2,31,33,71,95,181,275,278], [2,31,71,95,181,275,278], [2,31,71,120,143,181,270,275], [2,31,71,124,143,181,270,275], [2,32,33,67,71,95,181,231]]), (decK [2,33,39,71,124,181,231,278], mapK [[2,32,33,67,71,95,181,270], [2,32,33,71,95,181,249,278], [2,32,33,71,95,181,275,278], [2,33,39,71,115,143,181,270], [2,33,39,71,124,181,231,278]])]

def C8_14 : List (List ℕ) := flatB S8_14

def M8_14 : List (List ℕ) := [[64, 16, 1], [64, 1], [16], [16], [16, 64, 1], [16, 64, 1], [16, 64, 1], [16, 64, 1], [64, 1], [8], [5], [64, 4], [4], [64], [20], [20], [20], [20], [12], [12], [12, 2], [6], [4], [4], [20], [20], [1, 128], [12], [8], [8]]

def S8_15 : List (List ℕ × List (List ℕ)) := [(decK [2,33,39,124,143,181,270,275], mapK [[2,33,39,71,124,181,241], [2,33,39,71,124,181,258,270], [2,33,39,71,124,181,270,278], [2,33,39,124,143,181,249,270], [2,33,39,124,143,181,270,275]]), (decK [2,33,40,63,71,124,181,231], mapK [[2,33,39,124,181,223,231,249], [2,33,39,124,181,249,258], [2,33,40,50,95,181,231,249], [2,33,40,55,71,124,181,270], [2,33,40,63,71,124,181,231]]), (decK [2,33,40,95,181,185,231,249], mapK [[2,33,40,63,71,124,181,270], [2,33,40,71,124,181,202,231], [2,33,40,71,124,181,249,270], [2,33,40,71,124,181,270,275], [2,33,40,95,181,185,231,249]]), (decK [2,33,44,71,95,181,245], mapK [[2,33,41,44,71,95,270], [2,33,43,71,124,181,231], [2,33,44,48,71,95,270], [2,33,44,71,95,150,270], [2,33,44,71,95,181,245]]), (decK [2,33,44,71,124,181,231,270], mapK [[2,33,44,71,95,181,270], [2,33,44,71,95,181,274], [2,33,44,71,109,181,231], [2,33,44,71,124,181,231], [2,33,44,71,124,181,231,270]]), (decK [2,33,44,95,181,210,270], mapK [[2,33,44,71,124,181,242], [2,33,44,71,124,181,270], [2,33,44,89,124,181,231], [2,33,44,95,181,193,231,249], [2,33,44,95,181,210,270]])]

def C8_15 : List (List ℕ) := flatB S8_15

def M8_15 : List (List ℕ) := [[32, 64, 9], [8, 32], [8], [0], [0], [0], [16], [2], [1], [1], [16], [1], [8], [8], [2], [66, 17], [65, 9], [66, 17], [66, 9], [66, 9], [66, 9], [72, 2], [66, 9], [65, 40], [8, 32], [65, 32], [65, 9], [65], [2], [66, 33]]

def S8_16 : List (List ℕ × List (List ℕ)) := [(decK [2,33,46,71,124,181,231], mapK [[2,33,44,95,181,249,270], [2,33,44,95,181,270,275], [2,33,44,124,181,210,231], [2,33,44,124,181,231,249], [2,33,46,71,124,181,231]]), (decK [2,33,47,71,124,181,270], mapK [[2,33,47,71,95,181,270], [2,33,47,71,124,181,231], [2,33,47,71,124,181,231,270], [2,33,47,71,124,181,244], [2,33,47,71,124,181,270]]), (decK [2,33,48,59,71,95,270], mapK [[2,33,47,89,124,181,231], [2,33,47,124,181,210,231], [2,33,47,124,181,231,249], [2,33,48,55,71,124,143,270], [2,33,48,59,71,95,270]]), (decK [2,33,48,71,124,143,270,275], mapK [[2,33,48,59,71,124,181,231], [2,33,48,63,71,124,143,270], [2,33,48,67,71,95,270], [2,33,48,71,95,275,278], [2,33,48,71,124,143,270,275]]), (decK [2,33,50,71,95,164,181,231], mapK [[2,33,48,71,124,181,249,258], [2,33,48,71,124,258,270], [2,33,48,71,124,270,278], [2,33,50,59,71,95,181,231], [2,33,50,71,95,164,181,231]]), (decK [2,33,50,71,95,181,231,267], mapK [[2,33,50,71,95,181,231,241], [2,33,50,71,95,181,231,258], [2,33,50,71,95,181,231,261], [2,33,50,71,95,181,231,265], [2,33,50,71,95,181,231,267]])]

def C8_16 : List (List ℕ) := flatB S8_16

def M8_16 : List (List ℕ) := [[2], [3], [65, 16, 33], [16], [65, 9], [66, 9], [32, 64, 9], [8, 32], [64, 1, 32], [72, 9], [65], [16, 64, 33], [16], [16], [3], [1], [16], [3], [3], [8], [8], [8], [8], [2, 1], [8], [8], [8], [8], [8], [8]]

def S8_17 : List (List ℕ × List (List ℕ)) := [(decK [2,33,50,71,95,181,246,265], mapK [[2,33,50,71,95,181,231,278], [2,33,50,71,95,181,231,280], [2,33,50,71,95,181,241], [2,33,50,71,95,181,246,258], [2,33,50,71,95,181,246,265]]), (decK [2,33,50,95,141,181,231,249], mapK [[2,33,50,71,95,181,249,258], [2,33,50,71,95,181,258,270], [2,33,50,71,95,181,270,278], [2,33,50,71,124,181,231,258], [2,33,50,95,141,181,231,249]]), (decK [2,33,50,95,143,181,249,258], mapK [[2,33,50,95,143,181,231,249], [2,33,50,95,143,181,238,249], [2,33,50,95,143,181,246,249], [2,33,50,95,143,181,249,253], [2,33,50,95,143,181,249,258]]), (decK [2,33,50,95,162,181,231,249], mapK [[2,33,50,95,143,181,249,270], [2,33,50,95,143,181,249,272], [2,33,50,95,143,181,270,275], [2,33,50,95,157,181,231,249], [2,33,50,95,162,181,231,249]]), (decK [2,33,50,95,181,231,249,258], mapK [[2,33,50,95,171,181,231,249], [2,33,50,95,181,193,249,258], [2,33,50,95,181,223,231,249], [2,33,50,95,181,226,231,249], [2,33,50,95,181,231,249,258]]), (decK [2,33,52,55,71,124,181,231], mapK [[2,33,50,95,181,249,258], [2,33,50,124,143,181,231,249], [2,33,51,71,124,181,231,258], [2,33,51,124,143,181,231,249], [2,33,52,55,71,124,181,231]])]

def C8_17 : List (List ℕ) := flatB S8_17

def M8_17 : List (List ℕ) := [[8], [8], [65, 9], [8], [0], [1, 2], [34], [8], [40], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [16], [32], [40], [32], [1]]

def S8_18 : List (List ℕ × List (List ℕ)) := [(decK [2,33,53,71,124,181,231], mapK [[2,33,52,71,124,181,231,249], [2,33,53,71,95,181,231], [2,33,53,71,95,181,248], [2,33,53,71,95,181,270], [2,33,53,71,124,181,231]]), (decK [2,33,55,71,104,124,223,231], mapK [[2,33,53,95,181,193,231,249], [2,33,53,95,181,231,249], [2,33,54,71,95,181,231], [2,33,54,71,124,181,231], [2,33,55,71,104,124,223,231]]), (decK [2,33,55,71,124,143,181,270], mapK [[2,33,55,71,111,124,181,223], [2,33,55,71,119,143,181,270], [2,33,55,71,124,143,181,217], [2,33,55,71,124,143,181,245], [2,33,55,71,124,143,181,270]]), (decK [2,33,55,71,124,178,181,270], mapK [[2,33,55,71,124,157,181,270], [2,33,55,71,124,161,181,231], [2,33,55,71,124,164,181,270], [2,33,55,71,124,171,181,270], [2,33,55,71,124,178,181,270]]), (decK [2,33,55,71,124,181,229,231], mapK [[2,33,55,71,124,181,196,231], [2,33,55,71,124,181,223,270], [2,33,55,71,124,181,226,231], [2,33,55,71,124,181,228,231], [2,33,55,71,124,181,229,231]]), (decK [2,33,55,124,143,181,210,270], mapK [[2,33,55,71,124,181,230,231], [2,33,55,71,124,181,231,278], [2,33,55,71,124,181,258,270], [2,33,55,71,124,181,270,278], [2,33,55,124,143,181,210,270]])]

def C8_18 : List (List ℕ) := flatB S8_18

def M8_18 : List (List ℕ) := [[64], [66, 9], [66], [66, 9], [65, 9], [2], [2], [66, 9], [72, 9], [8], [8], [8], [8], [8], [8], [8], [8], [0], [8], [8], [1], [8], [8], [0], [8], [8], [0], [0], [0], [64]]

def S8_19 : List (List ℕ × List (List ℕ)) := [(decK [2,33,57,71,124,181,223,231], mapK [[2,33,55,124,181,210,223,231], [2,33,56,71,124,143,181,270], [2,33,56,71,124,181,223,231], [2,33,57,71,124,143,181,270], [2,33,57,71,124,181,223,231]]), (decK [2,33,59,71,95,181,185,231], mapK [[2,33,58,71,124,143,181,270], [2,33,58,71,124,181,223,231], [2,33,59,71,79,95,181,231], [2,33,59,71,95,124,181,270], [2,33,59,71,95,181,185,231]]), (decK [2,33,59,71,95,181,270], mapK [[2,33,59,71,95,181,193,231], [2,33,59,71,95,181,193,241], [2,33,59,71,95,181,193,270], [2,33,59,71,95,181,245], [2,33,59,71,95,181,270]]), (decK [2,33,59,71,124,181,193,231], mapK [[2,33,59,71,95,181,273], [2,33,59,71,104,124,181,231], [2,33,59,71,111,124,181], [2,33,59,71,124,143,181,270], [2,33,59,71,124,181,193,231]]), (decK [2,33,59,71,124,181,231], mapK [[2,33,59,71,124,181,206,231], [2,33,59,71,124,181,216,231], [2,33,59,71,124,181,218,231], [2,33,59,71,124,181,223,231], [2,33,59,71,124,181,231]]), (decK [2,33,59,71,124,181,258,270], mapK [[2,33,59,71,124,181,231,270], [2,33,59,71,124,181,231,278], [2,33,59,71,124,181,241], [2,33,59,71,124,181,249], [2,33,59,71,124,181,258,270]])]

def C8_19 : List (List ℕ) := flatB S8_19

def M8_19 : List (List ℕ) := [[32], [136], [136], [8], [8], [136], [136], [72], [136, 64], [2, 1], [8, 32], [2], [8, 2], [3], [3], [2], [64, 1], [72], [8], [8, 32], [32], [40], [40], [8], [40], [8, 128, 64], [128, 32, 8], [32], [32, 8], [40, 128]]

def S8_20 : List (List ℕ × List (List ℕ)) := [(decK [2,33,59,95,181,193,210,231], mapK [[2,33,59,71,124,181,270], [2,33,59,89,95,181,193,231], [2,33,59,89,95,181,270], [2,33,59,89,124,181,231], [2,33,59,95,181,193,210,231]]), (decK [2,33,59,124,181,249,258], mapK [[2,33,59,95,181,193,215,231], [2,33,59,95,181,210,270], [2,33,59,124,181,210,231], [2,33,59,124,181,231,249], [2,33,59,124,181,249,258]]), (decK [2,33,61,71,95,181,270], mapK [[2,33,60,71,95,181,193,231], [2,33,60,71,95,181,270], [2,33,60,71,124,181,231], [2,33,61,71,95,181,193,231], [2,33,61,71,95,181,270]]), (decK [2,33,63,71,104,124,143,270], mapK [[2,33,61,71,124,181,231], [2,33,62,71,124,181,231], [2,33,63,71,95,115,143,181], [2,33,63,71,104,124,143,231], [2,33,63,71,104,124,143,270]]), (decK [2,33,63,71,124,143,181,231], mapK [[2,33,63,71,111,124,143,181], [2,33,63,71,115,124,143,181], [2,33,63,71,119,143,181,231], [2,33,63,71,119,143,181,270], [2,33,63,71,124,143,181,231]]), (decK [2,33,63,71,124,165,181,231], mapK [[2,33,63,71,124,143,181,245], [2,33,63,71,124,143,181,270], [2,33,63,71,124,157,181,231], [2,33,63,71,124,157,181,270], [2,33,63,71,124,165,181,231]])]

def C8_20 : List (List ℕ) := flatB S8_20

def M8_20 : List (List ℕ) := [[72, 32, 9], [32], [2], [32], [64, 16], [0], [3], [16, 33], [33], [65], [8, 32], [10], [40], [8, 32], [3], [32, 9], [32, 9], [8], [8], [8], [8], [8], [8], [8], [8], [8], [8], [8], [8], [8]]

def S8_21 : List (List ℕ × List (List ℕ)) := [(decK [2,33,63,71,124,178,181,270], mapK [[2,33,63,71,124,165,181,270], [2,33,63,71,124,171,181,231], [2,33,63,71,124,171,181,270], [2,33,63,71,124,178,181,231], [2,33,63,71,124,178,181,270]]), (decK [2,33,63,71,124,181,258,270], mapK [[2,33,63,71,124,181,223,231], [2,33,63,71,124,181,223,270], [2,33,63,71,124,181,231,258], [2,33,63,71,124,181,231,278], [2,33,63,71,124,181,258,270]]), (decK [2,33,65,71,124,143,181,231], mapK [[2,33,63,71,124,181,270,278], [2,33,63,124,143,181,210,270], [2,33,64,71,124,143,181,231], [2,33,64,71,124,143,181,270], [2,33,65,71,124,143,181,231]]), (decK [2,33,67,71,94,181,270], mapK [[2,33,65,71,124,143,181,270], [2,33,66,71,124,143,181,231], [2,33,66,71,124,143,181,270], [2,33,67,71,94,181,231], [2,33,67,71,94,181,270]]), (decK [2,33,67,71,95,181,231], mapK [[2,33,67,71,95,124,181,231], [2,33,67,71,95,124,181,270], [2,33,67,71,95,181,193,231], [2,33,67,71,95,181,193,270], [2,33,67,71,95,181,231]]), (decK [2,33,67,71,95,181,273], mapK [[2,33,67,71,95,181,241], [2,33,67,71,95,181,245], [2,33,67,71,95,181,247], [2,33,67,71,95,181,270], [2,33,67,71,95,181,273]])]

def C8_21 : List (List ℕ) := flatB S8_21

def M8_21 : List (List ℕ) := [[8], [8], [8], [8], [8], [8], [8], [8], [8], [8], [8], [64], [136], [136], [8], [8], [136], [136], [3], [3], [10], [10], [8, 32], [8, 2], [3], [3], [3], [2], [3], [66]]

def S8_22 : List (List ℕ × List (List ℕ)) := [(decK [2,33,67,71,124,181,231,258], mapK [[2,33,67,71,124,143,181,231], [2,33,67,71,124,143,181,270], [2,33,67,71,124,181,223,231], [2,33,67,71,124,181,231], [2,33,67,71,124,181,231,258]]), (decK [2,33,67,89,95,181,231], mapK [[2,33,67,71,124,181,231,270], [2,33,67,71,124,181,231,278], [2,33,67,71,124,181,270], [2,33,67,71,124,181,270,278], [2,33,67,89,95,181,231]]), (decK [2,33,68,71,95,181,270], mapK [[2,33,67,89,95,181,270], [2,33,67,95,181,210,270], [2,33,68,71,95,181,193,231], [2,33,68,71,95,181,231], [2,33,68,71,95,181,270]]), (decK [2,33,71,88,95,181,231], mapK [[2,33,69,71,95,181,231], [2,33,69,71,95,181,270], [2,33,71,79,95,181,249,258], [2,33,71,85,95,181,270], [2,33,71,88,95,181,231]]), (decK [2,33,71,89,124,181,241], mapK [[2,33,71,88,95,181,270], [2,33,71,89,95,181,247], [2,33,71,89,95,181,273], [2,33,71,89,124,181,231,278], [2,33,71,89,124,181,241]]), (decK [2,33,71,94,181,275,278], mapK [[2,33,71,89,124,181,258,270], [2,33,71,89,124,181,270,278], [2,33,71,93,181,275,278], [2,33,71,94,181,249,278], [2,33,71,94,181,275,278]])]

def C8_22 : List (List ℕ) := flatB S8_22

def M8_22 : List (List ℕ) := [[8], [8], [8], [9, 64, 32], [40, 128], [8, 128, 64], [128, 8], [9, 64], [8, 128], [2], [6], [3], [8, 32], [10], [10], [3], [3], [6], [6], [6], [6], [66], [66], [4], [68, 1, 32], [4], [4], [3, 5], [3], [3]]

def S8_23 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,95,124,181,275,278], mapK [[2,33,71,95,115,181,258], [2,33,71,95,115,181,278], [2,33,71,95,124,181,206,231], [2,33,71,95,124,181,249,278], [2,33,71,95,124,181,275,278]]), (decK [2,33,71,95,181,185,231,258], mapK [[2,33,71,95,150,197,231], [2,33,71,95,152,181,270], [2,33,71,95,164,181,185,231], [2,33,71,95,181,185,231,241], [2,33,71,95,181,185,231,258]]), (decK [2,33,71,95,181,185,231,279], mapK [[2,33,71,95,181,185,231,259], [2,33,71,95,181,185,231,261], [2,33,71,95,181,185,231,267], [2,33,71,95,181,185,231,278], [2,33,71,95,181,185,231,279]]), (decK [2,33,71,95,181,185,258,270], mapK [[2,33,71,95,181,185,235,258], [2,33,71,95,181,185,235,259], [2,33,71,95,181,185,241], [2,33,71,95,181,185,249,258], [2,33,71,95,181,185,258,270]]), (decK [2,33,71,95,181,189,249,258], mapK [[2,33,71,95,181,185,258,271], [2,33,71,95,181,185,270,278], [2,33,71,95,181,185,271,279], [2,33,71,95,181,188,249,258], [2,33,71,95,181,189,249,258]]), (decK [2,33,71,95,181,193,249,261], mapK [[2,33,71,95,181,191,249,258], [2,33,71,95,181,193,201,231], [2,33,71,95,181,193,206,231], [2,33,71,95,181,193,241,249], [2,33,71,95,181,193,249,261]])]

def C8_23 : List (List ℕ) := flatB S8_23

def M8_23 : List (List ℕ) := [[36], [5, 2], [6], [3], [6], [66, 5], [66, 5], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [65, 5], [3], [2], [2], [2], [1], [6], [6], [17, 2], [4, 16], [4, 2], [66], [6]]

def S8_24 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,95,181,193,275,278], mapK [[2,33,71,95,181,193,249,267], [2,33,71,95,181,193,249,278], [2,33,71,95,181,193,249,280], [2,33,71,95,181,193,258,275], [2,33,71,95,181,193,275,278]]), (decK [2,33,71,95,181,198,231], mapK [[2,33,71,95,181,197,231], [2,33,71,95,181,197,242], [2,33,71,95,181,197,270], [2,33,71,95,181,197,274], [2,33,71,95,181,198,231]]), (decK [2,33,71,95,181,206,273], mapK [[2,33,71,95,181,201,270], [2,33,71,95,181,206,231], [2,33,71,95,181,206,241], [2,33,71,95,181,206,270], [2,33,71,95,181,206,273]]), (decK [2,33,71,95,181,247,249], mapK [[2,33,71,95,181,207,231], [2,33,71,95,181,208,231], [2,33,71,95,181,214,231], [2,33,71,95,181,244], [2,33,71,95,181,247,249]]), (decK [2,33,71,95,181,249,280], mapK [[2,33,71,95,181,248], [2,33,71,95,181,249,264], [2,33,71,95,181,249,273], [2,33,71,95,181,249,278], [2,33,71,95,181,249,280]]), (decK [2,33,71,95,181,275,280], mapK [[2,33,71,95,181,249,281], [2,33,71,95,181,273,275], [2,33,71,95,181,274], [2,33,71,95,181,275,278], [2,33,71,95,181,275,280]])]

def C8_24 : List (List ℕ) := flatB S8_24

def M8_24 : List (List ℕ) := [[6], [6], [1], [18, 1], [6], [66, 5], [66, 65, 5], [66, 5], [65, 2], [66, 5], [3], [3], [3], [3], [3], [6], [3], [6], [18, 5, 36], [34], [6, 33, 36], [3], [6], [3], [6], [3], [34, 5], [36, 3], [3], [3, 5]]

def S8_25 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,104,124,143,270,275], mapK [[2,33,71,95,181,275,281], [2,33,71,100,181,185,231,258], [2,33,71,104,124,143,202,231], [2,33,71,104,124,143,249,270], [2,33,71,104,124,143,270,275]]), (decK [2,33,71,111,124,143,181,202], mapK [[2,33,71,104,124,181,249,258], [2,33,71,104,124,223,231,249], [2,33,71,104,124,231,278], [2,33,71,104,124,270,278], [2,33,71,111,124,143,181,202]]), (decK [2,33,71,117,143,181,231], mapK [[2,33,71,111,124,181,278], [2,33,71,113,124,181,258], [2,33,71,115,124,181,258], [2,33,71,115,124,181,278], [2,33,71,117,143,181,231]]), (decK [2,33,71,119,143,181,270,275], mapK [[2,33,71,117,143,181,270], [2,33,71,117,143,181,270,275], [2,33,71,118,143,181,270,275], [2,33,71,119,143,181,249,270], [2,33,71,119,143,181,270,275]]), (decK [2,33,71,121,181,231,278], mapK [[2,33,71,119,181,231,278], [2,33,71,119,181,258,270], [2,33,71,119,181,270,278], [2,33,71,120,143,181,270,275], [2,33,71,121,181,231,278]]), (decK [2,33,71,123,181,270,278], mapK [[2,33,71,121,181,270,278], [2,33,71,122,181,231,278], [2,33,71,122,181,270,278], [2,33,71,123,181,231,278], [2,33,71,123,181,270,278]])]

def C8_25 : List (List ℕ) := flatB S8_25

def M8_25 : List (List ℕ) := [[3], [2], [4], [4], [4], [32, 4], [4], [5], [5], [4], [5], [36], [36], [5], [4, 32], [4, 1], [4], [4], [4], [4], [5], [5, 16], [5], [4], [5], [5], [5], [5], [5], [5]]

def S8_26 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,124,141,181,249,270], mapK [[2,33,71,124,135,143,181,270], [2,33,71,124,135,181,223,231], [2,33,71,124,135,181,258], [2,33,71,124,136,143,181,270], [2,33,71,124,141,181,249,270]]), (decK [2,33,71,124,143,181,203,231], mapK [[2,33,71,124,142,181,270,275], [2,33,71,124,143,181,199,270], [2,33,71,124,143,181,202,231], [2,33,71,124,143,181,202,270], [2,33,71,124,143,181,203,231]]), (decK [2,33,71,124,143,181,249,272], mapK [[2,33,71,124,143,181,204,231], [2,33,71,124,143,181,205,231], [2,33,71,124,143,181,206,231], [2,33,71,124,143,181,245,249], [2,33,71,124,143,181,249,272]]), (decK [2,33,71,124,143,181,272,275], mapK [[2,33,71,124,143,181,249,276], [2,33,71,124,143,181,249,277], [2,33,71,124,143,181,249,278], [2,33,71,124,143,181,270,275], [2,33,71,124,143,181,272,275]]), (decK [2,33,71,124,157,181,202,231], mapK [[2,33,71,124,143,181,275,276], [2,33,71,124,143,181,275,277], [2,33,71,124,143,181,275,278], [2,33,71,124,152,181,231], [2,33,71,124,157,181,202,231]]), (decK [2,33,71,124,164,181,249], mapK [[2,33,71,124,157,181,249,270], [2,33,71,124,157,181,270,275], [2,33,71,124,161,181,231,249], [2,33,71,124,164,181,202,231], [2,33,71,124,164,181,249]])]

def C8_26 : List (List ℕ) := flatB S8_26

def M8_26 : List (List ℕ) := [[4], [4], [36], [4], [4], [4], [132], [5], [132], [132], [5], [132], [5], [64], [1], [1], [1], [1], [4], [4], [4], [4], [4], [65, 36], [5], [4], [4], [64], [5], [32, 4]]

def S8_27 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,124,171,181,249,270], mapK [[2,33,71,124,164,181,270], [2,33,71,124,165,181,231], [2,33,71,124,165,181,270], [2,33,71,124,171,181,202,231], [2,33,71,124,171,181,249,270]]), (decK [2,33,71,124,178,181,249,270], mapK [[2,33,71,124,171,181,270,275], [2,33,71,124,173,181,231], [2,33,71,124,176,181,231], [2,33,71,124,178,181,202,231], [2,33,71,124,178,181,249,270]]), (decK [2,33,71,124,181,195,231,258], mapK [[2,33,71,124,178,181,270,275], [2,33,71,124,180,181,249,258], [2,33,71,124,181,185,231,258], [2,33,71,124,181,193,249,258], [2,33,71,124,181,195,231,258]]), (decK [2,33,71,124,181,201,231], mapK [[2,33,71,124,181,196,231,249], [2,33,71,124,181,197,231], [2,33,71,124,181,198,231], [2,33,71,124,181,199,223,231], [2,33,71,124,181,201,231]]), (decK [2,33,71,124,181,206,231,258], mapK [[2,33,71,124,181,202,223,231], [2,33,71,124,181,202,228,231], [2,33,71,124,181,202,231,258], [2,33,71,124,181,206,231], [2,33,71,124,181,206,231,258]]), (decK [2,33,71,124,181,210,270,278], mapK [[2,33,71,124,181,210,231,278], [2,33,71,124,181,210,241], [2,33,71,124,181,210,257], [2,33,71,124,181,210,258,270], [2,33,71,124,181,210,270,278]])]

def C8_27 : List (List ℕ) := flatB S8_27

def M8_27 : List (List ℕ) := [[5], [5], [5], [5], [4], [4], [48, 64, 5], [36, 5], [5], [4], [4], [5, 32], [20], [1], [20], [64], [65, 5], [68, 5], [132], [20], [5], [5], [5], [5, 96], [20, 128], [16], [20, 1, 64], [20, 1, 64], [16], [0]]

def S8_28 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,124,181,221,231,249], mapK [[2,33,71,124,181,216,249,258], [2,33,71,124,181,217,258], [2,33,71,124,181,218,249,258], [2,33,71,124,181,219,231,249], [2,33,71,124,181,221,231,249]]), (decK [2,33,71,124,181,223,249,255], mapK [[2,33,71,124,181,222,231,249], [2,33,71,124,181,223,231,275], [2,33,71,124,181,223,238,249], [2,33,71,124,181,223,249,253], [2,33,71,124,181,223,249,255]]), (decK [2,33,71,124,181,226,231,249], mapK [[2,33,71,124,181,223,249,258], [2,33,71,124,181,223,249,270], [2,33,71,124,181,223,249,278], [2,33,71,124,181,223,270,275], [2,33,71,124,181,226,231,249]]), (decK [2,33,71,124,181,231,244], mapK [[2,33,71,124,181,228,231], [2,33,71,124,181,229,231,249], [2,33,71,124,181,230,231,249], [2,33,71,124,181,231,243], [2,33,71,124,181,231,244]]), (decK [2,33,71,124,181,231,275,278], mapK [[2,33,71,124,181,231,247], [2,33,71,124,181,231,249,278], [2,33,71,124,181,231,264], [2,33,71,124,181,231,273], [2,33,71,124,181,231,275,278]]), (decK [2,33,71,124,181,239,258], mapK [[2,33,71,124,181,231,278], [2,33,71,124,181,231,280], [2,33,71,124,181,231,281], [2,33,71,124,181,231,282], [2,33,71,124,181,239,258]])]

def C8_28 : List (List ℕ) := flatB S8_28

def M8_28 : List (List ℕ) := [[17], [5, 16], [4], [64], [64], [64], [4], [1], [1], [1], [1], [4], [1], [4], [64], [5], [64], [4], [20], [20], [5], [4, 32], [5], [5], [20], [5], [5], [5], [5], [20]]

def S8_29 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,124,181,241,249], mapK [[2,33,71,124,181,239,262], [2,33,71,124,181,240,258], [2,33,71,124,181,240,263], [2,33,71,124,181,241], [2,33,71,124,181,241,249]]), (decK [2,33,71,124,181,244], mapK [[2,33,71,124,181,241,270], [2,33,71,124,181,241,273], [2,33,71,124,181,242], [2,33,71,124,181,243], [2,33,71,124,181,244]]), (decK [2,33,71,124,181,249,258,278], mapK [[2,33,71,124,181,245,258], [2,33,71,124,181,245,264], [2,33,71,124,181,247], [2,33,71,124,181,249,258,270], [2,33,71,124,181,249,258,278]]), (decK [2,33,71,124,181,249,278], mapK [[2,33,71,124,181,249,261], [2,33,71,124,181,249,267], [2,33,71,124,181,249,269], [2,33,71,124,181,249,270,278], [2,33,71,124,181,249,278]]), (decK [2,33,71,124,181,257], mapK [[2,33,71,124,181,252,258], [2,33,71,124,181,252,266], [2,33,71,124,181,254,258], [2,33,71,124,181,254,268], [2,33,71,124,181,257]]), (decK [2,33,71,124,181,269,270], mapK [[2,33,71,124,181,258,270,275], [2,33,71,124,181,258,275], [2,33,71,124,181,261,270], [2,33,71,124,181,267,270], [2,33,71,124,181,269,270]])]

def C8_29 : List (List ℕ) := flatB S8_29

def M8_29 : List (List ℕ) := [[16, 4], [20], [16, 4], [20, 33, 5, 36], [20], [5, 16], [5, 16], [20, 33, 5, 36], [36, 24, 33, 5], [36, 16, 33, 5], [20], [5], [36, 33, 5], [132, 16], [20, 128, 64], [20], [16, 5], [16, 5], [68], [5, 64], [20], [20], [20], [5, 16], [20, 33, 5, 36], [4, 64], [20], [5, 16], [5, 16], [5, 16]]

def S8_30 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,124,181,270,281], mapK [[2,33,71,124,181,270,273], [2,33,71,124,181,270,275,278], [2,33,71,124,181,270,278], [2,33,71,124,181,270,280], [2,33,71,124,181,270,281]]), (decK [2,33,95,141,181,185,231,249], mapK [[2,33,71,124,181,270,282], [2,33,71,124,181,273], [2,33,71,124,181,275,278], [2,33,89,95,181,206,231], [2,33,95,141,181,185,231,249]]), (decK [2,33,95,143,181,185,238,249], mapK [[2,33,95,143,181,184,231,249], [2,33,95,143,181,185,231,249], [2,33,95,143,181,185,231,275], [2,33,95,143,181,185,235,249], [2,33,95,143,181,185,238,249]]), (decK [2,33,95,143,181,185,270,275], mapK [[2,33,95,143,181,185,249,253], [2,33,95,143,181,185,249,258], [2,33,95,143,181,185,249,270], [2,33,95,143,181,185,249,271], [2,33,95,143,181,185,270,275]]), (decK [2,33,95,171,181,185,231,249], mapK [[2,33,95,143,181,185,271,275], [2,33,95,148,181,185,231,249], [2,33,95,152,181,210,270], [2,33,95,157,181,185,231,249], [2,33,95,171,181,185,231,249]]), (decK [2,33,95,181,185,249,258], mapK [[2,33,95,181,185,210,231,258], [2,33,95,181,185,223,231,249], [2,33,95,181,185,225,231,249], [2,33,95,181,185,231,249,258], [2,33,95,181,185,249,258]])]

def C8_30 : List (List ℕ) := flatB S8_30

def M8_30 : List (List ℕ) := [[5], [4, 32], [5], [5], [5], [5], [36, 33], [5, 64], [34], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [66, 33], [0], [0], [32], [0], [0], [0], [40, 16]]

def S8_31 : List (List ℕ × List (List ℕ)) := [(decK [2,33,95,181,197,231,249], mapK [[2,33,95,181,193,201,210,231], [2,33,95,181,193,210,249,258], [2,33,95,181,193,210,258,275], [2,33,95,181,197,210,231], [2,33,95,181,197,231,249]]), (decK [2,33,95,181,210,249,278], mapK [[2,33,95,181,201,210,270], [2,33,95,181,206,210,231], [2,33,95,181,206,210,270], [2,33,95,181,210,242], [2,33,95,181,210,249,278]]), (decK [2,33,117,143,181,210,231], mapK [[2,33,95,181,210,260], [2,33,95,181,210,275,278], [2,33,100,143,181,185,231,249], [2,33,111,124,181,210,258], [2,33,117,143,181,210,231]]), (decK [2,33,124,143,181,199,210,270], mapK [[2,33,124,127,181,231,258], [2,33,124,133,181,231,258], [2,33,124,143,181,185,231,249], [2,33,124,143,181,195,231,249], [2,33,124,143,181,199,210,270]]), (decK [2,33,124,152,181,210,231], mapK [[2,33,124,143,181,202,210,231], [2,33,124,143,181,202,210,270], [2,33,124,143,181,210,249,270], [2,33,124,143,181,210,270,275], [2,33,124,152,181,210,231]]), (decK [2,33,124,181,210,223,231,249], mapK [[2,33,124,164,181,210,231], [2,33,124,173,181,210,231], [2,33,124,181,199,210,223,231], [2,33,124,181,201,210,231], [2,33,124,181,210,223,231,249]])]

def C8_31 : List (List ℕ) := flatB S8_31

def M8_31 : List (List ℕ) := [[64, 8], [1, 2], [1, 2], [66, 33], [2], [3], [3], [3], [18, 48], [3], [48, 18], [3], [0], [16, 32], [32, 16], [24], [9, 16], [16], [16], [64], [64], [64], [129], [32], [65, 16, 33], [32, 16], [16, 64, 33], [32], [8, 33], [64]]

def S8_32 : List (List ℕ × List (List ℕ)) := [(decK [2,33,124,181,210,231,261], mapK [[2,33,124,181,210,223,231,275], [2,33,124,181,210,227,231], [2,33,124,181,210,231,241], [2,33,124,181,210,231,257], [2,33,124,181,210,231,261]]), (decK [2,33,124,181,210,249,258], mapK [[2,33,124,181,210,231,267], [2,33,124,181,210,231,269], [2,33,124,181,210,231,278], [2,33,124,181,210,241], [2,33,124,181,210,249,258]]), (decK [2,37,71,124,143,181,231], mapK [[2,33,124,181,210,257], [2,33,124,181,210,258,270], [2,33,124,181,210,258,275], [2,33,124,181,210,270,278], [2,37,71,124,143,181,231]]), (decK [2,40,71,124,181,185,231], mapK [[2,39,71,124,181,193,231,258], [2,39,124,143,181,193,231,249], [2,40,50,71,124,181,231], [2,40,55,71,124,181,193,231], [2,40,71,124,181,185,231]]), (decK [2,49,71,124,143,181,231], mapK [[2,40,71,124,181,193,231,249], [2,42,71,124,143,181,231], [2,44,71,124,181,193,231], [2,47,71,124,181,193,231], [2,49,71,124,143,181,231]]), (decK [2,50,71,124,143,181,231], mapK [[2,50,55,71,124,143,181,231], [2,50,71,95,124,181,231,258], [2,50,71,104,124,143,231], [2,50,71,111,124,143,181,231], [2,50,71,124,143,181,231]])]

def C8_32 : List (List ℕ) := flatB S8_32

def M8_32 : List (List ℕ) := [[16], [16, 8], [16, 8], [16, 8], [16, 8], [16, 8], [16, 8], [16], [48, 8, 17], [40, 17], [48, 8, 17], [16, 8], [8, 17], [16], [65, 32], [20], [16], [65], [1], [65], [64], [65, 32], [65, 5], [68, 5], [65, 32], [0], [0], [65], [128], [65]]

def S8_33 : List (List ℕ × List (List ℕ)) := [(decK [2,50,71,124,143,181,231,255], mapK [[2,50,71,124,143,181,231,238], [2,50,71,124,143,181,231,246], [2,50,71,124,143,181,231,249], [2,50,71,124,143,181,231,253], [2,50,71,124,143,181,231,255]]), (decK [2,50,71,124,143,181,270], mapK [[2,50,71,124,143,181,231,258], [2,50,71,124,143,181,231,270], [2,50,71,124,143,181,231,272], [2,50,71,124,143,181,246], [2,50,71,124,143,181,270]]), (decK [2,50,71,124,181,193,231,258], mapK [[2,50,71,124,157,181,231], [2,50,71,124,162,181,231], [2,50,71,124,171,181,231], [2,50,71,124,178,181,231], [2,50,71,124,181,193,231,258]]), (decK [2,50,124,143,181,193,231,249], mapK [[2,50,71,124,181,223,231], [2,50,71,124,181,226,231], [2,50,71,124,181,231,258], [2,50,95,124,143,181,231,249], [2,50,124,143,181,193,231,249]]), (decK [2,55,71,104,124,143,193,231], mapK [[2,50,124,143,181,210,231], [2,50,124,143,181,231,249], [2,53,71,124,181,193,231], [2,55,71,79,124,143,181,231], [2,55,71,104,124,143,193,231]]), (decK [2,55,71,124,164,181,193,231], mapK [[2,55,71,111,124,143,181,193], [2,55,71,124,143,181,185,231], [2,55,71,124,143,181,193,270], [2,55,71,124,157,181,193,231], [2,55,71,124,164,181,193,231]])]

def C8_33 : List (List ℕ) := flatB S8_33

def M8_33 : List (List ℕ) := [[64], [0], [64], [0], [64], [0], [32], [0], [65], [65], [65], [65], [65], [65], [4], [65], [65], [16], [0], [0], [16, 64, 1], [16], [65, 5], [4], [4], [4], [0], [4], [4], [0]]

def S8_34 : List (List ℕ × List (List ℕ)) := [(decK [2,55,71,124,181,193,231,258], mapK [[2,55,71,124,171,181,193,231], [2,55,71,124,178,181,193,231], [2,55,71,124,181,193,223,231], [2,55,71,124,181,193,226,231], [2,55,71,124,181,193,231,258]]), (decK [2,59,71,95,124,181,193,231], mapK [[2,55,124,143,181,193,210,231], [2,56,71,124,143,181,193,231], [2,57,71,124,143,181,193,231], [2,58,71,124,143,181,193,231], [2,59,71,95,124,181,193,231]]), (decK [2,63,71,124,143,181,193,270], mapK [[2,59,71,124,143,181,193,231], [2,59,71,124,181,193,231], [2,59,71,124,181,193,231,258], [2,63,71,124,143,181,193,231], [2,63,71,124,143,181,193,270]]), (decK [2,71,95,124,181,185,231,258], mapK [[2,64,71,124,143,181,193,231], [2,71,79,124,143,181,231,249], [2,71,79,124,181,231,258], [2,71,89,124,181,193,231,258], [2,71,95,124,181,185,231,258]]), (decK [2,71,104,124,193,231,258], mapK [[2,71,95,124,181,193,249,258], [2,71,97,124,143,181,231], [2,71,104,124,143,185,231], [2,71,104,124,143,193,231,249], [2,71,104,124,193,231,258]]), (decK [2,71,124,135,143,181,193,231], mapK [[2,71,106,124,143,181,231], [2,71,107,124,181,231,258], [2,71,111,124,143,181,185,231], [2,71,111,124,181,193,258], [2,71,124,135,143,181,193,231]])]

def C8_34 : List (List ℕ) := flatB S8_34

def M8_34 : List (List ℕ) := [[4], [4], [4], [4], [0], [64], [132], [4], [132], [5], [4], [5, 64, 16], [128, 4], [4], [4], [132], [64], [3], [2], [0], [1], [65, 32], [65], [2], [3], [65, 32], [18], [128], [3], [2]]

def S8_35 : List (List ℕ × List (List ℕ)) := [(decK [2,71,124,143,181,185,231,235], mapK [[2,71,124,141,181,193,231,249], [2,71,124,143,145,181,231], [2,71,124,143,181,183,231], [2,71,124,143,181,185,231], [2,71,124,143,181,185,231,235]]), (decK [2,71,124,143,181,185,231,258], mapK [[2,71,124,143,181,185,231,238], [2,71,124,143,181,185,231,249], [2,71,124,143,181,185,231,253], [2,71,124,143,181,185,231,255], [2,71,124,143,181,185,231,258]]), (decK [2,71,124,143,181,185,271], mapK [[2,71,124,143,181,185,231,270], [2,71,124,143,181,185,231,271], [2,71,124,143,181,185,235], [2,71,124,143,181,185,270], [2,71,124,143,181,185,271]]), (decK [2,71,124,143,181,193,202,231], mapK [[2,71,124,143,181,188,231,249], [2,71,124,143,181,189,231,249], [2,71,124,143,181,191,231,249], [2,71,124,143,181,193,199,231], [2,71,124,143,181,193,202,231]]), (decK [2,71,124,143,181,193,249,258], mapK [[2,71,124,143,181,193,231,275], [2,71,124,143,181,193,238,249], [2,71,124,143,181,193,249,253], [2,71,124,143,181,193,249,255], [2,71,124,143,181,193,249,258]]), (decK [2,71,124,157,181,185,231], mapK [[2,71,124,143,181,193,249,270], [2,71,124,143,181,193,249,272], [2,71,124,143,181,193,270,275], [2,71,124,148,181,185,231], [2,71,124,157,181,185,231]])]

def C8_35 : List (List ℕ) := flatB S8_35

def M8_35 : List (List ℕ) := [[64], [65, 32], [65, 16], [65], [64], [64], [64], [0], [64], [0], [0], [0], [65], [65], [64], [64], [64], [64], [130], [3], [2, 16], [1], [1], [1], [1], [2], [1], [2], [65], [65]]

def S8_36 : List (List ℕ × List (List ℕ)) := [(decK [2,71,124,178,181,185,231], mapK [[2,71,124,157,181,193,231,249], [2,71,124,164,181,193,231], [2,71,124,171,181,185,231], [2,71,124,171,181,193,231,249], [2,71,124,178,181,185,231]]), (decK [2,71,124,181,193,210,231,258], mapK [[2,71,124,178,181,193,231,249], [2,71,124,181,185,223,231], [2,71,124,181,185,225,231], [2,71,124,181,185,231,258], [2,71,124,181,193,210,231,258]]), (decK [2,71,124,181,193,231,249,258], mapK [[2,71,124,181,193,215,231,258], [2,71,124,181,193,223,231,249], [2,71,124,181,193,226,231,249], [2,71,124,181,193,231,241], [2,71,124,181,193,231,249,258]]), (decK [2,71,124,181,193,231,280], mapK [[2,71,124,181,193,231,261], [2,71,124,181,193,231,267], [2,71,124,181,193,231,269], [2,71,124,181,193,231,278], [2,71,124,181,193,231,280]]), (decK [2,95,124,143,181,185,231,249], mapK [[2,71,124,181,193,241], [2,71,124,181,193,249,258], [2,71,124,181,193,258,270], [2,71,124,181,193,270,278], [2,95,124,143,181,185,231,249]]), (decK [2,124,143,181,193,210,231,275], mapK [[2,124,143,181,185,210,231], [2,124,143,181,185,231,249], [2,124,143,181,193,199,210,231], [2,124,143,181,193,210,231,249], [2,124,143,181,193,210,231,275]])]

def C8_36 : List (List ℕ) := flatB S8_36

def M8_36 : List (List ℕ) := [[64], [3], [65], [64], [65], [2], [65], [65], [16, 8], [8], [2], [64], [64], [3], [2, 32], [3], [3], [3], [3], [3], [34, 33, 3], [3, 64, 8], [3], [3], [0], [64, 1], [64, 8], [64], [64], [32]]

def S8_37 : List (List ℕ × List (List ℕ)) := [(decK [2,124,181,193,210,231,258], mapK [[2,124,181,193,210,231,258]])]

def C8_37 : List (List ℕ) := flatB S8_37

def M8_37 : List (List ℕ) := [[16]]

def W8 : List (List ℕ × List (List ℕ)) := S8_0 ++ (S8_1 ++ (S8_2 ++ (S8_3 ++ (S8_4 ++ (S8_5 ++ (S8_6 ++ (S8_7 ++ (S8_8 ++ (S8_9 ++ (S8_10 ++ (S8_11 ++ (S8_12 ++ (S8_13 ++ (S8_14 ++ (S8_15 ++ (S8_16 ++ (S8_17 ++ (S8_18 ++ (S8_19 ++ (S8_20 ++ (S8_21 ++ (S8_22 ++ (S8_23 ++ (S8_24 ++ (S8_25 ++ (S8_26 ++ (S8_27 ++ (S8_28 ++ (S8_29 ++ (S8_30 ++ (S8_31 ++ (S8_32 ++ (S8_33 ++ (S8_34 ++ (S8_35 ++ (S8_36 ++ (S8_37)))))))))))))))))))))))))))))))))))))

def S7_0 : List (List ℕ × List (List ℕ)) := [(decK [1,1,33,143,181,210,231], mapK [[1,0,33,71,124,181,231,258], [1,1,33,71,143,181,231], [1,1,33,71,143,181,270], [1,1,33,71,143,181,270,275], [1,1,33,143,181,210,231]]), (decK [1,9,33,71,124,143,182], mapK [[1,3,33,71,124,181,258], [1,6,33,71,124,181,231,258], [1,9,15,124,143,181,231], [1,9,33,71,115,143,181,270], [1,9,33,71,124,143,182]]), (decK [1,9,34,71,124,181,231], mapK [[1,9,33,71,124,181,231,278], [1,9,33,71,124,181,241], [1,9,33,71,124,181,258,270], [1,9,33,71,124,181,270,278], [1,9,34,71,124,181,231]]), (decK [2,14,22,33,95,275,278], mapK [[1,9,71,124,181,193,231,258], [2,12,14,33,95,275,278], [2,12,14,71,124,270,278], [2,12,14,124,143,270,275], [2,14,22,33,95,275,278]]), (decK [2,14,31,95,181,275,278], mapK [[2,14,22,71,124,270,278], [2,14,22,124,143,270,275], [2,14,30,95,181,249,278], [2,14,30,95,181,275,278], [2,14,31,95,181,275,278]]), (decK [2,14,33,94,181,249,278], mapK [[2,14,32,95,181,249,278], [2,14,32,95,181,275,278], [2,14,33,48,95,275,278], [2,14,33,93,181,275,278], [2,14,33,94,181,249,278]])]

def C7_0 : List (List ℕ) := flatB S7_0

def M7_0 : List (List ℕ) := [[0], [8, 32], [8, 1], [8], [32, 16], [40], [0], [4], [0], [64], [0], [64, 1], [32], [0], [33, 64], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0]]

def S7_1 : List (List ℕ × List (List ℕ)) := [(decK [2,14,33,95,181,249,278], mapK [[2,14,33,94,181,275,278], [2,14,33,95,181,247,249], [2,14,33,95,181,249,264], [2,14,33,95,181,249,273], [2,14,33,95,181,249,278]]), (decK [2,14,33,95,181,275,278], mapK [[2,14,33,95,181,249,279], [2,14,33,95,181,249,280], [2,14,33,95,181,249,281], [2,14,33,95,181,273,275], [2,14,33,95,181,275,278]]), (decK [2,14,33,100,181,275,278], mapK [[2,14,33,95,181,275,279], [2,14,33,95,181,275,280], [2,14,33,95,181,275,281], [2,14,33,100,181,249,278], [2,14,33,100,181,275,278]]), (decK [2,14,48,71,124,258,270], mapK [[2,14,33,124,181,249,278], [2,14,33,124,181,275,278], [2,14,40,124,181,249,270], [2,14,40,124,181,270,275], [2,14,48,71,124,258,270]]), (decK [2,14,59,71,124,181,270], mapK [[2,14,48,71,124,270,278], [2,14,48,124,143,270,275], [2,14,48,124,181,249,258], [2,14,52,124,181,231,249], [2,14,59,71,124,181,270]]), (decK [2,14,71,104,124,270,278], mapK [[2,14,67,71,124,181,231], [2,14,67,71,124,181,270], [2,14,71,95,115,181,278], [2,14,71,104,124,231,278], [2,14,71,104,124,270,278]])]

def C7_1 : List (List ℕ) := flatB S7_1

def M7_1 : List (List ℕ) := [[0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [1], [1], [1], [0], [0], [0]]

def S7_2 : List (List ℕ × List (List ℕ)) := [(decK [2,14,71,119,181,258,270], mapK [[2,14,71,111,124,181,278], [2,14,71,115,124,181,278], [2,14,71,117,143,181,270], [2,14,71,119,181,231,278], [2,14,71,119,181,258,270]]), (decK [2,14,71,122,181,270,278], mapK [[2,14,71,119,181,270,278], [2,14,71,121,181,231,278], [2,14,71,121,181,270,278], [2,14,71,122,181,231,278], [2,14,71,122,181,270,278]]), (decK [2,14,71,124,165,181,270], mapK [[2,14,71,123,181,231,278], [2,14,71,123,181,270,278], [2,14,71,124,164,181,270], [2,14,71,124,165,181,231], [2,14,71,124,165,181,270]]), (decK [2,14,71,124,181,231,264], mapK [[2,14,71,124,181,206,231], [2,14,71,124,181,217,258], [2,14,71,124,181,228,231], [2,14,71,124,181,231,247], [2,14,71,124,181,231,264]]), (decK [2,14,71,124,181,231,281], mapK [[2,14,71,124,181,231,273], [2,14,71,124,181,231,278], [2,14,71,124,181,231,279], [2,14,71,124,181,231,280], [2,14,71,124,181,231,281]]), (decK [2,14,71,124,181,241,270], mapK [[2,14,71,124,181,231,282], [2,14,71,124,181,235,278], [2,14,71,124,181,235,279], [2,14,71,124,181,241], [2,14,71,124,181,241,270]])]

def C7_2 : List (List ℕ) := flatB S7_2

def M7_2 : List (List ℕ) := [[0], [0], [0], [0], [16], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [1], [16], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [33, 16], [1, 16]]

def S7_3 : List (List ℕ × List (List ℕ)) := [(decK [2,14,71,124,181,245,258], mapK [[2,14,71,124,181,241,273], [2,14,71,124,181,242], [2,14,71,124,181,243], [2,14,71,124,181,244], [2,14,71,124,181,245,258]]), (decK [2,14,71,124,181,258,270], mapK [[2,14,71,124,181,245,264], [2,14,71,124,181,247], [2,14,71,124,181,249,278], [2,14,71,124,181,257], [2,14,71,124,181,258,270]]), (decK [2,14,71,124,181,267,270], mapK [[2,14,71,124,181,258,271], [2,14,71,124,181,259,270], [2,14,71,124,181,259,271], [2,14,71,124,181,261,270], [2,14,71,124,181,267,270]]), (decK [2,14,71,124,181,270,280], mapK [[2,14,71,124,181,269,270], [2,14,71,124,181,270,273], [2,14,71,124,181,270,278], [2,14,71,124,181,270,279], [2,14,71,124,181,270,280]]), (decK [2,14,71,124,181,273], mapK [[2,14,71,124,181,270,281], [2,14,71,124,181,270,282], [2,14,71,124,181,271,278], [2,14,71,124,181,271,279], [2,14,71,124,181,273]]), (decK [2,14,104,124,143,270,275], mapK [[2,14,71,124,181,275,278], [2,14,95,124,181,249,278], [2,14,95,124,181,275,278], [2,14,104,124,143,249,270], [2,14,104,124,143,270,275]])]

def C7_3 : List (List ℕ) := flatB S7_3

def M7_3 : List (List ℕ) := [[16], [33, 16], [16, 1, 32], [32, 1, 16], [16], [0], [33], [1], [33, 16], [16], [16], [16], [16], [16], [16], [16], [0], [0], [0], [0], [0], [0], [0], [0], [33], [1], [0], [0], [0], [0]]

def S7_4 : List (List ℕ × List (List ℕ)) := [(decK [2,14,119,143,181,249,270], mapK [[2,14,104,124,181,249,258], [2,14,104,124,223,231,249], [2,14,117,143,181,270,275], [2,14,118,143,181,270,275], [2,14,119,143,181,249,270]]), (decK [2,14,124,135,181,258], mapK [[2,14,119,143,181,270,275], [2,14,120,143,181,270,275], [2,14,124,135,143,181,270], [2,14,124,135,181,223,231], [2,14,124,135,181,258]]), (decK [2,14,124,143,181,249,270], mapK [[2,14,124,136,143,181,270], [2,14,124,141,181,249,270], [2,14,124,142,181,270,275], [2,14,124,143,181,245,249], [2,14,124,143,181,249,270]]), (decK [2,14,124,143,181,249,278], mapK [[2,14,124,143,181,249,271], [2,14,124,143,181,249,272], [2,14,124,143,181,249,276], [2,14,124,143,181,249,277], [2,14,124,143,181,249,278]]), (decK [2,14,124,143,181,275,277], mapK [[2,14,124,143,181,270,275], [2,14,124,143,181,271,275], [2,14,124,143,181,272,275], [2,14,124,143,181,275,276], [2,14,124,143,181,275,277]]), (decK [2,14,124,157,181,270,275], mapK [[2,14,124,143,181,275,278], [2,14,124,148,181,249,270], [2,14,124,148,181,270,275], [2,14,124,157,181,249,270], [2,14,124,157,181,270,275]])]

def C7_4 : List (List ℕ) := flatB S7_4

def M7_4 : List (List ℕ) := [[16], [0], [0], [0], [0], [0], [0], [0], [0], [16], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0]]

def S7_5 : List (List ℕ × List (List ℕ)) := [(decK [2,14,124,178,181,270,275], mapK [[2,14,124,161,181,231,249], [2,14,124,171,181,249,270], [2,14,124,171,181,270,275], [2,14,124,178,181,249,270], [2,14,124,178,181,270,275]]), (decK [2,14,124,181,210,231,278], mapK [[2,14,124,180,181,249,258], [2,14,124,181,185,249,258], [2,14,124,181,193,249,258], [2,14,124,181,196,231,249], [2,14,124,181,210,231,278]]), (decK [2,14,124,181,216,249,258], mapK [[2,14,124,181,210,241], [2,14,124,181,210,257], [2,14,124,181,210,258,270], [2,14,124,181,210,270,278], [2,14,124,181,216,249,258]]), (decK [2,14,124,181,223,231,249], mapK [[2,14,124,181,218,249,258], [2,14,124,181,219,231,249], [2,14,124,181,221,231,249], [2,14,124,181,222,231,249], [2,14,124,181,223,231,249]]), (decK [2,14,124,181,223,249,255], mapK [[2,14,124,181,223,231,275], [2,14,124,181,223,235,249], [2,14,124,181,223,238,249], [2,14,124,181,223,249,253], [2,14,124,181,223,249,255]]), (decK [2,14,124,181,225,231,249], mapK [[2,14,124,181,223,249,258], [2,14,124,181,223,249,270], [2,14,124,181,223,249,278], [2,14,124,181,223,270,275], [2,14,124,181,225,231,249]])]

def C7_5 : List (List ℕ) := flatB S7_5

def M7_5 : List (List ℕ) := [[0], [0], [0], [0], [0], [1], [8], [0], [0], [0], [1, 32, 8], [1, 32, 8], [8], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0]]

def S7_6 : List (List ℕ × List (List ℕ)) := [(decK [2,14,124,181,231,275,278], mapK [[2,14,124,181,226,231,249], [2,14,124,181,229,231,249], [2,14,124,181,230,231,249], [2,14,124,181,231,249,278], [2,14,124,181,231,275,278]]), (decK [2,14,124,181,249,259], mapK [[2,14,124,181,241,249], [2,14,124,181,249,258], [2,14,124,181,249,258,270], [2,14,124,181,249,258,278], [2,14,124,181,249,259]]), (decK [2,14,124,181,249,278], mapK [[2,14,124,181,249,261], [2,14,124,181,249,267], [2,14,124,181,249,269], [2,14,124,181,249,270,278], [2,14,124,181,249,278]]), (decK [2,22,33,67,71,124,270], mapK [[2,14,124,181,258,270,275], [2,14,124,181,258,275], [2,14,124,181,270,275,278], [2,14,124,181,275,278], [2,22,33,67,71,124,270]]), (decK [2,24,71,124,181,241], mapK [[2,22,33,71,124,275,278], [2,24,33,95,181,249,278], [2,24,33,95,181,275,278], [2,24,71,124,181,231,278], [2,24,71,124,181,241]]), (decK [2,24,124,143,181,270,275], mapK [[2,24,71,124,181,257], [2,24,71,124,181,258,270], [2,24,71,124,181,270,278], [2,24,124,143,181,249,270], [2,24,124,143,181,270,275]])]

def C7_6 : List (List ℕ) := flatB S7_6

def M7_6 : List (List ℕ) := [[0], [0], [0], [0], [0], [8], [8], [8], [8], [8], [8], [8], [8], [0], [0], [0], [8], [0], [0], [1], [8], [0], [0], [0], [33, 16], [33, 16], [16], [0], [0], [0]]

def S7_7 : List (List ℕ × List (List ℕ)) := [(decK [2,24,124,181,210,270,278], mapK [[2,24,124,181,210,231,278], [2,24,124,181,210,241], [2,24,124,181,210,257], [2,24,124,181,210,258,270], [2,24,124,181,210,270,278]]), (decK [2,27,71,124,181,244], mapK [[2,24,124,181,223,231,249], [2,24,124,181,223,231,275], [2,24,124,181,249,258], [2,24,124,181,258,275], [2,27,71,124,181,244]]), (decK [2,33,39,124,181,249,278], mapK [[2,27,71,124,181,249,278], [2,31,71,120,181,275,278], [2,31,71,124,181,275,278], [2,33,39,71,115,181,278], [2,33,39,124,181,249,278]]), (decK [2,33,47,124,181,270,275], mapK [[2,33,39,124,181,275,278], [2,33,44,124,181,249,270], [2,33,44,124,181,270,275], [2,33,47,124,181,249,270], [2,33,47,124,181,270,275]]), (decK [2,33,50,95,181,249,258], mapK [[2,33,48,59,71,124,270], [2,33,48,67,71,124,270], [2,33,48,71,124,275,278], [2,33,50,95,181,241,249], [2,33,50,95,181,249,258]]), (decK [2,33,50,95,181,249,280], mapK [[2,33,50,95,181,249,261], [2,33,50,95,181,249,265], [2,33,50,95,181,249,267], [2,33,50,95,181,249,278], [2,33,50,95,181,249,280]])]

def C7_7 : List (List ℕ) := flatB S7_7

def M7_7 : List (List ℕ) := [[0], [1, 32, 8], [1, 32, 8], [8], [0], [0], [0], [8], [8], [32, 1], [1], [4], [4], [8], [0], [0], [0], [0], [0], [0], [1], [1], [8], [0], [0], [0], [0], [0], [0], [0]]

def S7_8 : List (List ℕ × List (List ℕ)) := [(decK [2,33,54,124,181,231,249], mapK [[2,33,50,95,181,275,278], [2,33,50,124,181,249,258], [2,33,51,124,181,249,258], [2,33,53,124,181,231,249], [2,33,54,124,181,231,249]]), (decK [2,33,59,71,124,181,273], mapK [[2,33,59,71,119,181,270], [2,33,59,71,124,181,217], [2,33,59,71,124,181,245], [2,33,59,71,124,181,270], [2,33,59,71,124,181,273]]), (decK [2,33,62,71,124,181,270], mapK [[2,33,59,89,124,181,270], [2,33,59,124,181,210,270], [2,33,60,71,124,181,270], [2,33,61,71,124,181,270], [2,33,62,71,124,181,270]]), (decK [2,33,67,71,115,124,181], mapK [[2,33,67,71,95,115,181], [2,33,67,71,104,124,231], [2,33,67,71,104,124,270], [2,33,67,71,111,124,181], [2,33,67,71,115,124,181]]), (decK [2,33,67,71,122,181,231], mapK [[2,33,67,71,119,181,231], [2,33,67,71,119,181,270], [2,33,67,71,121,181,231], [2,33,67,71,121,181,270], [2,33,67,71,122,181,231]]), (decK [2,33,67,71,124,181,241], mapK [[2,33,67,71,122,181,270], [2,33,67,71,123,181,231], [2,33,67,71,123,181,270], [2,33,67,71,124,181,231], [2,33,67,71,124,181,241]])]

def C7_8 : List (List ℕ) := flatB S7_8

def M7_8 : List (List ℕ) := [[0], [16], [16], [0], [0], [1], [1], [1], [1], [32], [0], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1]]

def S7_9 : List (List ℕ × List (List ℕ)) := [(decK [2,33,67,89,124,181,231], mapK [[2,33,67,71,124,181,245], [2,33,67,71,124,181,247], [2,33,67,71,124,181,270], [2,33,67,71,124,181,273], [2,33,67,89,124,181,231]]), (decK [2,33,69,71,124,181,231], mapK [[2,33,67,89,124,181,270], [2,33,67,124,181,210,270], [2,33,68,71,124,181,231], [2,33,68,71,124,181,270], [2,33,69,71,124,181,231]]), (decK [2,33,71,104,124,249,278], mapK [[2,33,69,71,124,181,270], [2,33,70,71,124,181,231], [2,33,70,71,124,181,270], [2,33,71,104,124,206,231], [2,33,71,104,124,249,278]]), (decK [2,33,71,117,181,258], mapK [[2,33,71,104,124,275,278], [2,33,71,111,124,181,206], [2,33,71,116,181,241], [2,33,71,116,181,273], [2,33,71,117,181,258]]), (decK [2,33,71,119,181,275,278], mapK [[2,33,71,117,181,275,278], [2,33,71,117,181,278], [2,33,71,118,181,275,278], [2,33,71,119,181,249,278], [2,33,71,119,181,275,278]]), (decK [2,33,71,122,181,275,278], mapK [[2,33,71,120,181,275,278], [2,33,71,121,181,249,278], [2,33,71,121,181,275,278], [2,33,71,122,181,249,278], [2,33,71,122,181,275,278]])]

def C7_9 : List (List ℕ) := flatB S7_9

def M7_9 : List (List ℕ) := [[1], [0], [1], [64], [0], [0], [1], [1], [1], [1], [1], [1], [1], [1], [4], [4], [1], [17, 4], [5], [4, 16], [4], [4, 1], [4], [1], [4], [4], [1], [4], [1], [4]]

def S7_10 : List (List ℕ × List (List ℕ)) := [(decK [2,33,71,124,181,201,270], mapK [[2,33,71,123,181,249,278], [2,33,71,123,181,275,278], [2,33,71,124,135,181,278], [2,33,71,124,136,181,278], [2,33,71,124,181,201,270]]), (decK [2,33,71,124,181,207,231], mapK [[2,33,71,124,181,206,231], [2,33,71,124,181,206,241], [2,33,71,124,181,206,270], [2,33,71,124,181,206,273], [2,33,71,124,181,207,231]]), (decK [2,33,71,124,181,249,273], mapK [[2,33,71,124,181,208,231], [2,33,71,124,181,209,231], [2,33,71,124,181,247,249], [2,33,71,124,181,249,264], [2,33,71,124,181,249,273]]), (decK [2,33,71,124,181,273,275], mapK [[2,33,71,124,181,249,278], [2,33,71,124,181,249,280], [2,33,71,124,181,249,281], [2,33,71,124,181,249,282], [2,33,71,124,181,273,275]]), (decK [2,33,89,124,181,206,231], mapK [[2,33,71,124,181,275,278], [2,33,71,124,181,275,280], [2,33,71,124,181,275,281], [2,33,71,124,181,275,282], [2,33,89,124,181,206,231]]), (decK [2,33,95,181,185,249,261], mapK [[2,33,95,181,184,249,258], [2,33,95,181,185,241,249], [2,33,95,181,185,249,258], [2,33,95,181,185,249,259], [2,33,95,181,185,249,261]])]

def C7_10 : List (List ℕ) := flatB S7_10

def M7_10 : List (List ℕ) := [[1], [4], [1], [4], [1], [1], [1], [1], [1], [1], [1], [1], [32], [1], [4], [1], [1], [1], [1], [4], [4], [4], [4], [4], [0], [0], [0], [0], [0], [0]]

def S7_11 : List (List ℕ × List (List ℕ)) := [(decK [2,33,95,181,185,275,278], mapK [[2,33,95,181,185,249,267], [2,33,95,181,185,249,278], [2,33,95,181,185,249,279], [2,33,95,181,185,258,275], [2,33,95,181,185,275,278]]), (decK [2,33,124,181,195,249,258], mapK [[2,33,95,181,185,275,279], [2,33,100,181,185,249,258], [2,33,117,181,210,258], [2,33,124,181,185,249,258], [2,33,124,181,195,249,258]]), (decK [2,33,124,181,206,210,270], mapK [[2,33,124,181,197,231,249], [2,33,124,181,198,231,249], [2,33,124,181,201,210,270], [2,33,124,181,206,210,231], [2,33,124,181,206,210,270]]), (decK [2,40,124,181,185,231,249], mapK [[2,33,124,181,210,249,278], [2,33,124,181,210,275,278], [2,39,124,181,193,249,258], [2,40,50,124,181,231,249], [2,40,124,181,185,231,249]]), (decK [2,50,71,111,124,181,258], mapK [[2,44,124,181,193,231,249], [2,47,124,181,193,231,249], [2,50,59,71,124,181,231], [2,50,71,104,124,231,258], [2,50,71,111,124,181,258]]), (decK [2,50,71,124,181,231,265], mapK [[2,50,71,124,164,181,231], [2,50,71,124,181,231,241], [2,50,71,124,181,231,258], [2,50,71,124,181,231,261], [2,50,71,124,181,231,265]])]

def C7_11 : List (List ℕ) := flatB S7_11

def M7_11 : List (List ℕ) := [[0], [0], [0], [0], [0], [0], [0], [16, 8], [8], [8], [0], [0], [1], [1], [1], [1], [16], [8], [0], [0], [0], [0], [1], [0], [0], [0], [0], [0], [0], [0]]

def S7_12 : List (List ℕ × List (List ℕ)) := [(decK [2,50,71,124,181,241], mapK [[2,50,71,124,181,231,267], [2,50,71,124,181,231,269], [2,50,71,124,181,231,278], [2,50,71,124,181,231,280], [2,50,71,124,181,241]]), (decK [2,50,71,124,181,270,278], mapK [[2,50,71,124,181,246,258], [2,50,71,124,181,246,265], [2,50,71,124,181,249,258], [2,50,71,124,181,258,270], [2,50,71,124,181,270,278]]), (decK [2,50,124,143,181,231,249], mapK [[2,50,95,124,181,249,258], [2,50,104,124,143,231,249], [2,50,124,135,143,181,231], [2,50,124,141,181,231,249], [2,50,124,143,181,231,249]]), (decK [2,50,124,143,181,249,258], mapK [[2,50,124,143,181,238,249], [2,50,124,143,181,246,249], [2,50,124,143,181,249,253], [2,50,124,143,181,249,255], [2,50,124,143,181,249,258]]), (decK [2,50,124,162,181,231,249], mapK [[2,50,124,143,181,249,270], [2,50,124,143,181,249,272], [2,50,124,143,181,270,275], [2,50,124,157,181,231,249], [2,50,124,162,181,231,249]]), (decK [2,50,124,181,226,231,249], mapK [[2,50,124,171,181,231,249], [2,50,124,178,181,231,249], [2,50,124,181,193,249,258], [2,50,124,181,223,231,249], [2,50,124,181,226,231,249]])]

def C7_12 : List (List ℕ) := flatB S7_12

def M7_12 : List (List ℕ) := [[0], [0], [0], [0], [33], [0], [0], [1], [16], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0]]

def S7_13 : List (List ℕ × List (List ℕ)) := [(decK [2,59,71,104,124,193,231], mapK [[2,50,124,181,231,249,258], [2,50,124,181,249,258], [2,53,124,181,193,231,249], [2,59,71,79,124,181,231], [2,59,71,104,124,193,231]]), (decK [2,59,71,124,181,193,270], mapK [[2,59,71,111,124,181,193], [2,59,71,124,181,185,231], [2,59,71,124,181,193,231], [2,59,71,124,181,193,241], [2,59,71,124,181,193,270]]), (decK [2,61,71,124,181,193,231], mapK [[2,59,89,124,181,193,231], [2,59,124,181,193,210,231], [2,59,124,181,193,215,231], [2,60,71,124,181,193,231], [2,61,71,124,181,193,231]]), (decK [2,71,79,124,181,249,258], mapK [[2,62,71,124,181,193,231], [2,67,71,124,181,193,231], [2,67,71,124,181,193,270], [2,68,71,124,181,193,231], [2,71,79,124,181,249,258]]), (decK [2,71,124,164,181,185,231], mapK [[2,71,104,124,185,231,258], [2,71,104,124,193,249,258], [2,71,111,124,181,185,258], [2,71,124,135,181,193,258], [2,71,124,164,181,185,231]]), (decK [2,71,124,181,185,231,267], mapK [[2,71,124,181,185,231,241], [2,71,124,181,185,231,258], [2,71,124,181,185,231,259], [2,71,124,181,185,231,261], [2,71,124,181,185,231,267]])]

def C7_13 : List (List ℕ) := flatB S7_13

def M7_13 : List (List ℕ) := [[0], [8], [0], [1], [1], [1], [1], [1], [0], [1], [0], [1], [0], [1], [1], [1], [1], [1], [1], [1], [0], [2], [0], [1], [0], [0], [0], [0], [0], [0]]

def S7_14 : List (List ℕ × List (List ℕ)) := [(decK [2,71,124,181,185,235,259], mapK [[2,71,124,181,185,231,269], [2,71,124,181,185,231,278], [2,71,124,181,185,231,279], [2,71,124,181,185,235,258], [2,71,124,181,185,235,259]]), (decK [2,71,124,181,185,270,278], mapK [[2,71,124,181,185,241], [2,71,124,181,185,249,258], [2,71,124,181,185,258,270], [2,71,124,181,185,258,271], [2,71,124,181,185,270,278]]), (decK [2,71,124,181,193,201,231], mapK [[2,71,124,181,185,271,279], [2,71,124,181,188,249,258], [2,71,124,181,189,249,258], [2,71,124,181,191,249,258], [2,71,124,181,193,201,231]]), (decK [2,71,124,181,193,249,269], mapK [[2,71,124,181,193,206,231], [2,71,124,181,193,241,249], [2,71,124,181,193,249,261], [2,71,124,181,193,249,267], [2,71,124,181,193,249,269]]), (decK [2,95,124,181,185,249,258], mapK [[2,71,124,181,193,249,278], [2,71,124,181,193,249,280], [2,71,124,181,193,258,275], [2,71,124,181,193,275,278], [2,95,124,181,185,249,258]]), (decK [2,124,143,181,185,231,249], mapK [[2,104,124,143,185,231,249], [2,124,135,143,181,185,231], [2,124,141,181,185,231,249], [2,124,143,181,184,231,249], [2,124,143,181,185,231,249]])]

def C7_14 : List (List ℕ) := flatB S7_14

def M7_14 : List (List ℕ) := [[0], [0], [0], [0], [0], [33], [1], [0], [0], [0], [0], [1], [1], [1], [1], [1], [32], [1], [1], [1], [1], [1], [2, 8], [2], [0], [0], [0], [0], [0], [0]]

def S7_15 : List (List ℕ × List (List ℕ)) := [(decK [2,124,143,181,185,249,255], mapK [[2,124,143,181,185,231,275], [2,124,143,181,185,235,249], [2,124,143,181,185,238,249], [2,124,143,181,185,249,253], [2,124,143,181,185,249,255]]), (decK [2,124,143,181,185,271,275], mapK [[2,124,143,181,185,249,258], [2,124,143,181,185,249,270], [2,124,143,181,185,249,271], [2,124,143,181,185,270,275], [2,124,143,181,185,271,275]]), (decK [2,124,181,185,210,231,258], mapK [[2,124,148,181,185,231,249], [2,124,157,181,185,231,249], [2,124,171,181,185,231,249], [2,124,178,181,185,231,249], [2,124,181,185,210,231,258]]), (decK [2,124,181,193,201,210,231], mapK [[2,124,181,185,223,231,249], [2,124,181,185,225,231,249], [2,124,181,185,231,249,258], [2,124,181,185,249,258], [2,124,181,193,201,210,231]]), (decK [2,124,181,193,210,258,275], mapK [[2,124,181,193,210,249,258], [2,124,181,193,210,258,275]])]

def C7_15 : List (List ℕ) := flatB S7_15

def M7_15 : List (List ℕ) := [[0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [16, 4], [1], [1], [16]]

def W7 : List (List ℕ × List (List ℕ)) := S7_0 ++ (S7_1 ++ (S7_2 ++ (S7_3 ++ (S7_4 ++ (S7_5 ++ (S7_6 ++ (S7_7 ++ (S7_8 ++ (S7_9 ++ (S7_10 ++ (S7_11 ++ (S7_12 ++ (S7_13 ++ (S7_14 ++ (S7_15)))))))))))))))

def S6_0 : List (List ℕ × List (List ℕ)) := [(decK [1,1,33,71,181,278], mapK [[1,1,14,71,143,181,270], [1,1,14,143,181,270,275], [1,1,33,71,181,258], [1,1,33,71,181,275,278], [1,1,33,71,181,278]]), (decK [1,9,33,71,115,181,278], mapK [[1,1,33,181,210,258], [1,2,33,71,181,241], [1,2,33,71,181,273], [1,9,33,71,105,143,182], [1,9,33,71,115,181,278]]), (decK [2,14,48,124,275,278], mapK [[1,9,33,71,124,182,224], [1,9,71,124,143,182,194], [2,12,14,124,275,278], [2,14,22,124,275,278], [2,14,48,124,275,278]]), (decK [2,14,117,181,275,278], mapK [[2,14,71,116,181,273], [2,14,71,117,181,278], [2,14,104,124,249,278], [2,14,104,124,275,278], [2,14,117,181,275,278]]), (decK [2,14,121,181,249,278], mapK [[2,14,118,181,275,278], [2,14,119,181,249,278], [2,14,119,181,275,278], [2,14,120,181,275,278], [2,14,121,181,249,278]]), (decK [2,14,123,181,275,278], mapK [[2,14,121,181,275,278], [2,14,122,181,249,278], [2,14,122,181,275,278], [2,14,123,181,249,278], [2,14,123,181,275,278]])]

def C6_0 : List (List ℕ) := flatB S6_0

def M6_0 : List (List ℕ) := [[0], [0], [8, 16], [8], [8, 1], [16, 8], [17, 8], [9], [1], [0], [0], [1], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0]]

def S6_1 : List (List ℕ × List (List ℕ)) := [(decK [2,14,124,181,249,273], mapK [[2,14,124,135,181,278], [2,14,124,136,181,278], [2,14,124,181,247,249], [2,14,124,181,249,264], [2,14,124,181,249,273]]), (decK [2,14,124,181,249,282], mapK [[2,14,124,181,249,278], [2,14,124,181,249,279], [2,14,124,181,249,280], [2,14,124,181,249,281], [2,14,124,181,249,282]]), (decK [2,14,124,181,275,281], mapK [[2,14,124,181,273,275], [2,14,124,181,275,278], [2,14,124,181,275,279], [2,14,124,181,275,280], [2,14,124,181,275,281]]), (decK [2,33,71,116,181,206], mapK [[2,14,124,181,275,282], [2,24,124,181,249,278], [2,24,124,181,275,278], [2,33,67,71,116,181], [2,33,71,116,181,206]]), (decK [2,50,124,181,249,261], mapK [[2,50,104,124,249,258], [2,50,124,135,181,258], [2,50,124,181,241,249], [2,50,124,181,249,258], [2,50,124,181,249,261]]), (decK [2,50,124,181,249,280], mapK [[2,50,124,181,249,265], [2,50,124,181,249,267], [2,50,124,181,249,269], [2,50,124,181,249,278], [2,50,124,181,249,280]])]

def C6_1 : List (List ℕ) := flatB S6_1

def M6_1 : List (List ℕ) := [[0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0]]

def S6_2 : List (List ℕ × List (List ℕ)) := [(decK [2,124,181,185,241,249], mapK [[2,50,124,181,275,278], [2,104,124,185,249,258], [2,124,135,181,185,258], [2,124,181,184,249,258], [2,124,181,185,241,249]]), (decK [2,124,181,185,249,269], mapK [[2,124,181,185,249,258], [2,124,181,185,249,259], [2,124,181,185,249,261], [2,124,181,185,249,267], [2,124,181,185,249,269]]), (decK [2,124,181,185,275,279], mapK [[2,124,181,185,249,278], [2,124,181,185,249,279], [2,124,181,185,258,275], [2,124,181,185,275,278], [2,124,181,185,275,279]])]

def C6_2 : List (List ℕ) := flatB S6_2

def M6_2 : List (List ℕ) := [[0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0]]

def W6 : List (List ℕ × List (List ℕ)) := S6_0 ++ (S6_1 ++ (S6_2))

def S5_0 : List (List ℕ × List (List ℕ)) := [(decK [1,2,33,71,181,206], mapK [[1,1,14,71,181,278], [1,1,14,181,275,278], [1,2,14,71,181,273], [1,2,33,67,71,181], [1,2,33,71,181,206]]), (decK [1,9,71,105,143,194], mapK [[1,9,33,71,105,224], [1,9,71,105,143,194]])]

def C5_0 : List (List ℕ) := flatB S5_0

def M5_0 : List (List ℕ) := [[0], [0], [0], [0], [0], [0], [0]]

def W5 : List (List ℕ × List (List ℕ)) := S5_0

def W4 : List (List ℕ × List (List ℕ)) := []

theorem okF4 : ∀ key ∈ flatB W4, deadK 4 key := by
  unfold W4; exact dead_flat_nil

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv5_0 : chkLevB 4 C5_0 M5_0 W4 = true := by decide +kernel

theorem okF5 : ∀ key ∈ flatB W5, deadK 5 key := by
  unfold W5; exact lev_soundB 4 _ _ _ lv5_0 okF4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv6_0 : chkLevB 5 C6_0 M6_0 W5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv6_1 : chkLevB 5 C6_1 M6_1 W5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv6_2 : chkLevB 5 C6_2 M6_2 W5 = true := by decide +kernel

theorem okF6 : ∀ key ∈ flatB W6, deadK 6 key := by
  unfold W6; exact dead_flat_app (lev_soundB 5 _ _ _ lv6_0 okF5) (dead_flat_app (lev_soundB 5 _ _ _ lv6_1 okF5) (lev_soundB 5 _ _ _ lv6_2 okF5))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_0 : chkLevB 6 C7_0 M7_0 W6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_1 : chkLevB 6 C7_1 M7_1 W6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_2 : chkLevB 6 C7_2 M7_2 W6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_3 : chkLevB 6 C7_3 M7_3 W6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_4 : chkLevB 6 C7_4 M7_4 W6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_5 : chkLevB 6 C7_5 M7_5 W6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_6 : chkLevB 6 C7_6 M7_6 W6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_7 : chkLevB 6 C7_7 M7_7 W6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_8 : chkLevB 6 C7_8 M7_8 W6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_9 : chkLevB 6 C7_9 M7_9 W6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_10 : chkLevB 6 C7_10 M7_10 W6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_11 : chkLevB 6 C7_11 M7_11 W6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_12 : chkLevB 6 C7_12 M7_12 W6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_13 : chkLevB 6 C7_13 M7_13 W6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_14 : chkLevB 6 C7_14 M7_14 W6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_15 : chkLevB 6 C7_15 M7_15 W6 = true := by decide +kernel

theorem okF7 : ∀ key ∈ flatB W7, deadK 7 key := by
  unfold W7; exact dead_flat_app (lev_soundB 6 _ _ _ lv7_0 okF6) (dead_flat_app (lev_soundB 6 _ _ _ lv7_1 okF6) (dead_flat_app (lev_soundB 6 _ _ _ lv7_2 okF6) (dead_flat_app (lev_soundB 6 _ _ _ lv7_3 okF6) (dead_flat_app (lev_soundB 6 _ _ _ lv7_4 okF6) (dead_flat_app (lev_soundB 6 _ _ _ lv7_5 okF6) (dead_flat_app (lev_soundB 6 _ _ _ lv7_6 okF6) (dead_flat_app (lev_soundB 6 _ _ _ lv7_7 okF6) (dead_flat_app (lev_soundB 6 _ _ _ lv7_8 okF6) (dead_flat_app (lev_soundB 6 _ _ _ lv7_9 okF6) (dead_flat_app (lev_soundB 6 _ _ _ lv7_10 okF6) (dead_flat_app (lev_soundB 6 _ _ _ lv7_11 okF6) (dead_flat_app (lev_soundB 6 _ _ _ lv7_12 okF6) (dead_flat_app (lev_soundB 6 _ _ _ lv7_13 okF6) (dead_flat_app (lev_soundB 6 _ _ _ lv7_14 okF6) (lev_soundB 6 _ _ _ lv7_15 okF6)))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_0 : chkLevB 7 C8_0 M8_0 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_1 : chkLevB 7 C8_1 M8_1 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_2 : chkLevB 7 C8_2 M8_2 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_3 : chkLevB 7 C8_3 M8_3 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_4 : chkLevB 7 C8_4 M8_4 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_5 : chkLevB 7 C8_5 M8_5 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_6 : chkLevB 7 C8_6 M8_6 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_7 : chkLevB 7 C8_7 M8_7 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_8 : chkLevB 7 C8_8 M8_8 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_9 : chkLevB 7 C8_9 M8_9 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_10 : chkLevB 7 C8_10 M8_10 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_11 : chkLevB 7 C8_11 M8_11 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_12 : chkLevB 7 C8_12 M8_12 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_13 : chkLevB 7 C8_13 M8_13 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_14 : chkLevB 7 C8_14 M8_14 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_15 : chkLevB 7 C8_15 M8_15 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_16 : chkLevB 7 C8_16 M8_16 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_17 : chkLevB 7 C8_17 M8_17 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_18 : chkLevB 7 C8_18 M8_18 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_19 : chkLevB 7 C8_19 M8_19 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_20 : chkLevB 7 C8_20 M8_20 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_21 : chkLevB 7 C8_21 M8_21 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_22 : chkLevB 7 C8_22 M8_22 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_23 : chkLevB 7 C8_23 M8_23 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_24 : chkLevB 7 C8_24 M8_24 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_25 : chkLevB 7 C8_25 M8_25 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_26 : chkLevB 7 C8_26 M8_26 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_27 : chkLevB 7 C8_27 M8_27 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_28 : chkLevB 7 C8_28 M8_28 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_29 : chkLevB 7 C8_29 M8_29 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_30 : chkLevB 7 C8_30 M8_30 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_31 : chkLevB 7 C8_31 M8_31 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_32 : chkLevB 7 C8_32 M8_32 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_33 : chkLevB 7 C8_33 M8_33 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_34 : chkLevB 7 C8_34 M8_34 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_35 : chkLevB 7 C8_35 M8_35 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_36 : chkLevB 7 C8_36 M8_36 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_37 : chkLevB 7 C8_37 M8_37 W7 = true := by decide +kernel

theorem okF8 : ∀ key ∈ flatB W8, deadK 8 key := by
  unfold W8; exact dead_flat_app (lev_soundB 7 _ _ _ lv8_0 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_1 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_2 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_3 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_4 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_5 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_6 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_7 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_8 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_9 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_10 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_11 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_12 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_13 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_14 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_15 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_16 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_17 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_18 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_19 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_20 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_21 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_22 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_23 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_24 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_25 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_26 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_27 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_28 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_29 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_30 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_31 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_32 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_33 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_34 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_35 okF7) (dead_flat_app (lev_soundB 7 _ _ _ lv8_36 okF7) (lev_soundB 7 _ _ _ lv8_37 okF7)))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_0 : chkLevB 8 C9_0 M9_0 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_1 : chkLevB 8 C9_1 M9_1 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_2 : chkLevB 8 C9_2 M9_2 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_3 : chkLevB 8 C9_3 M9_3 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_4 : chkLevB 8 C9_4 M9_4 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_5 : chkLevB 8 C9_5 M9_5 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_6 : chkLevB 8 C9_6 M9_6 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_7 : chkLevB 8 C9_7 M9_7 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_8 : chkLevB 8 C9_8 M9_8 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_9 : chkLevB 8 C9_9 M9_9 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_10 : chkLevB 8 C9_10 M9_10 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_11 : chkLevB 8 C9_11 M9_11 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_12 : chkLevB 8 C9_12 M9_12 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_13 : chkLevB 8 C9_13 M9_13 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_14 : chkLevB 8 C9_14 M9_14 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_15 : chkLevB 8 C9_15 M9_15 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_16 : chkLevB 8 C9_16 M9_16 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_17 : chkLevB 8 C9_17 M9_17 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_18 : chkLevB 8 C9_18 M9_18 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_19 : chkLevB 8 C9_19 M9_19 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_20 : chkLevB 8 C9_20 M9_20 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_21 : chkLevB 8 C9_21 M9_21 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_22 : chkLevB 8 C9_22 M9_22 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_23 : chkLevB 8 C9_23 M9_23 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_24 : chkLevB 8 C9_24 M9_24 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_25 : chkLevB 8 C9_25 M9_25 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_26 : chkLevB 8 C9_26 M9_26 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_27 : chkLevB 8 C9_27 M9_27 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_28 : chkLevB 8 C9_28 M9_28 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_29 : chkLevB 8 C9_29 M9_29 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_30 : chkLevB 8 C9_30 M9_30 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_31 : chkLevB 8 C9_31 M9_31 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_32 : chkLevB 8 C9_32 M9_32 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_33 : chkLevB 8 C9_33 M9_33 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_34 : chkLevB 8 C9_34 M9_34 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_35 : chkLevB 8 C9_35 M9_35 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_36 : chkLevB 8 C9_36 M9_36 W8 = true := by decide +kernel

theorem okF9 : ∀ key ∈ flatB W9, deadK 9 key := by
  unfold W9; exact dead_flat_app (lev_soundB 8 _ _ _ lv9_0 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_1 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_2 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_3 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_4 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_5 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_6 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_7 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_8 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_9 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_10 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_11 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_12 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_13 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_14 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_15 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_16 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_17 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_18 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_19 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_20 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_21 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_22 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_23 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_24 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_25 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_26 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_27 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_28 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_29 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_30 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_31 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_32 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_33 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_34 okF8) (dead_flat_app (lev_soundB 8 _ _ _ lv9_35 okF8) (lev_soundB 8 _ _ _ lv9_36 okF8))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv10_0 : chkLevB 9 C10_0 M10_0 W9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv10_1 : chkLevB 9 C10_1 M10_1 W9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv10_2 : chkLevB 9 C10_2 M10_2 W9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv10_3 : chkLevB 9 C10_3 M10_3 W9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv10_4 : chkLevB 9 C10_4 M10_4 W9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv10_5 : chkLevB 9 C10_5 M10_5 W9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv10_6 : chkLevB 9 C10_6 M10_6 W9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv10_7 : chkLevB 9 C10_7 M10_7 W9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv10_8 : chkLevB 9 C10_8 M10_8 W9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv10_9 : chkLevB 9 C10_9 M10_9 W9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv10_10 : chkLevB 9 C10_10 M10_10 W9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv10_11 : chkLevB 9 C10_11 M10_11 W9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv10_12 : chkLevB 9 C10_12 M10_12 W9 = true := by decide +kernel

theorem okF10 : ∀ key ∈ flatB W10, deadK 10 key := by
  unfold W10; exact dead_flat_app (lev_soundB 9 _ _ _ lv10_0 okF9) (dead_flat_app (lev_soundB 9 _ _ _ lv10_1 okF9) (dead_flat_app (lev_soundB 9 _ _ _ lv10_2 okF9) (dead_flat_app (lev_soundB 9 _ _ _ lv10_3 okF9) (dead_flat_app (lev_soundB 9 _ _ _ lv10_4 okF9) (dead_flat_app (lev_soundB 9 _ _ _ lv10_5 okF9) (dead_flat_app (lev_soundB 9 _ _ _ lv10_6 okF9) (dead_flat_app (lev_soundB 9 _ _ _ lv10_7 okF9) (dead_flat_app (lev_soundB 9 _ _ _ lv10_8 okF9) (dead_flat_app (lev_soundB 9 _ _ _ lv10_9 okF9) (dead_flat_app (lev_soundB 9 _ _ _ lv10_10 okF9) (dead_flat_app (lev_soundB 9 _ _ _ lv10_11 okF9) (lev_soundB 9 _ _ _ lv10_12 okF9))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv11_0 : chkLevB 10 C11_0 M11_0 W10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv11_1 : chkLevB 10 C11_1 M11_1 W10 = true := by decide +kernel

theorem okF11 : ∀ key ∈ flatB W11, deadK 11 key := by
  unfold W11; exact dead_flat_app (lev_soundB 10 _ _ _ lv11_0 okF10) (lev_soundB 10 _ _ _ lv11_1 okF10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvR : chkLevB 11 ROOTS [] W11 = true := by decide +kernel

theorem roots_dead : ∀ key ∈ ROOTS, deadK 12 key := lev_soundB 11 ROOTS [] W11 lvR okF11

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGate g) (hs : C.size ≤ 12)
    (hn : cntN C.gates ≤ 2) (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = f x) : False := by
  have hinv : ∀ i, avail INP.toFinset (beh X64 i) := by
    intro i
    by_cases h : i < 6
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      exact Or.inr (Or.inr (List.mem_toFinset.mpr (List.contains_iff_mem.mp hm)))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X64) C.output = TT := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X64; rw [List.map_map]
    apply List.map_congr_left; intro p _
    exact hrep p
  have hb := build2_mono_k (to_build2 C.gates hF 6 X64 2 INP.toFinset hX_wlen hX_len hn hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress2 hb
  let l := INP.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ INP.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live2 TT 12 2 l.toFinset := hl_fs ▸ hlive
  have hlt : ∀ w ∈ l, w < 2 ^ 64 := fun w hw => hINP_lt w (List.mem_of_mem_filter hw)
  have hkeep : keepV [] [] 0 12 2 (mkL l) (tabs (mkL l)) (oneTwo (mkL l)) = true :=
    keep_of_live (good_mkL hlt) (by rw [fst_mkL]; exact hl_nd) (by rw [setOf_mkL]; exact hlive')
  have hroot : (2 :: l) ∈ ROOTS := List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl_sub, hkeep⟩, rfl⟩
  exact roots_dead _ hroot 2 l rfl hl_nd hlive'

end Main
end PEqualNP.Outside.L_meta_135906

theorem PEqualNP.Outside.L_meta_135906 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 12 ∧ PEqualNP.NotBracket.notCount C ≤ 2 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (361850981887360955 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, hfan, _, hsz, hnc, hev⟩
  exact PEqualNP.Outside.L_meta_135906.refute_core C (fun g hg => ⟨(hfan g hg).1, (hfan g hg).2⟩) (le_of_eq hsz) hnc hev
