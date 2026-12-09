import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135878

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

def TT : ℕ := 18299586472500867232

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

/-- some clique `C` has `|C| + β ≥ m` -/
def clqKill (l : List (ℕ × ℕ × ℕ)) (m : ℕ) : Bool :=
  (fun vs : List (ℕ × ℕ) => Bool.rec (ext m vs [] 0 true) (orB (anyMid vs) (anyEdge vs)) (Nat.ble m 2))
    (zsOf (Nat.land TDm (Nat.xor F4K (oneTwo l).2)) l [])

/-- the filter on a candidate of size `sz` with tables `A` at fuel `k` with NOT budget `t` -/
def keepF (k t sz : ℕ) (A : ℕ × ℕ) (nC : ℕ → ℕ) (cK : ℕ → Bool) : Bool :=
  Bool.rec false
    (Bool.rec false
      ((fun cap : ℕ => (fun nd : ℕ => Bool.rec false (!(cK (k + 3 - sz - nd))) (Nat.ble nd cap))
          (nC cap)) (minN t (k + 1 - sz)))
      (Nat.beq (Nat.land TDm A.1) TDm))
    (Nat.ble sz (k + 1))

def keepV (k t : ℕ) (l : List (ℕ × ℕ × ℕ)) : Bool := keepF k t (lenL l) (tabs l) (needC (tabs l).2) (clqKill l)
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
def emit (k t : ℕ) (l : List (ℕ × ℕ × ℕ)) (acc : List (List ℕ)) : List (List ℕ) :=
  Bool.rec acc ((t :: wsOf l) :: acc) (keepV k t l)

def sepT (X : ℕ) : Bool := Nat.beq (Nat.land TDm X) TDm
def emitS (b : Bool) (k t : ℕ) (l : List (ℕ × ℕ × ℕ)) (acc : List (List ℕ)) : List (List ℕ) :=
  Bool.rec acc (emit k t l acc) b

/-- kids of the gate `c` on `a, d`, at fuel `k`; the separation test runs first on tables built from `r0` -/
def pairK (k t : ℕ) (S : List (ℕ × ℕ × ℕ)) (a d : ℕ × ℕ × ℕ) (c : Bool) (acc : List (List ℕ)) :
    List (List ℕ) :=
  (fun z : ℕ × ℕ × ℕ => Bool.rec
    ((fun r0 : List (ℕ × ℕ × ℕ) => (fun O : ℕ =>
       emitS (sepT (Nat.lor O (dM z))) k t (insE z r0)
       (emitS (sepT (Nat.lor (Nat.lor O (dM d)) (dM z))) k t (insE z (insE d r0))
       (emitS (sepT (Nat.lor (Nat.lor O (dM a)) (dM z))) k t (insE z (insE a r0))
       (emitS (sepT (Nat.lor (Nat.lor (Nat.lor O (dM d)) (dM a)) (dM z))) k t (insE z (insE a (insE d r0))) acc))))
      (tabs r0).1)
      (remW a.1 (remW d.1 S)))
    acc (orB (Nat.beq z.1 0) (orB (Nat.beq z.1 F64) (memW z.1 S)))) (eOp c a d)

def notK (k t : ℕ) (S : List (ℕ × ℕ × ℕ)) (a : ℕ × ℕ × ℕ) (acc : List (List ℕ)) : List (List ℕ) :=
  (fun z : ℕ × ℕ × ℕ => Bool.rec
    ((fun r0 : List (ℕ × ℕ × ℕ) => (fun O : ℕ =>
       emitS (sepT (Nat.lor O (dM z))) k (t - 1) (insE z r0)
       (emitS (sepT (Nat.lor (Nat.lor O (dM a)) (dM z))) k (t - 1) (insE z (insE a r0)) acc))
      (tabs r0).1)
      (remW a.1 S))
    acc (orB (Nat.beq t 0) (memW z.1 S))) (eNot a)

def innerK (k t : ℕ) (S : List (ℕ × ℕ × ℕ)) (a : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ))
    (acc : List (List ℕ)) : List (List ℕ) :=
  List.rec (motive := fun _ => List (List ℕ) → List (List ℕ)) (fun acc => acc)
    (fun d _ ih acc => pairK k t S a d false (pairK k t S a d true (ih acc))) l acc

def outerK (k t : ℕ) (S : List (ℕ × ℕ × ℕ)) (l : List (ℕ × ℕ × ℕ)) (acc : List (List ℕ)) :
    List (List ℕ) :=
  List.rec (motive := fun _ => List (List ℕ) → List (List ℕ)) (fun acc => acc)
    (fun a rest ih acc => innerK k t S a rest (notK k t S a (ih acc))) l acc

def mkL (ws : List ℕ) : List (ℕ × ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ × ℕ)) [] (fun w _ ih => mkD w :: ih) ws

/-- the kept kids, at fuel `k`, of the states `t :: ws` in `L` -/
def expandL (k : ℕ) (L : List (List ℕ)) : List (List ℕ) :=
  List.rec (motive := fun _ => List (List ℕ)) []
    (fun key _ ih => List.rec (motive := fun _ => List (List ℕ)) ih
      (fun t ws _ => outerK k t (mkL ws) (mkL ws) ih) key) L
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

theorem clqKill_sound {l : List (ℕ × ℕ × ℕ)} (hl : ∀ e ∈ l, GoodE e) (hn : (l.map Prod.fst).Nodup) {m : ℕ}
    (h : clqKill l m = true) : ∃ C β, clq evW (evW TT) (setOf l) C β ∧ m ≤ C.card + β.toNat := by
  unfold clqKill at h
  rw [zsOf_eq, List.append_nil] at h
  set vs := (l.map (fun e => (gnz (Nat.land (Nat.land TDm (Nat.xor F4K (oneTwo l).2)) (dM e)), e.1))).reverse
    with hvs
  have hVP : ∀ v ∈ vs, VP l v := by
    intro v hv
    rw [hvs, List.mem_reverse, List.mem_map] at hv
    obtain ⟨e, he, rfl⟩ := hv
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
theorem keep_of_live {k t : ℕ} {l : List (ℕ × ℕ × ℕ)} (hg : ∀ e ∈ l, GoodE e) (hn : (l.map Prod.fst).Nodup)
    (hl : live2 TT k t (setOf l)) : keepV k t l = true := by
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
    obtain ⟨C, β, hC, hm⟩ := clqKill_sound hg hn hk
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

theorem emit_sup {k t : ℕ} {l : List (ℕ × ℕ × ℕ)} {acc : List (List ℕ)} {x : List ℕ} (h : x ∈ acc) :
    x ∈ emit k t l acc := by
  unfold emit; cases keepV k t l
  · exact h
  · exact List.mem_cons_of_mem _ h

theorem emit_mem {k t : ℕ} {l : List (ℕ × ℕ × ℕ)} (acc : List (List ℕ)) (h : keepV k t l = true) :
    (t :: wsOf l) ∈ emit k t l acc := by
  unfold emit; rw [h]; exact List.mem_cons_self

theorem emitS_sup {b : Bool} {k t : ℕ} {l : List (ℕ × ℕ × ℕ)} {acc : List (List ℕ)} {x : List ℕ} (h : x ∈ acc) :
    x ∈ emitS b k t l acc := by
  unfold emitS; cases b
  · exact h
  · exact emit_sup h

theorem emitS_mem {b : Bool} {k t : ℕ} {l : List (ℕ × ℕ × ℕ)} {acc : List (List ℕ)} (hb : b = true)
    (h : keepV k t l = true) : (t :: wsOf l) ∈ emitS b k t l acc := by
  subst hb; exact emit_mem acc h

theorem pairK_sup {k t : ℕ} {S : List (ℕ × ℕ × ℕ)} {a d : ℕ × ℕ × ℕ} {c : Bool} {acc : List (List ℕ)}
    {x : List ℕ} (h : x ∈ acc) : x ∈ pairK k t S a d c acc := by
  unfold pairK; beta_reduce
  cases orB (Nat.beq (eOp c a d).1 0) (orB (Nat.beq (eOp c a d).1 F64) (memW (eOp c a d).1 S))
  · exact emitS_sup (emitS_sup (emitS_sup (emitS_sup h)))
  · exact h

theorem pairK_mem {k t : ℕ} {S : List (ℕ × ℕ × ℕ)} {a d : ℕ × ℕ × ℕ} {c : Bool} (acc : List (List ℕ))
    (hz : orB (Nat.beq (eOp c a d).1 0) (orB (Nat.beq (eOp c a d).1 F64) (memW (eOp c a d).1 S)) = false)
    (hr0 : ∀ e ∈ remW a.1 (remW d.1 S), GoodE e) (ha : GoodE a) (hd : GoodE d) (hzg : GoodE (eOp c a d))
    {L : List (ℕ × ℕ × ℕ)}
    (hL : L = remW a.1 (remW d.1 S) ∨ L = insE d (remW a.1 (remW d.1 S)) ∨ L = insE a (remW a.1 (remW d.1 S)) ∨
      L = insE a (insE d (remW a.1 (remW d.1 S))))
    (hsep : sepT (tabs (insE (eOp c a d) L)).1 = true)
    (hk : keepV k t (insE (eOp c a d) L) = true) : (t :: wsOf (insE (eOp c a d) L)) ∈ pairK k t S a d c acc := by
  unfold pairK; beta_reduce
  rw [brecF _ _ hz]
  rcases hL with rfl | rfl | rfl | rfl
  · rw [tabs1_insE hzg hr0] at hsep
    exact emitS_mem hsep hk
  · rw [tabs1_insE hzg (good_insE hr0 hd), tabs1_insE hd hr0] at hsep
    exact emitS_sup (emitS_mem hsep hk)
  · rw [tabs1_insE hzg (good_insE hr0 ha), tabs1_insE ha hr0] at hsep
    exact emitS_sup (emitS_sup (emitS_mem hsep hk))
  · rw [tabs1_insE hzg (good_insE (good_insE hr0 hd) ha), tabs1_insE ha (good_insE hr0 hd), tabs1_insE hd hr0] at hsep
    exact emitS_sup (emitS_sup (emitS_sup (emitS_mem hsep hk)))

theorem notK_sup {k t : ℕ} {S : List (ℕ × ℕ × ℕ)} {a : ℕ × ℕ × ℕ} {acc : List (List ℕ)} {x : List ℕ}
    (h : x ∈ acc) : x ∈ notK k t S a acc := by
  unfold notK; beta_reduce
  cases orB (Nat.beq t 0) (memW (eNot a).1 S)
  · exact emitS_sup (emitS_sup h)
  · exact h

theorem notK_mem {k t : ℕ} {S : List (ℕ × ℕ × ℕ)} {a : ℕ × ℕ × ℕ} (acc : List (List ℕ))
    (hz : orB (Nat.beq (t + 1) 0) (memW (eNot a).1 S) = false)
    (hr0 : ∀ e ∈ remW a.1 S, GoodE e) (ha : GoodE a) (hzg : GoodE (eNot a)) {L : List (ℕ × ℕ × ℕ)}
    (hL : L = remW a.1 S ∨ L = insE a (remW a.1 S)) (hsep : sepT (tabs (insE (eNot a) L)).1 = true)
    (hk : keepV k t (insE (eNot a) L) = true) :
    (t :: wsOf (insE (eNot a) L)) ∈ notK k (t + 1) S a acc := by
  unfold notK; beta_reduce
  rw [brecF _ _ hz, Nat.add_sub_cancel]
  rcases hL with rfl | rfl
  · rw [tabs1_insE hzg hr0] at hsep
    exact emitS_mem hsep hk
  · rw [tabs1_insE hzg (good_insE hr0 ha), tabs1_insE ha hr0] at hsep
    exact emitS_sup (emitS_mem hsep hk)

theorem innerK_sup {k t : ℕ} {S : List (ℕ × ℕ × ℕ)} {a : ℕ × ℕ × ℕ} :
    ∀ {l : List (ℕ × ℕ × ℕ)} {acc : List (List ℕ)} {x : List ℕ}, x ∈ acc → x ∈ innerK k t S a l acc
  | [], _, _, h => h
  | d :: l, acc, x, h => by
    show x ∈ pairK k t S a d false (pairK k t S a d true (innerK k t S a l acc))
    exact pairK_sup (pairK_sup (innerK_sup h))

theorem innerK_mem {k t : ℕ} {S : List (ℕ × ℕ × ℕ)} {a : ℕ × ℕ × ℕ} {x : List ℕ} {d : ℕ × ℕ × ℕ} {c : Bool}
    (H : ∀ acc, x ∈ pairK k t S a d c acc) :
    ∀ {l : List (ℕ × ℕ × ℕ)} {acc : List (List ℕ)}, d ∈ l → x ∈ innerK k t S a l acc
  | [], _, h => by cases h
  | d' :: l, acc, h => by
    show x ∈ pairK k t S a d' false (pairK k t S a d' true (innerK k t S a l acc))
    rcases List.mem_cons.mp h with rfl | h'
    · cases c
      · exact H _
      · exact pairK_sup (H _)
    · exact pairK_sup (pairK_sup (innerK_mem H h'))

theorem outerK_sup {k t : ℕ} {S : List (ℕ × ℕ × ℕ)} :
    ∀ {l : List (ℕ × ℕ × ℕ)} {acc : List (List ℕ)} {x : List ℕ}, x ∈ acc → x ∈ outerK k t S l acc
  | [], _, _, h => h
  | a :: l, acc, x, h => by
    show x ∈ innerK k t S a l (notK k t S a (outerK k t S l acc))
    exact innerK_sup (notK_sup (outerK_sup h))

theorem outerK_pair {k t : ℕ} {S : List (ℕ × ℕ × ℕ)} {x : List ℕ} {a d : ℕ × ℕ × ℕ} {c : Bool}
    (H : ∀ acc, x ∈ pairK k t S a d c acc) :
    ∀ {l : List (ℕ × ℕ × ℕ)} {acc : List (List ℕ)}, [a, d].Sublist l → x ∈ outerK k t S l acc
  | [], _, h => by simp at h
  | b :: l, acc, h => by
    show x ∈ innerK k t S b l (notK k t S b (outerK k t S l acc))
    rcases List.sublist_cons_iff.mp h with h' | ⟨r, hr, h'⟩
    · exact innerK_sup (notK_sup (outerK_pair H h'))
    · injection hr with hab hr'
      subst hab; subst hr'
      exact innerK_mem H (List.singleton_sublist.mp h')

theorem outerK_not {k t : ℕ} {S : List (ℕ × ℕ × ℕ)} {x : List ℕ} {a : ℕ × ℕ × ℕ}
    (H : ∀ acc, x ∈ notK k t S a acc) :
    ∀ {l : List (ℕ × ℕ × ℕ)} {acc : List (List ℕ)}, a ∈ l → x ∈ outerK k t S l acc
  | [], _, h => by cases h
  | b :: l, acc, h => by
    show x ∈ innerK k t S b l (notK k t S b (outerK k t S l acc))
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
    ∃ ws', (∀ acc, (t :: ws') ∈ outerK k t S S acc) ∧ ws'.Nodup ∧ ws'.toFinset = insert (opN c x.1 y.1) rest := by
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
      ∃ ws', (∀ acc, (t :: ws') ∈ outerK k t S S acc) ∧ ws'.Nodup ∧
        ws'.toFinset = insert (opN c x.1 y.1) rest := by
    intro L hL hLg hLn hLs
    have hl'g : ∀ e ∈ insE (eOp c x y) L, GoodE e := good_insE hLg hzg
    have hl'n : ((insE (eOp c x y) L).map Prod.fst).Nodup := nodup_insE hLn (hzS L hLs)
    have hl's : setOf (insE (eOp c x y) L) = insert (opN c x.1 y.1) rest := by rw [setOf_insE, hLs, hz1]
    have hlive' : live2 TT k t (setOf (insE (eOp c x y) L)) := by rw [hl's]; exact hlive
    have hk : keepV k t (insE (eOp c x y) L) = true := keep_of_live hl'g hl'n hlive'
    have hsep : sepT (tabs (insE (eOp c x y) L)).1 = true := by
      obtain ⟨_, _, _, _, hgb⟩ := live2_inv k t _ hlive'
      exact sep_ok hl'g hgb.1
    refine ⟨wsOf (insE (eOp c x y) L), fun acc => outerK_pair (fun acc' => pairK_mem acc' hskip hr0g (hS x hx) (hS y hy)
      hzg hL hsep hk) hxy,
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
    ∃ ws', (∀ acc, (t :: ws') ∈ outerK k t S S acc) ∧ ws'.Nodup ∧ ws'.toFinset = insert (opN c a d) rest := by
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
    ∃ ws', (∀ acc, (t' :: ws') ∈ outerK k (t' + 1) S S acc) ∧ ws'.Nodup ∧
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
      ∃ ws', (∀ acc, (t' :: ws') ∈ outerK k (t' + 1) S S acc) ∧ ws'.Nodup ∧
        ws'.toFinset = insert (Nat.xor F64 x.1) rest := by
    intro L hL hLg hLn hLs
    have hl'g : ∀ e ∈ insE (eNot x) L, GoodE e := good_insE hLg hzg
    have hl'n : ((insE (eNot x) L).map Prod.fst).Nodup := nodup_insE hLn (hzS L hLs)
    have hl's : setOf (insE (eNot x) L) = insert (Nat.xor F64 x.1) rest := by rw [setOf_insE, hLs, eNot_fst]
    have hlive' : live2 TT k t' (setOf (insE (eNot x) L)) := by rw [hl's]; exact hlive
    have hk : keepV k t' (insE (eNot x) L) = true := keep_of_live hl'g hl'n hlive'
    have hsep : sepT (tabs (insE (eNot x) L)).1 = true := by
      obtain ⟨_, _, _, _, hgb⟩ := live2_inv k t' _ hlive'
      exact sep_ok hl'g hgb.1
    refine ⟨wsOf (insE (eNot x) L), fun acc => outerK_not (fun acc' => notK_mem acc' hskip hr0g (hS x hx) hzg hL
      hsep hk) hx,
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
def chkLev (j : ℕ) (L next : List (List ℕ)) : Bool :=
  andB (smallL L) (andB (noGoalL L) (subWF FUEL (dedupS (expandL j L)) next))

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
    (H : ∀ acc, x ∈ outerK j t (mkL ws) (mkL ws) acc) : ∀ {L : List (List ℕ)}, (t :: ws) ∈ L → x ∈ expandL j L
  | [], h => by cases h
  | key :: L, h => by
    rcases List.mem_cons.mp h with h' | h'
    · rw [← h']; exact H _
    · show x ∈ List.rec (motive := fun _ => List (List ℕ)) (expandL j L)
        (fun t ws _ => outerK j t (mkL ws) (mkL ws) (expandL j L)) key
      cases key with
      | nil => exact mem_expandL H h'
      | cons t2 ws2 => exact outerK_sup (mem_expandL H h')

theorem lev_sound (j : ℕ) (L next : List (List ℕ)) (h : chkLev j L next = true)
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
    have hx := hsub' _ (mem_dedupS (mem_expandL hmem hkey))
    exact hn _ hx t ws' rfl hnd' (by rw [hfs]; exact tail)
  · obtain ⟨ws', hmem, hnd', hfs⟩ := kid_not hS hSn ha hc hzs hs tail
    have hx := hsub' _ (mem_dedupS (mem_expandL hmem hkey))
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

def INP : List ℕ := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def f (x : Fin 6 → Bool) : Bool := (18299586472500867232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

theorem hX_len : X64.length = 64 := by simp [X64, rows64]
theorem hX_wlen : ∀ w ∈ X64, w.length = 6 := by simp [X64, oneRow]
theorem hINP_nd : INP.Nodup := by decide +kernel
theorem hINP_lt : ∀ w ∈ INP, w < 2 ^ 64 := by decide +kernel
theorem hINP_cov : (List.range 6).all (fun i => INP.contains (beh X64 i)) = true := by decide +kernel
theorem hGOAL_eq : enc (rows64.map f) = TT := by decide +kernel

def ROOTS : List (List ℕ) := (INP.sublists.filter (fun l => keepV 10 1 (mkL l))).map (fun l => 1 :: l)

def C9_0 : List (List ℕ) := [
  [1, 0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaa00aa00aa00aa00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaa0000aaaa0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaa00000000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccc0000cccc0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccc00000000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f00000f0f00000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff000000ff000000, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff0000000000, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfff0fff0fff0fff0, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff000000000000, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffaaaaffffaaaa, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffccccffffcccc, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffff0f0fffff0f0, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffff00ffffff00, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffcccccccc],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000, 0xfffffffff0f0f0f0]]

def C9_1 : List (List ℕ) := [
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffff0000]]

def V9 : List (List ℕ) := C9_0 ++ (C9_1)

def C8_0 : List (List ℕ) := [
  [1, 0x8800880088008800, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0x8800880088008800, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff88888888],
  [1, 0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffff0000],
  [1, 0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffccccffffcccc, 0xffffffff00000000],
  [1, 0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xa8a8a8a8a8a8a8a8, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaa00aa00aa00aa00, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaa00aa00aa00aa00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaa0000aaaa0000, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaa0000aaaa0000, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaa0000aaaa0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaa0000aaaa0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaa0000aaaa0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaa0a0aaaaa0a0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaa00000000, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaa00000000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaa00aa00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xc000c000c000c000, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xc8c8c8c8c8c8c8c8, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]]

def C8_1 : List (List ℕ) := [
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc000000cc000000, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc0000000000, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccc00000000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffaaaaffffaaaa, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcc00cc00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffff00ffffff00, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f00000f0f00000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]]

def C8_2 : List (List ℕ) := [
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff000000ff000000, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff0000000000, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfff0fff0fff0fff0, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff000000000000, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffaaaaffffaaaa, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffcc00ffffcc00, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffccccffffcccc, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffff0f0fffff0f0, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffff00ffffff00, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffcc00cc00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffcccccccc],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000, 0xfffffffff0f0f0f0],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcc00cc00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffff00ffffff00, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc88cc88cc88cc88, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc88cc88cc88cc88, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc88cc88cc88cc88, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xccc0ccc0ccc0ccc0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]]

def C8_3 : List (List ℕ) := [
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccc0000cccc0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccc0000cccc0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xccccc0c0ccccc0c0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccc00cccccc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffff00ffffff00, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccc00cccccc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccc00000000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccc88888888, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xe0e0e0e0e0e0e0e0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeaeaeaeaeaeaeaea, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xecececececececec, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xee00ee00ee00ee00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf000f000f000f000, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffffffff000f000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0a0f0a0f0a0f0a0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0c0f0c0f0c0f0c0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f00000f0f00000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f000f0f0f000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffaaffaaffaaffaa, 0xffff0000ffff0000]]

def C8_4 : List (List ℕ) := [
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffccffccffccffcc, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfff0fff0ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffff00ffffff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0a0a0a0a0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f000f000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f000f000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f000f000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f00000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfa00fa00fa00fa00, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfa00fa00fa00fa00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafa00000000, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfc00fc00fc00fc00, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfc00fc00fc00fc00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcccfcccfcccfccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfc00000000, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff000000ff000000, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00cc00ff00cc00, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00f000ff00f000, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00f000ff00f000, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff0000000000, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00aa00aa00, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00aa00aa00, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00cc00cc00, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00f000f000, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]]

def C8_5 : List (List ℕ) := [
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xff88ff88ff88ff88, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffa0ffa0ffa0ffa0, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffaaff00ffaaff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffaaffaaff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffffffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffc0ffc0ffc0ffc0, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffccff00ffccff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffccffccff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffffffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffeeffeeffeeffee, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfff0ff00fff0ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfff0fff000000000, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfff0fff0ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfff0fff0ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfff0fff0fff0fff0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff000000000000, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ff000000, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffaaaaffffaaaa, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffccccffffcccc, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffccccffffcccc, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffeeeeffffeeee, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffff000fffff000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffff0f000000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffff0f0ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffff0f0fffff0f0, 0xffffffffff00ff00]]

def C8_6 : List (List ℕ) := [
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffff00ff00ff00, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffff00ffffff00, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffff00ffffff00, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffff00ffffff00, 0xffffffffffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffff00ffffff00, 0xffffffffffffff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffaaffffffaa, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffccffffffcc, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffeeeeeeee],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000, 0xfffffffff000f000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffffccffcc],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffffffff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff88888888],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffa0a0a0a0],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaa00aa00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaa0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa, 0xffffffffcccccccc],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa, 0xffffffffeeeeeeee],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcc00cc00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccc0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffffffff000f000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffffffff0f00000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffffffff0f0f0f0, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00, 0xffffffffffccffcc],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00, 0xfffffffffff0fff0]]

def C8_7 : List (List ℕ) := [
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00, 0xffffffffffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00, 0xffffffffffffff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffff0000, 0xffffffffffffff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffffaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffffff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfff0ff00fff0ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xfcfcccccfcfccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcccccccccccccccc, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcccccccccccccccc, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcccccccccccccccc, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafaaaaafafaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xff00ff00ff00ff00, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa]]

def V8 : List (List ℕ) := C8_0 ++ (C8_1 ++ (C8_2 ++ (C8_3 ++ (C8_4 ++ (C8_5 ++ (C8_6 ++ (C8_7)))))))

def C7_0 : List (List ℕ) := [
  [1, 0x8800880088008800, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0x8800880088008800, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0x8800880088008800, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f000f000, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xa8a0a8a0a8a0a8a0, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xa8a0a8a0a8a0a8a0, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xa8a8a8a8a8a8a8a8, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaa00aa00aa00aa00, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaa0000aaaa0000, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaa0000aaaa0000, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaa0000aaaa0000, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaa0000aaaa0000, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaa0000aaaa0000, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaa0000aaaa0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaa0a0aaaaa0a0, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaa0a0aaaaa0a0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaa00000000, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaa00aa00, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xc000c000c000c000, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xc000c000c000c000, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xc000c000c000c000, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xc800c800c800c800, 0xf0f0f0f0f0f0f0f0, 0xfa00fa00fa00fa00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xc800c800c800c800, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xc8c8c8c8c8c8c8c8, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00]]

def C7_1 : List (List ℕ) := [
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc000000cc000000, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc000000cc000000, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc000000cc000000, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00c000cc00c000, 0xf0f0f0f0f0f0f0f0, 0xff00f000ff00f000, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00c000cc00c000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc0000000000, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc0088008800, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc0088008800, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccc00000000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccc88888888, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0a0a0a0a0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f000f000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffa0a0a0a0],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffeeaaeeaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffffaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffa0ffa0ffa0ffa0, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfff0fff0ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffff00ffffff00, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xfffffffff000f000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffffffff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xfcf0fcf0fcf0fcf0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000]]

def C7_2 : List (List ℕ) := [
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xeca0eca0eca0eca0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xeeaacc00eeaacc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffcc00cc00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xfffffffff000f000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0a0f0a0f0a0f0a0, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f00000f0f00000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f000f0f0f000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xfff0fff0ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffff00ffffff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f000000000, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0a0a0a0a0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0c000c000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f000f000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f000f000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f000f000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f000f000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f00000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfa00fa00fa00fa00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xffff0000ffff0000, 0xffffffff00000000]]

def C7_3 : List (List ℕ) := [
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafa00000000, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfc00fc00fc00fc00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfcf0fcf000000000, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfcf0fcf0cc00cc00, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfcf0fcf0fcf0fcf0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfc00000000, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfcfcfcfcfc, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff000000ff000000, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00f000ff00f000, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff0000000000, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00f000f000, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfff0fff000000000, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfff0fff0ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffcc00ffffcc00, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffccccffffcccc, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffff0f000000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffff0f0ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff88008800],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff88888888],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffa0a0a0a0],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaa00aa00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaa0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffc000c000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcc000000]]

def C7_4 : List (List ℕ) := [
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcc00cc00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccc0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffeeaaeeaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffffffff000f000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffffffff0f00000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffffaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffffcc00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffffff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff88ff88ff88ff88, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffa0ffa0ffa0ffa0, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffaaff00ffaaff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffaaffaaff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffcc00ffffcc00, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffffcc00cc00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffffffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffccff00ffccff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffccffccff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfff0ff00fff0ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfff0fff0ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfff0fff0ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfff0fff0fff0fff0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff000000000000, 0xffff0000ffff0000, 0xffffffffff00ff00]]

def C7_5 : List (List ℕ) := [
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ff000000, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffaaaaffffaaaa, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffcc00ffffcc00, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffccccffffcccc, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xfffff000fffff000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xfffff0f0fffff0f0, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffff00ff00ff00, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffff00ffffff00, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffff00ffffff00, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffff00ffffff00, 0xffffffffcc00cc00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffff00ffffff00, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffff00ffffff00, 0xffffffffffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffff00ffffff00, 0xffffffffffffff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffaaffffffaa, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000, 0xfffffffff000f000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffffffff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffaaaaaaaa, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffaaaaaaaa, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffcc00cc00, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffcccccccc, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xfffffffff000f000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xfffffffff0f0f0f0, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00, 0xffffffffffccffcc],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00, 0xfffffffffff0fff0],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00, 0xffffffffffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00, 0xffffffffffffff00]]

def C7_6 : List (List ℕ) := [
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffffff0000, 0xffffffffffffff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffffffff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf8f0f8f0f8f0f8f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfafafafafafafafa, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfc00fc00fc00fc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0f0f0fcf0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf000000000, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xfefafefafefafefa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffaaaaffffaaaa, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcc00cc00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffff00ffffff00, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc88cc88cc88cc88, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcc88cc88],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc88cc88cc88cc88, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc88cc88cc88cc88, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xccc0cc00ccc0cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xccc0cc00ccc0cc00, 0xf0f0f0f0f0f0f0f0, 0xfff0ff00fff0ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xccc0ccc0cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfff0fff0ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xccc0ccc0ccc0ccc0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xccccc0c0ccccc0c0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00]]

def C7_7 : List (List ℕ) := [
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccc00cccccc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccc00cccccc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffffff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccc00cc00, 0xf0f0f0f0f000f000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffffff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccc88cc88, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccc88cc88, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xccccccccccc0ccc0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffffff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xee00ee00ee00ee00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf000f000f000f000, 0xf0f0f0f0a0a0a0a0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0a0f0a0f0a0f0a0, 0xf0f0f0f000000000, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0a0a0a0a0, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f000f000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0a0f0a0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0a0f0a0, 0xff00ff00ff00ff00, 0xffaaffaaffaaffaa, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0a0f0a0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0a0f0a0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0a0f0a0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0a0f0a0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0a0f0a0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xf8f8f8f888888888, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfa00fa00fa00fa00, 0xffff0000ffff0000, 0xfffffffffa00fa00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfa00fa00fa00fa00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafa00fa00, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafaaafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfc00fc00fc00fc00, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa]]

def C7_8 : List (List ℕ) := [
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfc00fc00fc00fc00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfc00fc00fc00fc00, 0xffff0000ffff0000, 0xfffffffffc00fc00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfc00fc00fc00fc00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcf0fcf0cc00cc00, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfca8a8a8a8, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfcfc00fc00, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00cc00ff00cc00, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00cc00ff00cc00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00f000ff00f000, 0xffff0000ffff0000, 0xffffffffff00f000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00f000ff00f000, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00cc00cc00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfff0fff0ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfff0fff0ffa0ffa0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfff0fff0fff0ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfffafffaff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfffafffaffaaffaa, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfffcfffcff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffff0f0ff00f000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffff0f0fffff000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffffff0ff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffffff0ffffff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffeeaaeeaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffffffff000f000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffffffff0a0f0a0],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffffffff0f0f000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffffffffa00fa00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffffffffaaafaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffffffffc00fc00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00f000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00]]

def C7_9 : List (List ℕ) := [
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff88ff88],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffa0ffa0],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffaaff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffccff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffffffffff0ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffffffffffff000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffffff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffffffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfff0ff00fff0ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfff0ff00fff0ff00, 0xffff0000ffff0000, 0xfffffffffff0ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfff0fff0ff00ff00, 0xffff0000ffff0000, 0xffffff00ffffff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcc00cc00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xfc00cc00fc00cc00, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xfcf0cc00fcf0cc00, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xfcfcccccfcfccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffcc00ffffcc00, 0xffffffff00000000],
  [1, 0xc888c888c888c888, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xc8c8c8c888888888, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffeeaaeeaa],
  [1, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xcc00cc00cc00cc00, 0xeaaaeaaaeaaaeaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xeeaaaaaaeeaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]]

def C7_10 : List (List ℕ) := [
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcc00cc00],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffeeaaeeaa],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffff0000],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffff00ffffff00, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffff00ff00],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafaaaaafafaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc88cc88cc88cc88, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcccccccccccccccc, 0xeaeaeaeaeaeaeaea, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xcccccccccccccccc, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xcccccccccccccccc, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffeeaaeeaa],
  [1, 0xcccccccccccccccc, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xcccccccccccccccc, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]]

def C7_11 : List (List ℕ) := [
  [1, 0xcccccccccccccccc, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f000f000, 0xf0f0f0f0f0f0f0f0, 0xfafafafafaaafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfa00fa00aa00aa00, 0xfafafafaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfa00fa00fa00fa00, 0xfaaafaaafaaafaaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffffffff000f000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffffffffaaafaaa],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffff0000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafaaaaafafaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafaaafafafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xfefefefeeeeeeeee, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xff00ff00ff00ff00, 0xffaaffaaffaaffaa, 0xffff0000ffff0000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xff00ff00ff00ff00, 0xffccffccffccffcc, 0xffff0000ffff0000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xff00ff00ff00ff00, 0xfff0fff0ff00ff00, 0xffff0000ffff0000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xff00ff00ff00ff00, 0xfffafffaffaaffaa, 0xffff0000ffff0000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffff00ffffff00],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafaaafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafaaafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafaaafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfc00fc00fc00fc00, 0xfeaafeaafeaafeaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfeaafeaafeaafeaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]]

def V7 : List (List ℕ) := C7_0 ++ (C7_1 ++ (C7_2 ++ (C7_3 ++ (C7_4 ++ (C7_5 ++ (C7_6 ++ (C7_7 ++ (C7_8 ++ (C7_9 ++ (C7_10 ++ (C7_11)))))))))))

def C6_0 : List (List ℕ) := [
  [0, 0x115533ff115533ff, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0x8800880088008800, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f000f000, 0xffff0000ffff0000],
  [1, 0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xa8a0a8a0a8a0a8a0, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xa8a0a8a0a8a0a8a0, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaa0000aaaa0000, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaa0000aaaa0000, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaa0000aaaa0000, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaa0000aaaa0000, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaa0000aaaa0000, 0xcccccccccccccccc, 0xf0f0f0f0f0a0f0a0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaa0a0aaaaa0a0, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xc000c000c000c000, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xc800c800c800c800, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xfffffffffa00fa00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xc800c800c800c800, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc000000cc000000, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00c000cc00c000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00f000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00c000cc00c000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc0088008800, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf000f000f000f000, 0xf0f0f0f0a0a0a0a0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0a0f0a0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0a0f0a0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfff0fff0ffa0ffa0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xeca0eca0eca0eca0, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xeeaacc00eeaacc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xf0f0f0f0a0a0a0a0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0a0f0a0f0a0f0a0, 0xf0f0f0f000000000, 0xffff0000ffff0000]]

def C6_1 : List (List ℕ) := [
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0a0f0a0f0a0f0a0, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f000000000, 0xfcf0fcf0fcf0fcf0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0a0a0a0a0, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0a0a0a0a0, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f000f000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f000f000, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0a0f0a0, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0a0f0a0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0a0f0a0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0a0f0a0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0a0f0a0, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0a0f0a0, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0a0f0a0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0a0f0a0, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafafa00fa00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafafaaafaaa, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfc00fc00fc00fc00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfca0fca0fca0fca0, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfcf0fcf0a8a0a8a0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfcf0fcf0cc00cc00, 0xffaaffaaffaaffaa, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfcf0fcf0eca0eca0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfcf0fcf0fc00fc00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfca8a8a8a8, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfcfc00fc00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfff0fff0ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfff0fff0ffa0ffa0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfff0fff0fff0ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfffafffaff00ff00, 0xffff0000ffff0000]]

def C6_2 : List (List ℕ) := [
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfffafffaffaaffaa, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfffcfffcff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffcc00ffffcc00, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xfffff0f0ff00f000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xfffff0f0fffff000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xfffffff0ff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xfffffff0ffffff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xfffffffff000f000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xfffffffff0a0f0a0],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xfffffffff0f0f000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xfffffffffa00fa00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xfffffffffaaafaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xfffffffffc00fc00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00f000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff88ff88],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffffa0ffa0],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffffaaff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffffccff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xfffffffffff0ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xfffffffffffff000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffffffff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffffffffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf8f0f8f0f8f0f8f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf8f0f8f0f8f0f8f0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf8f0f8f0f8f0f8f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfaaafaaafaaafaaa, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfafafafaaaaaaaaa, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfafafafafafafafa, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffff00ff00]]

def C6_3 : List (List ℕ) := [
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfc00fc00fc00fc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfca0fca0fca0fca0, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0f0f0fcf0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0f0f0fcf0f0f0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0f0f0fcf0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf000000000, 0xfcf0fcf0fcf0fcf0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0a8a0a8a0, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0f8f0f8f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fc00fc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xfeaafeaafeaafeaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xfefafefaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xfefafefafefafefa, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffa0a0a0a0],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffa8a0a8a0],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffeeaaeeaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffffaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffa0ffa0ffa0ffa0, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffffcc00cc00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffffffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xfff0fff0ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffaaaaffffaaaa, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffff00ffffff00, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffaaffffffaa, 0xffffffff00000000]]

def C6_4 : List (List ℕ) := [
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffff00000000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffaaaaaaaa, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffaaaaaaaa, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xfffffffff000f000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xfffffffffc00fc00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffff00ff00, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffffffff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc88cc88cc88cc88, 0xf0f0f0f0f0a0f0a0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xccc0cc00ccc0cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xccc0cc00ccc0cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xfffffffffff0ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccc00cc00, 0xf0f0f0f0f0a0f0a0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccc88cc88, 0xf0f0f0f0f0a0f0a0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0a0a0a0a0, 0xfc00fc00fc00fc00, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0a0a0a0a0, 0xfc00fc00fc00fc00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0a0f0a0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0a0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xfff0fff0ffa0ffa0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xfc00cc00fc00cc00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xfcf0cc00fcf0cc00, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffcc00ffffcc00, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xfcf0fcf0fcf0fcf0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffcc00ffffcc00, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffcc00ffffcc00, 0xffffffffff00ff00],
  [1, 0xc800c800c800c800, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xc8c8c8c8c888c888, 0xf0f0f0f0f0f0f0f0, 0xfafafafafaaafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafaaafaaa, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xeaaaeaaaeaaaeaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xcc00cc00cc00cc00, 0xeeaaaaaaeeaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00]]

def C6_5 : List (List ℕ) := [
  [1, 0xcc00cc00cc00cc00, 0xeeaacc00eeaacc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xcc00cc00cc00cc00, 0xeeaacc00eeaacc00, 0xf0f0f0f0f0f0f0f0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f000f000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xfff0fff0ff00ff00, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xfffffffff000f000],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffffffff00],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffeeaaeeaa],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xfcf0fcf0fcf0fcf0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f000f000, 0xf0f0f0f0f0f0f0f0, 0xfafafafafaaafaaa, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xffff0000ffff0000, 0xffffffffcc00cc00],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xffff0000ffff0000, 0xfffffffff000f000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xffff0000ffff0000, 0xfffffffffaaafaaa],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfaaafaaafaaafaaa, 0xffff0000ffff0000, 0xffffffffffff0000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafaaaaafafaaaaa, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafaaafafafaaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xffaaffaaffaaffaa, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xfff0fff0ff00ff00, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xfffafffaffaaffaa, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xffff0000ffff0000, 0xffffff00ffffff00]]

def C6_6 : List (List ℕ) := [
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafaaaaaaaaa, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafaeaaaeaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafafaaafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafafaaafaaa, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafafaaafaaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafafaaafaaa, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfeaafeaafeaafeaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfefafefaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfefafefaeeaaeeaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xfaaafaaafaaafaaa, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xfafafafaaaaaaaaa, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xfafafafafafafafa, 0xfcf0fcf0fcf0fcf0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xcc00cc00cc00cc00, 0xfafafafafafafafa, 0xfcf0fcf0fcf0fcf0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xfeaafeaafeaafeaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xfefafefaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xfefafefafefafefa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xfefafefafefafefa, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xcccccccccc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafafaaafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0a0f0a0, 0xfaaafaaafaaafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0a0f0a0, 0xfafafafaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0a0f0a0, 0xfafafafafaaafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfa00fa00fa00fa00, 0xfafafafafaaafaaa, 0xffff0000ffff0000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafaaafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]]

def V6 : List (List ℕ) := C6_0 ++ (C6_1 ++ (C6_2 ++ (C6_3 ++ (C6_4 ++ (C6_5 ++ (C6_6))))))

def C5_0 : List (List ℕ) := [
  [0, 0x115533ff115533ff, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [0, 0x115533ff115533ff, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [0, 0x115533ff115533ff, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0x8800880088008800, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0a0f0a0, 0xffff0000ffff0000],
  [1, 0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fc00fc00, 0xffff0000ffff0000],
  [1, 0xa8a0a8a0a8a0a8a0, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f000f000, 0xffff0000ffff0000],
  [1, 0xa8a0a8a0a8a0a8a0, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fc00fc00, 0xffff0000ffff0000],
  [1, 0xaaaa0000aaaa0000, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0a0f0a0, 0xffff0000ffff0000],
  [1, 0xaaaa0000aaaa0000, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xc000c000c000c000, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0a0f0a0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc000000cc000000, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0a0f0a0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc0088008800, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0a0f0a0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xcccccccccccccccc, 0xfcf0fcf0fca0fca0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xeca0eca0eca0eca0, 0xf0f0f0f0f000f000, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xfcf0fcf0a8a0a8a0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xfcf0fcf0eca0eca0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0a0f0a0f0a0f0a0, 0xfcf0fcf0cc00cc00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f000000000, 0xfca0fca0fca0fca0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0a0a0a0a0, 0xfc00fc00fc00fc00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0a0f0a0, 0xfcf0fcf0fca0fca0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0a0f0a0, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0a0f0a0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0a0f0a0, 0xffff0000ffff0000, 0xffffcc00ffffcc00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0a0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfcf0fcf0fca0fca0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf8f0f8f0f8f0f8f0, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfafafafafaaafaaa, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfc00fc00fc00fc00, 0xfcf0fcf0a8a0a8a0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfca0fca0fca0fca0, 0xfcf0fcf000000000, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0f0f0fcf0f0f0, 0xffff0000ffff0000, 0xffffffffffaaffaa]]

def C5_1 : List (List ℕ) := [
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0f8f0f8f0, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fca0fca0, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fca0fca0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fca0fca0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fca0fca0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fca0fca0, 0xffff0000ffff0000, 0xffffffff00000000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fca0fca0, 0xffff0000ffff0000, 0xffffffffaaaaaaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fca0fca0, 0xffff0000ffff0000, 0xffffffffff00ff00],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fca0fca0, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xfefafefafeaafeaa, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xfff0fff0ffa0ffa0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xfffafffaffaaffaa, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xfffffffff0a0f0a0],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xfffffffffaaafaaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xfffffffffca0fca0],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xfffffffffeaafeaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffffa0ffa0],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffffffffaa],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcfcfcfcfcfcfcfc, 0xfff0fff0ffa0ffa0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfc00fc00fc00fc00, 0xfcf0fcf0fca0fca0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfcf0fcf0fca0fca0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffcc00ffffcc00, 0xffffffffffaaffaa],
  [1, 0xc800c800c800c800, 0xf0f0f0f0f0f0f0f0, 0xfafafafafaaafaaa, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xeeaacc00eeaacc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xf0f0f0f0f0a0f0a0, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0a0f0a0, 0xfaaafaaafaaafaaa, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0a0f0a0, 0xfafafafaaaaaaaaa, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0a0f0a0, 0xfafafafafaaafaaa, 0xffff0000ffff0000]]

def C5_2 : List (List ℕ) := [
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafafaaafaaa, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafaaa, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xfefafefafeaafeaa, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xfaaafaaafaaafaaa, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xfffffffffaaafaaa],
  [1, 0xcc00cc00cc00cc00, 0xfafafafaaaaaaaaa, 0xfcf0fcf0fcf0fcf0, 0xfffafffaffaaffaa, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xfafafafafaaafaaa, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xfafafafafafafafa, 0xfcf0fcf0fcf0fcf0, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xfeaafeaafeaafeaa, 0xffff0000ffff0000, 0xfffffffffeaafeaa],
  [1, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xfefafefaaaaaaaaa, 0xfffafffaffaaffaa, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xfefafefafeaafeaa, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xfefafefafefafefa, 0xffff0000ffff0000, 0xffffffffffaaffaa]]

def V5 : List (List ℕ) := C5_0 ++ (C5_1 ++ (C5_2))

def C4_0 : List (List ℕ) := [
  [0, 0x115533ff115533ff, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffffaaffaa],
  [1, 0xaaaa0000aaaa0000, 0xcc00cc00cc00cc00, 0xfcf0fcf0fca0fca0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xf8f0f8f0f8a0f8a0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0f0f0fca0f0a0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0f8a0f8a0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fca0fca0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00, 0xfcf0fcf0fcf0fca0, 0xffff0000ffff0000],
  [1, 0xaaaaaaaaaaaaaaaa, 0xfcf0fcf0fca0fca0, 0xffff0000ffff0000, 0xffffcc00ffffcc00],
  [1, 0xcc00cc00cc00cc00, 0xeeaacc00eeaacc00, 0xf0f0f0f0f0a0f0a0, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xeeaaeeaaeeaaeeaa, 0xfcf0fcf0fca0fca0, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xf8f0f8f0f8a0f8a0, 0xfafafafafaaafaaa, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xfaaafaaafaaafaaa, 0xfcf0fcf0f8a0f8a0, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xfaaafaaafaaafaaa, 0xfcf0fcf0fca0fca0, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xfafafafaaaaaaaaa, 0xfcf0fcf0fca0fca0, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xfafafafafaaafaaa, 0xfcf0fcf0fca0fca0, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xfcf0fcf0fca0fca0, 0xfeaafeaafeaafeaa, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xfcf0fcf0fca0fca0, 0xfefafefaaaaaaaaa, 0xffff0000ffff0000],
  [1, 0xcc00cc00cc00cc00, 0xfcf0fcf0fca0fca0, 0xfefafefafeaafeaa, 0xffff0000ffff0000]]

def V4 : List (List ℕ) := C4_0

def C3_0 : List (List ℕ) := [
  [0, 0x115533ff115533ff, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0a0f0a0, 0xffff0000ffff0000]]

def V3 : List (List ℕ) := C3_0

def V2 : List (List ℕ) := []

theorem ok2 : ∀ key ∈ V2, deadK 2 key := by
  unfold V2; exact all_dead_nil

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv3_0 : chkLev 2 C3_0 V2 = true := by decide +kernel

theorem ok3 : ∀ key ∈ V3, deadK 3 key := by
  unfold V3; exact lev_sound 2 _ _ lv3_0 ok2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv4_0 : chkLev 3 C4_0 V3 = true := by decide +kernel

theorem ok4 : ∀ key ∈ V4, deadK 4 key := by
  unfold V4; exact lev_sound 3 _ _ lv4_0 ok3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv5_0 : chkLev 4 C5_0 V4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv5_1 : chkLev 4 C5_1 V4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv5_2 : chkLev 4 C5_2 V4 = true := by decide +kernel

theorem ok5 : ∀ key ∈ V5, deadK 5 key := by
  unfold V5; exact dead_app (lev_sound 4 _ _ lv5_0 ok4) (dead_app (lev_sound 4 _ _ lv5_1 ok4) (lev_sound 4 _ _ lv5_2 ok4))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv6_0 : chkLev 5 C6_0 V5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv6_1 : chkLev 5 C6_1 V5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv6_2 : chkLev 5 C6_2 V5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv6_3 : chkLev 5 C6_3 V5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv6_4 : chkLev 5 C6_4 V5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv6_5 : chkLev 5 C6_5 V5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv6_6 : chkLev 5 C6_6 V5 = true := by decide +kernel

theorem ok6 : ∀ key ∈ V6, deadK 6 key := by
  unfold V6; exact dead_app (lev_sound 5 _ _ lv6_0 ok5) (dead_app (lev_sound 5 _ _ lv6_1 ok5) (dead_app (lev_sound 5 _ _ lv6_2 ok5) (dead_app (lev_sound 5 _ _ lv6_3 ok5) (dead_app (lev_sound 5 _ _ lv6_4 ok5) (dead_app (lev_sound 5 _ _ lv6_5 ok5) (lev_sound 5 _ _ lv6_6 ok5))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_0 : chkLev 6 C7_0 V6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_1 : chkLev 6 C7_1 V6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_2 : chkLev 6 C7_2 V6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_3 : chkLev 6 C7_3 V6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_4 : chkLev 6 C7_4 V6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_5 : chkLev 6 C7_5 V6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_6 : chkLev 6 C7_6 V6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_7 : chkLev 6 C7_7 V6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_8 : chkLev 6 C7_8 V6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_9 : chkLev 6 C7_9 V6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_10 : chkLev 6 C7_10 V6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv7_11 : chkLev 6 C7_11 V6 = true := by decide +kernel

theorem ok7 : ∀ key ∈ V7, deadK 7 key := by
  unfold V7; exact dead_app (lev_sound 6 _ _ lv7_0 ok6) (dead_app (lev_sound 6 _ _ lv7_1 ok6) (dead_app (lev_sound 6 _ _ lv7_2 ok6) (dead_app (lev_sound 6 _ _ lv7_3 ok6) (dead_app (lev_sound 6 _ _ lv7_4 ok6) (dead_app (lev_sound 6 _ _ lv7_5 ok6) (dead_app (lev_sound 6 _ _ lv7_6 ok6) (dead_app (lev_sound 6 _ _ lv7_7 ok6) (dead_app (lev_sound 6 _ _ lv7_8 ok6) (dead_app (lev_sound 6 _ _ lv7_9 ok6) (dead_app (lev_sound 6 _ _ lv7_10 ok6) (lev_sound 6 _ _ lv7_11 ok6)))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_0 : chkLev 7 C8_0 V7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_1 : chkLev 7 C8_1 V7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_2 : chkLev 7 C8_2 V7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_3 : chkLev 7 C8_3 V7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_4 : chkLev 7 C8_4 V7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_5 : chkLev 7 C8_5 V7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_6 : chkLev 7 C8_6 V7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_7 : chkLev 7 C8_7 V7 = true := by decide +kernel

theorem ok8 : ∀ key ∈ V8, deadK 8 key := by
  unfold V8; exact dead_app (lev_sound 7 _ _ lv8_0 ok7) (dead_app (lev_sound 7 _ _ lv8_1 ok7) (dead_app (lev_sound 7 _ _ lv8_2 ok7) (dead_app (lev_sound 7 _ _ lv8_3 ok7) (dead_app (lev_sound 7 _ _ lv8_4 ok7) (dead_app (lev_sound 7 _ _ lv8_5 ok7) (dead_app (lev_sound 7 _ _ lv8_6 ok7) (lev_sound 7 _ _ lv8_7 ok7)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_0 : chkLev 8 C9_0 V8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_1 : chkLev 8 C9_1 V8 = true := by decide +kernel

theorem ok9 : ∀ key ∈ V9, deadK 9 key := by
  unfold V9; exact dead_app (lev_sound 8 _ _ lv9_0 ok8) (lev_sound 8 _ _ lv9_1 ok8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lvR : chkLev 9 ROOTS V9 = true := by decide +kernel

theorem roots_dead : ∀ key ∈ ROOTS, deadK 10 key := lev_sound 9 ROOTS V9 lvR ok9

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGate g) (hs : C.size ≤ 10)
    (hn : cntN C.gates ≤ 1) (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = f x) : False := by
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
  have hb := build2_mono_k (to_build2 C.gates hF 6 X64 1 INP.toFinset hX_wlen hX_len hn hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress2 hb
  let l := INP.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ INP.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live2 TT 10 1 l.toFinset := hl_fs ▸ hlive
  have hlt : ∀ w ∈ l, w < 2 ^ 64 := fun w hw => hINP_lt w (List.mem_of_mem_filter hw)
  have hkeep : keepV 10 1 (mkL l) = true :=
    keep_of_live (good_mkL hlt) (by rw [fst_mkL]; exact hl_nd) (by rw [setOf_mkL]; exact hlive')
  have hroot : (1 :: l) ∈ ROOTS := List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl_sub, hkeep⟩, rfl⟩
  exact roots_dead _ hroot 1 l rfl hl_nd hlive'

end Main
end PEqualNP.Outside.L_meta_135878

theorem PEqualNP.Outside.L_meta_135878 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 10 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (18299586472500867232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, hfan, _, hsz, hnc, hev⟩
  exact PEqualNP.Outside.L_meta_135878.refute_core C (fun g hg => ⟨(hfan g hg).1, (hfan g hg).2⟩) (le_of_eq hsz) hnc hev
