import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135910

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

def TT : ℕ := 5787328863534448117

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

/-- some clique `C` among the members `s` of `l` has `|C| + β ≥ m` -/
def clqSub (l s : List (ℕ × ℕ × ℕ)) (m : ℕ) : Bool :=
  (fun vs : List (ℕ × ℕ) => Bool.rec (ext m vs [] 0 true) (orB (anyMid vs) (anyEdge vs)) (Nat.ble m 2))
    (zsOf (Nat.land TDm (Nat.xor F4K (oneTwo l).2)) s [])

def clqKill (l : List (ℕ × ℕ × ℕ)) (m : ℕ) : Bool := clqSub l l m

/-- the wires of `S` at the positions named by the bits of `e` -/
def selW (e : ℕ) (S : List (ℕ × ℕ × ℕ)) : List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun x _ ih e => Bool.rec (ih (Nat.div e 2)) (x.1 :: ih (Nat.div e 2)) (Nat.beq (Nat.mod e 2) 1)) S e
def memN (w : ℕ) (W : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun y _ ih => orB (Nat.beq y w) ih) W
def filtL (p : ℕ × ℕ × ℕ → Bool) (l : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ × ℕ)) [] (fun x _ ih => Bool.rec ih (x :: ih) (p x)) l
/-- the members of `l` a menu entry names: bit 0 the new wire `zw`, bit `i + 1` position `i` of the parent `S` -/
def pickE (e : ℕ) (S : List (ℕ × ℕ × ℕ)) (zw : ℕ) (l : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  (fun W : List ℕ => filtL (fun x => orB (andB (Nat.beq (Nat.mod e 2) 1) (Nat.beq x.1 zw)) (memN x.1 W)) l)
    (selW (Nat.div e 2) S)
/-- the menu entries only: a kid no entry kills is kept (and must then be in the next level) -/
def menuE (M : List ℕ) (S : List (ℕ × ℕ × ℕ)) (zw : ℕ) (l : List (ℕ × ℕ × ℕ)) (m : ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun e _ ih => orB (clqSub l (pickE e S zw l) m) ih) M
/-- no menu: the full search -/
def clqMenu (M : List ℕ) (S : List (ℕ × ℕ × ℕ)) (zw : ℕ) (l : List (ℕ × ℕ × ℕ)) (m : ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) (clqKill l m) (fun e rest _ => menuE (e :: rest) S zw l m) M

/-- the filter on a candidate of size `sz` with tables `A` at fuel `k` with NOT budget `t` -/
def keepF (k t sz : ℕ) (A : ℕ × ℕ) (nC : ℕ → ℕ) (cK : ℕ → Bool) : Bool :=
  Bool.rec false
    (Bool.rec false
      ((fun cap : ℕ => (fun nd : ℕ => Bool.rec false (!(cK (k + 3 - sz - nd))) (Nat.ble nd cap))
          (nC cap)) (minN t (k + 1 - sz)))
      (Nat.beq (Nat.land TDm A.1) TDm))
    (Nat.ble sz (k + 1))

/-- the filter; `A` is the pair of tables of `l`, built incrementally by the caller -/
def keepV (M : List ℕ) (S : List (ℕ × ℕ × ℕ)) (zw : ℕ) (k t : ℕ) (l : List (ℕ × ℕ × ℕ)) (A : ℕ × ℕ) : Bool :=
  keepF k t (lenL l) A (needC A.2) (clqMenu M S zw l)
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
def emit (M : List ℕ) (S : List (ℕ × ℕ × ℕ)) (zw : ℕ) (k t : ℕ) (l : List (ℕ × ℕ × ℕ)) (A : ℕ × ℕ)
    (acc : List (List ℕ)) : List (List ℕ) :=
  Bool.rec acc ((t :: wsOf l) :: acc) (keepV M S zw k t l A)

def sepT (X : ℕ) : Bool := Nat.beq (Nat.land TDm X) TDm
def emitS (b : Bool) (M : List ℕ) (S : List (ℕ × ℕ × ℕ)) (zw : ℕ) (k t : ℕ) (l : List (ℕ × ℕ × ℕ)) (A : ℕ × ℕ)
    (acc : List (List ℕ)) : List (List ℕ) :=
  Bool.rec acc (emit M S zw k t l A acc) b

/-- kids of the gate `c` on `a, d`, at fuel `k`; the separation test runs first on tables built from `r0` -/
def pairK (M : List ℕ) (k t : ℕ) (S : List (ℕ × ℕ × ℕ)) (a d : ℕ × ℕ × ℕ) (c : Bool) (acc : List (List ℕ)) :
    List (List ℕ) :=
  (fun z : ℕ × ℕ × ℕ => Bool.rec
    ((fun r0 : List (ℕ × ℕ × ℕ) => (fun A0 : ℕ × ℕ =>
       emitS (sepT (Nat.lor A0.1 (dM z))) M S z.1 k t (insE z r0)
         (Nat.lor A0.1 (dM z), Nat.land A0.2 (geM z))
       (emitS (sepT (Nat.lor (Nat.lor A0.1 (dM d)) (dM z))) M S z.1 k t (insE z (insE d r0))
         (Nat.lor (Nat.lor A0.1 (dM d)) (dM z), Nat.land (Nat.land A0.2 (geM d)) (geM z))
       (emitS (sepT (Nat.lor (Nat.lor A0.1 (dM a)) (dM z))) M S z.1 k t (insE z (insE a r0))
         (Nat.lor (Nat.lor A0.1 (dM a)) (dM z), Nat.land (Nat.land A0.2 (geM a)) (geM z))
       (emitS (sepT (Nat.lor (Nat.lor (Nat.lor A0.1 (dM d)) (dM a)) (dM z))) M S z.1 k t (insE z (insE a (insE d r0)))
         (Nat.lor (Nat.lor (Nat.lor A0.1 (dM d)) (dM a)) (dM z), Nat.land (Nat.land (Nat.land A0.2 (geM d)) (geM a)) (geM z))
         acc))))
      (tabs r0))
      (remW a.1 (remW d.1 S)))
    acc (orB (Nat.beq z.1 0) (orB (Nat.beq z.1 F64) (memW z.1 S)))) (eOp c a d)

def notK (M : List ℕ) (k t : ℕ) (S : List (ℕ × ℕ × ℕ)) (a : ℕ × ℕ × ℕ) (acc : List (List ℕ)) : List (List ℕ) :=
  (fun z : ℕ × ℕ × ℕ => Bool.rec
    ((fun r0 : List (ℕ × ℕ × ℕ) => (fun A0 : ℕ × ℕ =>
       emitS (sepT (Nat.lor A0.1 (dM z))) M S z.1 k (t - 1) (insE z r0)
         (Nat.lor A0.1 (dM z), Nat.land A0.2 (geM z))
       (emitS (sepT (Nat.lor (Nat.lor A0.1 (dM a)) (dM z))) M S z.1 k (t - 1) (insE z (insE a r0))
         (Nat.lor (Nat.lor A0.1 (dM a)) (dM z), Nat.land (Nat.land A0.2 (geM a)) (geM z)) acc))
      (tabs r0))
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
  unfold clqSub at h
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

theorem menuE_sound {l : List (ℕ × ℕ × ℕ)} (hl : ∀ e ∈ l, GoodE e) (hn : (l.map Prod.fst).Nodup)
    {S : List (ℕ × ℕ × ℕ)} {zw m : ℕ} : ∀ {M : List ℕ}, menuE M S zw l m = true →
    ∃ C β, clq evW (evW TT) (setOf l) C β ∧ m ≤ C.card + β.toNat
  | [], h => by cases h
  | e :: M, h => by
    change orB (clqSub l (pickE e S zw l) m) (menuE M S zw l m) = true at h
    rw [orB_eq, Bool.or_eq_true] at h
    rcases h with h | h
    · have hsub : (pickE e S zw l).Sublist l := filtL_sublist _ l
      exact clqSub_sound hl (fun _ hx => hsub.subset hx) (hn.sublist (hsub.map _)) h
    · exact menuE_sound hl hn h

theorem clqMenu_sound {l : List (ℕ × ℕ × ℕ)} (hl : ∀ e ∈ l, GoodE e) (hn : (l.map Prod.fst).Nodup)
    {S : List (ℕ × ℕ × ℕ)} {zw m : ℕ} : ∀ {M : List ℕ}, clqMenu M S zw l m = true →
    ∃ C β, clq evW (evW TT) (setOf l) C β ∧ m ≤ C.card + β.toNat
  | [], h => clqKill_sound hl hn h
  | e :: M, h => by
    change menuE (e :: M) S zw l m = true at h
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
    (hl : live2 TT k t (setOf l)) : keepV M S zw k t l (tabs l) = true := by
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

theorem emit_sup {M : List ℕ} {S : List (ℕ × ℕ × ℕ)} {zw : ℕ} {k t : ℕ} {l : List (ℕ × ℕ × ℕ)} {A : ℕ × ℕ} {acc : List (List ℕ)} {x : List ℕ} (h : x ∈ acc) :
    x ∈ emit M S zw k t l A acc := by
  unfold emit; cases keepV M S zw k t l A
  · exact h
  · exact List.mem_cons_of_mem _ h

theorem emit_mem {M : List ℕ} {S : List (ℕ × ℕ × ℕ)} {zw : ℕ} {k t : ℕ} {l : List (ℕ × ℕ × ℕ)} {A : ℕ × ℕ} (acc : List (List ℕ)) (h : keepV M S zw k t l A = true) :
    (t :: wsOf l) ∈ emit M S zw k t l A acc := by
  unfold emit; rw [h]; exact List.mem_cons_self

theorem emitS_sup {b : Bool} {M : List ℕ} {S : List (ℕ × ℕ × ℕ)} {zw : ℕ} {k t : ℕ} {l : List (ℕ × ℕ × ℕ)} {A : ℕ × ℕ} {acc : List (List ℕ)} {x : List ℕ} (h : x ∈ acc) :
    x ∈ emitS b M S zw k t l A acc := by
  unfold emitS; cases b
  · exact h
  · exact emit_sup h

theorem emitS_mem {b : Bool} {M : List ℕ} {S : List (ℕ × ℕ × ℕ)} {zw : ℕ} {k t : ℕ} {l : List (ℕ × ℕ × ℕ)} {A : ℕ × ℕ} {acc : List (List ℕ)} (hb : b = true)
    (h : keepV M S zw k t l A = true) : (t :: wsOf l) ∈ emitS b M S zw k t l A acc := by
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
    (hk : keepV M S (eOp c a d).1 k t (insE (eOp c a d) L) (tabs (insE (eOp c a d) L)) = true) : (t :: wsOf (insE (eOp c a d) L)) ∈ pairK M k t S a d c acc := by
  unfold pairK; beta_reduce
  rw [brecF _ _ hz]
  rcases hL with rfl | rfl | rfl | rfl
  · rw [tabs_insE hzg hr0] at hk
    rw [tabs1_insE hzg hr0] at hsep
    exact emitS_mem hsep hk
  · rw [tabs_insE hzg (good_insE hr0 hd), tabs1_insE hd hr0, tabs2_insE hd hr0] at hk
    rw [tabs1_insE hzg (good_insE hr0 hd), tabs1_insE hd hr0] at hsep
    exact emitS_sup (emitS_mem hsep hk)
  · rw [tabs_insE hzg (good_insE hr0 ha), tabs1_insE ha hr0, tabs2_insE ha hr0] at hk
    rw [tabs1_insE hzg (good_insE hr0 ha), tabs1_insE ha hr0] at hsep
    exact emitS_sup (emitS_sup (emitS_mem hsep hk))
  · rw [tabs_insE hzg (good_insE (good_insE hr0 hd) ha), tabs1_insE ha (good_insE hr0 hd), tabs2_insE ha (good_insE hr0 hd),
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
    (hk : keepV M S (eNot a).1 k t (insE (eNot a) L) (tabs (insE (eNot a) L)) = true) :
    (t :: wsOf (insE (eNot a) L)) ∈ notK M k (t + 1) S a acc := by
  unfold notK; beta_reduce
  rw [brecF _ _ hz, Nat.add_sub_cancel]
  rcases hL with rfl | rfl
  · rw [tabs_insE hzg hr0] at hk
    rw [tabs1_insE hzg hr0] at hsep
    exact emitS_mem hsep hk
  · rw [tabs_insE hzg (good_insE hr0 ha), tabs1_insE ha hr0, tabs2_insE ha hr0] at hk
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
    have hk : ∀ M, keepV M S (eOp c x y).1 k t (insE (eOp c x y) L) (tabs (insE (eOp c x y) L)) = true :=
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
    have hk : ∀ M, keepV M S (eNot x).1 k t' (insE (eNot x) L) (tabs (insE (eNot x) L)) = true :=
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
def subWB : ℕ → List (List ℕ) → List (List ℕ × List (List ℕ)) → Bool :=
  Nat.rec (motive := fun _ => List (List ℕ) → List (List ℕ × List (List ℕ)) → Bool)
    (fun xs _ => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) xs)
    (fun _ ih xs B => List.rec (motive := fun _ => Bool) true
      (fun x xs' _ => List.rec (motive := fun _ => Bool) false
        (fun b B' _ => Bool.rec
            (List.rec (motive := fun _ => Bool) (ih (x :: xs') B')
              (fun y ys' _ => Bool.rec (Bool.rec false (ih (x :: xs') ((b.1, ys') :: B')) (lexLt y x))
                (ih xs' ((b.1, y :: ys') :: B')) (eqL x y)) b.2)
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
        obtain ⟨mx, c⟩ := b
        change Bool.rec (motive := fun _ => Bool)
            (List.rec (motive := fun _ => Bool) (subWB n (x0 :: xs') B')
              (fun y ys' _ => Bool.rec (motive := fun _ => Bool)
                (Bool.rec (motive := fun _ => Bool) false (subWB n (x0 :: xs') ((mx, ys') :: B')) (lexLt y x0))
                (subWB n xs' ((mx, y :: ys') :: B')) (eqL x0 y)) c)
            (subWB n (x0 :: xs') B') (lexLt mx x0) = true at h
        change x ∈ c ++ flatB B'
        cases hm : lexLt mx x0
        · rw [hm] at h
          cases c with
          | nil => exact List.mem_append_right _ (ih _ _ h x hx)
          | cons y ys' =>
            change Bool.rec (motive := fun _ => Bool)
                (Bool.rec (motive := fun _ => Bool) false (subWB n (x0 :: xs') ((mx, ys') :: B')) (lexLt y x0))
                (subWB n xs' ((mx, y :: ys') :: B')) (eqL x0 y) = true at h
            cases he : eqL x0 y
            · rw [he] at h
              cases hl : lexLt y x0
              · rw [hl] at h; cases h
              · rw [hl] at h
                have h2 : x ∈ ys' ++ flatB B' := ih _ _ h x hx
                rcases List.mem_append.mp h2 with h1 | h1
                · exact List.mem_append_left _ (List.mem_cons_of_mem _ h1)
                · exact List.mem_append_right _ h1
            · rw [he] at h
              rcases List.mem_cons.mp hx with rfl | hx'
              · rw [eqL_eq _ _ he]; exact List.mem_append_left _ List.mem_cons_self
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

def DWN : ℕ := 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffcc00ffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff00cc00ffffffffff000000fffffffffcfcfcfcfffffffffcf0fcf0fffffffffafafafafffffffffafaaaaafffffffffafa0000fffffffff8f08800fffffffff0f0f0f0fffffffff0f0a0a0fffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffeeaaeeaaffffffffccccccccffffffffcccccc00ffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffc0c00000ffffffffc000c000ffffffffc0000000ffffffffaaaaaaaaffffffffaaaaaa00ffffffffaaaaa0a0ffffffffaaaa8888ffffffffaaaa8800ffffffffaaaa0000ffffffffaaa0aaa0ffffffffaa88aa88ffffffffaa00aa00ffffffffaa008800ffffffffaa000000ffffffffa8a8a8a8ffffffffa8a0a8a0ffffffffa0a0a0a0ffffffffa0a00000ffffffffa000a000ffffffff88888888ffffffff88888800ffffffff88880000ffffffff88008800ffffffff88000000ffffffff80808080ffffffff80008000ffffffff00000000fffffff0fffffff0ffffffccffffffccffffffaaffffffaaffffffa0ffffffa0ffffff00ffffff00ffffff00ffffcc00ffffff00ffffaa00ffffff00ffff0000ffffff00fff0ff00ffffff00ffccff00ffffff00ffaaff00ffffff00ff00ff00ffffff00cccccc00ffffff00aaaaaa00ffffff0000000000fffffcfcfffffcfcfffffcf0fffffcf0fffffc00fffffc00fffffafafffffafafffffa00fffffa00fffff8f0fffff8f0fffff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000ffffeeeeffffeeeeffffeeaaffffeeaaffffeeaaffffaaaaffffeeaaeeaaeeaaffffeeaacc00cc00ffffeeaa00000000ffffee00ffffee00ffffececffffececffffeca0ffffeca0ffffec00ffffec00ffffeaaaffffeaaaffffccccffffccccffffccccffffcc00ffffccccffff8888ffffccccffff0000ffffccccffccccccffffccccff00cc00ffffccccfcfcccccffffcccceeeeccccffffccccccccccccffffccccaaaa8888ffffcccc00000000ffffccc0ffffccc0ffffcc88ffffcc88ffffcc80ffffcc80ffffcc00ffffcc00ffffcc00ffff8800ffffcc00ffff0000ffffcc00ff00cc00ffffcc00fcf0cc00ffffcc00eeaacc00ffffcc00cccccc00ffffcc00cc00cc00ffffcc00aaaa8800ffffcc0000000000ffffc8c8ffffc8c8ffffc800ffffc800ffffc0c0ffffc0c0ffffc000ffffc000ffffaaaaffffaaaaffffaaaaffffaa00ffffaaaaffffa0a0ffffaaaaffff8888ffffaaaaffff8800ffffaaaaffff0000ffffaaaaffaaaaaaffffaaaaff00aa00ffffaaaafafaaaaaffffaaaaf0f0a0a0ffffaaaaeeeeaaaaffffaaaaeeaaaaaaffffaaaacccc8888ffffaaaacc008800ffffaaaaaaaaaaaaffffaaaa00000000ffffaaa0ffffaaa0ffffaa88ffffaa88ffffaa00ffffaa00ffffaa00ffff0000ffffaa00aa00aa00ffffaa0000000000ffffa8a8ffffa8a8ffffa8a0ffffa8a0ffffa8a0a8a0a8a0ffffa0a0ffffa0a0ffff8888ffff8888ffff8888ffff0000ffff888888888888ffff888800000000ffff8800ffff8800ffff8800ffff0000ffff8800aaaa8800ffff880088008800ffff880000000000ffff0000ffff0000ffff0000fff00000ffff0000ffaa0000ffff0000ff000000ffff0000fcfc0000ffff0000fcf00000ffff0000fafa0000ffff0000f0f00000ffff0000eeee0000ffff0000eeaa0000ffff0000cccc0000ffff0000cc000000ffff0000aaaa0000ffff000000000000fffcfffcfffcfffcfffcff00fffcff00fffcccccfffcccccfffc0000fffc0000fffafffafffafffafffaff00fffaff00fffaaaaafffaaaaafffa0000fffa0000fff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ffa0fff0ffa0fff0ff00fff0ff00fff0ff00ff00ff00fff0fcf0fff0fcf0fff0f0f0fff0f0f0fff0ccc0fff0ccc0fff0cc00fff0cc00fff0aaa0fff0aaa0fff0a8a0fff0a8a0fff00000fff00000ffeeffeeffeeffeeffeeff00ffeeff00ffeeccccffeeccccffeeaaaaffeeaaaaffee0000ffee0000ffccffccffccffccffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffccccccccccccccffcccc00ffcccc00ffccaa88ffccaa88ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaffa0ffaaffa0ffaaff00ffaaff00ffaaff00ff00ff00ffaaeeaaffaaeeaaffaacc88ffaacc88ffaacc00ffaacc00ffaaaaaaffaaaaaaffaaaaaaff000000ffaaaaaaaaaaaaaaffaaaaaa00000000ffaa0000ffaa0000ffaa0000aaaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ffa0ff00ffa0ff00ffa0eca0ffa0eca0ffa0cc80ffa0cc80ffa0a8a0ffa0a8a0ffa00000ffa00000ff88ff88ff88ff88ff88ff00ff88ff00ff888888ff888888ff80ff80ff80ff80ff00ff00ff00ff00ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00fc00fc00ff00ff00fa00fa00ff00ff00f000f000ff00ff00ee00ee00ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0088008800ff00ff0000000000ff00fc00ff00fc00ff00fa00ff00fa00ff00f000ff00f000ff00ee00ff00ee00ff00ec00ff00ec00ff00cc00ff00cc00ff00cc00ff008800ff00cc00fc00cc00ff00cc00ee00cc00ff00cc00cc00cc00ff00cc00aa008800ff00cc0000000000ff00c800ff00c800ff00aa00ff00aa00ff00aa00ff000000ff00aa00aa00aa00ff00aa0000000000ff008800ff008800ff000000ff000000ff00000000000000fefefefefefefefefefeccccfefeccccfefeaaaafefeaaaafefe0000fefe0000fefafefafefafefafefaeeaafefaeeaafefacc00fefacc00fefaaaaafefaaaaafefa0000fefa0000fe00fe00fe00fe00fe00cc00fe00cc00fcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcfcf0fcfcfcf0fcfcfc00fcfcfc00fcfcf0f0fcfcf0f0fcfcececfcfcececfcfcccccfcfcccccfcfcccccccccccccfcfccc00fcfccc00fcfca8a8fcfca8a8fcfca8a0fcfca8a0fcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0fcf0cc00cc00fcf0fcf000000000fcf0f8f0fcf0f8f0fcf0f0f0fcf0f0f0fcf0eca0fcf0eca0fcf0cc00fcf0cc00fcf0cc00cc00cc00fcf0a8a0fcf0a8a0fcf0a8a0a8a0a8a0fcf00000fcf00000fcccfcccfcccfcccfcccccccfcccccccfca0a8a0fca0a8a0fc00fc00fc00fc00fc00fc00cc00cc00fc00ec00fc00ec00fc00cc00fc00cc00fc00cc00cc00cc00fafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafafa00fafafa00fafaf8f0fafaf8f0fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafac8c8fafac8c8fafac800fafac800fafaaaaafafaaaaafafaaaaaf0f00000fafaaaaaaaaaaaaafafaaaaa00000000fafa8800fafa8800fafa0000fafa0000fafa0000aaaa0000faf0faf0faf0faf0faf0f8f0faf0f8f0faf0f0f0faf0f0f0faf0aa00faf0aa00faf08800faf08800faf00000faf00000faaafaaafaaafaaafaaaaaaafaaaaaaafaaa0000faaa0000fa00fa00fa00fa00fa00fa00aa00aa00fa00c800fa00c800fa00aa00fa00aa00f8f8f8f8f8f8f8f8f8f8f8f0f8f8f8f0f8f8f0f0f8f8f0f0f8f88888f8f88888f8f88800f8f88800f8f80000f8f80000f8f0f8f0f8f0f8f0f8f0f8f0f0f0f0f0f8f0f0f0f8f0f0f0f8f0a8a0f8f0a8a0f8f08800f8f08800f8f0880088008800f8f00000f8f00000f800f800f800f800f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0e0e0e0e0f0f0f0f0e0a0e0a0f0f0f0f0c0c0c0c0f0f0f0f0c000c000f0f0f0f0a0a0a0a0f0f0f0f000000000f0f0f000f0f0f000f0f0e0a0f0f0e0a0f0f0c0c0f0f0c0c0f0f0c000f0f0c000f0f0a0a0f0f0a0a0f0f08000f0f08000f0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f000f000f000f000f000f00000000000f000c000f000c000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeaaeeeeeeaaeeeeee00eeeeee00eeeeececeeeeececeeeecccceeeecccceeeecccccccccccceeeecc00eeeecc00eeeeaaaaeeeeaaaaeeeeaaaacccc0000eeeeaaaaaaaaaaaaeeeeaaaa00000000eeee0000eeee0000eeee0000aaaa0000eecceecceecceecceecccccceecccccceeccaa00eeccaa00eeaaeeaaeeaaeeaaeeaaeeaacc00cc00eeaaeeaaaaaaaaaaeeaaeeaa00000000eeaaeca0eeaaeca0eeaacc00eeaacc00eeaacc00cc00cc00eeaaaaaaeeaaaaaaeeaaaaaacc000000eeaaaaaaaaaaaaaaeeaaaaaa00000000eeaa0000eeaa0000eeaa0000aaaa0000ee00ee00ee00ee00ee00ee00cc00cc00ee00ee00aa00aa00ee00ec00ee00ec00ee00cc00ee00cc00ee00cc00cc00cc00ee00aa00ee00aa00ececececececececececececccccccccecececa0ecececa0ececec00ececec00ececccccececccccececa8a0ececa8a0ecec0000ecec0000ece0a8a0ece0a8a0eccceccceccceccceca0eca0eca0eca0eca0eca0cc00cc00eca0cc00eca0cc00eca0a8a0eca0a8a0eca00000eca00000ec00ec00ec00ec00ec00ec00cc00cc00ec00cc00ec00cc00eaeaeaeaeaeaeaeaeaeaaaaaeaeaaaaaeaea0000eaea0000eaaaeaaaeaaaeaaaeaaaaaaaeaaaaaaaeaaa0000eaaa0000ea00ea00ea00ea00e0e0e0e0e0e0e0e0e0a0e0a0e0a0e0a0cccccccccccccccccccccccccccccc00cccccccccccc8888cccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0cccccccc88888888cccccccc88008800cccccccc00000000ccccccc0ccccccc0cccccc88cccccc88cccccc80cccccc80cccccc00cccccc00cccccc00cccc8800cccccc00ccc0cc00cccccc00cc88cc00cccccc00cc00cc00cccccc0088888800cccccc0000000000ccccc8c8ccccc8c8ccccc800ccccc800ccccc0c0ccccc0c0cccc8888cccc8888cccc8888cccc0000cccc888888888888cccc888800000000cccc8800cccc8800cccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc8cc00ccc8cc00ccc0ccc0ccc0ccc0ccc0ccc0cc00cc00ccc0cc80ccc0cc80ccc0cc00ccc0cc00ccc0cc00cc00cc00cc88cc88cc88cc88cc88cc88cc00cc00cc88cc8888888888cc88cc80cc88cc80cc88cc00cc88cc00cc88cc00cc00cc00cc888888cc888888cc80cc80cc80cc80cc80cc80cc00cc00cc80cc00cc80cc00cc00cc00cc00cc00cc00cc00cc008800cc00cc00cc000000cc00cc00c800c800cc00cc00c000c000cc00cc0088008800cc00cc0000000000cc00c800cc00c800cc00c000cc00c000cc008800cc008800cc008800cc000000cc00880088008800cc00880000000000cc000000cc000000cc00000000000000c8c8c8c8c8c8c8c8c8c8c8c888888888c8c8c800c8c8c800c8c88888c8c88888c8c0c8c0c8c0c8c0c888c888c888c888c800c800c800c800c800c80088008800c8008800c8008800c0c0c0c0c0c0c0c0c0c0c0c000000000c0c0c000c0c0c000c0c00000c0c00000c000c000c000c000c000c00000000000c0000000c0000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa8800aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa008800aaaaaaaaaa000000aaaaaaaaa8a8a8a8aaaaaaaaa8a0a8a0aaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaaa000a000aaaaaaaa88888888aaaaaaaa88888800aaaaaaaa88880000aaaaaaaa88008800aaaaaaaa88000000aaaaaaaa80808080aaaaaaaa80008000aaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaaa00aa00aa00aaaaaa0000000000aaaaa8a8aaaaa8a8aaaaa8a0aaaaa8a0aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa8888aaaa0000aaaa888888888888aaaa888800000000aaaa8800aaaa8800aaaa8800aaaa0000aaaa880088008800aaaa880000000000aaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aaa0aaa0a0a0a0a0aaa0aaa000000000aaa0aa00aaa0aa00aaa0a8a0aaa0a8a0aa88aa88aa88aa88aa88aa88aa00aa00aa88aa8888888888aa88aa8800000000aa88aa00aa88aa00aa888888aa888888aa80aa80aa80aa80aa00aa00aa00aa00aa00aa00aa000000aa00aa00a000a000aa00aa0088008800aa00aa0000000000aa008800aa008800aa00880088008800aa00880000000000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a8a8a8a888888888a8a8a8a800000000a8a8a8a0a8a8a8a0a8a88888a8a88888a8a0a8a0a8a0a8a0a8a0a8a0a0a0a0a0a8a0a8a088008800a8a0a8a000000000a8a08800a8a08800a8a00000a8a00000a888a888a888a888a800a800a800a800a8008800a8008800a0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a0008888888888888888888888888888000088888888880088008888888880808080888888880000000088888800888888008888880088008800888888000000000088880000888800008880888088808880888088008880880088008800880088008800880088000000880088008000800088008800000000008800000088000000808080808080808080008000800080001155115555555555000033ff555577ff

def el (i : ℕ) : ℕ := Nat.mod (Nat.shiftRight DWN (Nat.mul 64 i)) 0x10000000000000000

def decK (q : List ℕ) : List ℕ := List.rec (motive := fun _ => List ℕ) [] (fun t ws _ => t :: ws.map el) q

def INP : List ℕ := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def f (x : Fin 6 → Bool) : Bool := (5787328863534448117 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

theorem hX_len : X64.length = 64 := by simp [X64, rows64]
theorem hX_wlen : ∀ w ∈ X64, w.length = 6 := by simp [X64, oneRow]
theorem hINP_nd : INP.Nodup := by decide +kernel
theorem hINP_lt : ∀ w ∈ INP, w < 2 ^ 64 := by decide +kernel
theorem hINP_cov : (List.range 6).all (fun i => INP.contains (beh X64 i)) = true := by decide +kernel
theorem hGOAL_eq : enc (rows64.map f) = TT := by decide +kernel

def ROOTS : List (List ℕ) := (INP.sublists.filter (fun l => keepV [] [] 0 12 2 (mkL l) (tabs (mkL l)))).map (fun l => 2 :: l)

def Q11_0 : List (List ℕ) := [[2,19,104,184,274,395,476,577], [2,23,104,184,274,395,476,577], [2,47,104,184,274,395,476,577], [2,63,104,184,274,395,476,577], [2,81,104,184,274,395,476,577], [2,104,111,184,274,395,476,577], [2,104,135,184,274,395,476,577], [2,104,135,184,274,476,577], [2,104,135,274,395,476,577], [2,104,135,274,476,577], [2,104,154,184,274,395,476,577], [2,104,173,184,274,395,476,577], [2,104,184,249,274,395,476,577], [2,104,184,253,274,395,476,577], [2,104,184,257,274,395,476,577], [2,104,184,264,274,395,476,577], [2,104,184,274,318,395,476,577], [2,104,184,274,352,395,476,577], [2,104,184,274,365,395,476,577], [2,104,184,274,384,395,476,577], [2,104,184,274,395,422,476,577], [2,104,184,274,395,435,476,577], [2,104,184,274,395,454,476,577], [2,104,184,274,395,463,476,577], [2,104,184,274,395,476,511,577], [2,104,184,274,395,476,539,577], [2,104,184,274,395,476,555,577], [2,104,184,274,395,476,572,577], [2,104,184,274,395,476,577,600], [2,104,184,274,395,476,577,609]]

def C11_0 : List (List ℕ) := Q11_0.map decK

def M11_0 : List (List ℕ) := [[0], [68, 36], [0], [36, 12], [0], [66, 34], [66], [0], [0], [0], [10, 34], [66, 34], [66, 34], [66, 6], [34, 6], [66, 34], [66], [66, 34], [34, 6], [66, 6], [66, 6], [66, 18], [66, 6], [18, 6], [0], [34, 18], [34, 18], [34, 6], [34, 18], [34, 18]]

def Q11_1 : List (List ℕ) := [[2,104,184,274,395,476,577,616], [2,104,184,274,395,476,577,625], [2,104,184,274,395,476,577,629], [2,104,184,274,395,476,600], [2,104,184,274,476,572,577], [2,104,274,395,476,539,577]]

def C11_1 : List (List ℕ) := Q11_1.map decK

def M11_1 : List (List ℕ) := [[34, 18], [34, 18], [34, 18], [0], [0], [0]]

def W11 : List (List ℕ × List (List ℕ)) := [(decK [2,104,184,274,395,476,577,609], C11_0), (decK [2,104,274,395,476,539,577], C11_1)]

def Q10_0 : List (List ℕ) := [[2,3,19,104,184,274,395,476,577], [2,3,104,184,274,395,476,577], [2,8,19,104,184,274,395,476,577], [2,8,47,104,184,274,395,476,577], [2,8,104,135,184,274,395,476,577], [2,8,104,135,184,274,476,577], [2,8,104,135,274,395,476,577], [2,8,104,135,274,476,577], [2,8,104,184,274,395,476,577], [2,11,19,104,184,274,395,476,577], [2,11,104,184,274,395,476,577], [2,15,19,104,184,274,395,476,577], [2,15,81,104,184,274,395,476,577], [2,15,104,173,184,274,395,476,577], [2,15,104,184,274,395,476,577], [2,19,23,104,184,274,395,476,577], [2,19,47,104,184,274,395,476,577], [2,19,63,104,184,274,395,476,577], [2,19,81,104,184,274,395,476,577], [2,19,104,111,184,274,395,476,577], [2,19,104,111,274,395,476,577], [2,19,104,135,184,274,395,476,577], [2,19,104,135,184,274,476,577], [2,19,104,135,274,395,476,577], [2,19,104,135,274,476,577], [2,19,104,154,184,274,395,476,577], [2,19,104,173,184,274,395,476,577], [2,19,104,173,274,395,476,577], [2,19,104,184,249,274,395,476,577], [2,19,104,184,253,274,395,476,577]]

def C10_0 : List (List ℕ) := Q10_0.map decK

def M10_0 : List (List ℕ) := [[136, 64], [68, 36], [136, 40], [136, 40], [132, 36, 192], [68, 36, 72], [68, 20, 72], [0], [84], [129, 72], [68, 36], [136, 64], [136, 64], [144, 64], [84, 32], [136, 64], [136, 40], [72, 1, 128], [136, 64], [132, 64, 144], [68, 40, 72], [132, 36, 144], [68, 8, 66], [68, 20, 72], [42], [68, 36], [132, 66], [68, 34], [132, 66], [132, 36]]

def Q10_1 : List (List ℕ) := [[2,19,104,184,257,274,395,476,577], [2,19,104,184,264,274,395,476,577], [2,19,104,184,274,288,395,476,577], [2,19,104,184,274,318,395,476,577], [2,19,104,184,274,352,395,476,577], [2,19,104,184,274,365,395,476,577], [2,19,104,184,274,384,395,476,577], [2,19,104,184,274,395,399,476,577], [2,19,104,184,274,395,422,476,577], [2,19,104,184,274,395,435,476,577], [2,19,104,184,274,395,454,476,577], [2,19,104,184,274,395,463,476,577], [2,19,104,184,274,395,476,485,577], [2,19,104,184,274,395,476,511,577], [2,19,104,184,274,395,476,539,577], [2,19,104,184,274,395,476,555,577], [2,19,104,184,274,395,476,572,577], [2,19,104,184,274,395,476,577,584], [2,19,104,184,274,395,476,577,600], [2,19,104,184,274,395,476,577,609], [2,19,104,184,274,395,476,577,616], [2,19,104,184,274,395,476,577,625], [2,19,104,184,274,395,476,577,629], [2,19,104,184,274,395,476,584], [2,19,104,184,274,395,476,600], [2,19,104,184,274,476,572,577], [2,19,104,249,274,395,476,577], [2,19,104,274,395,476,539,577], [2,20,47,104,184,274,395,476,577], [2,20,104,184,274,395,476,577]]

def C10_1 : List (List ℕ) := Q10_1.map decK

def M10_1 : List (List ℕ) := [[68, 1, 128], [132, 64], [132, 65], [132, 64], [132, 64], [68, 148], [132, 20], [132, 20], [132, 20], [132, 32], [132, 20], [148, 36], [36, 20], [32, 1, 68, 8, 20], [68, 32], [68, 36], [84], [68, 32], [68, 32], [68, 32], [68, 32], [68, 32], [68, 32], [68, 32], [68, 34], [36, 64], [68, 32, 5], [44, 16], [136, 16], [68, 36]]

def Q10_2 : List (List ℕ) := [[2,21,104,184,274,395,476,577], [2,22,81,104,184,274,395,476,577], [2,22,104,184,274,395,476,577], [2,23,47,104,184,274,395,476,577], [2,23,81,104,184,274,395,476,577], [2,23,104,135,184,274,476,577], [2,23,104,135,274,395,476,577], [2,23,104,135,274,476,577], [2,23,104,184,264,395,476,577], [2,23,104,184,274,318,395,476,577], [2,23,104,184,274,395,476,511,577], [2,23,104,184,274,395,476,577,600], [2,23,104,184,274,395,476,587], [2,23,104,184,274,395,476,600], [2,23,104,184,274,406,476,577], [2,23,104,184,274,476,572,577], [2,23,104,184,318,395,476,577], [2,23,104,210,274,395,476,577], [2,23,104,274,395,476,539,577], [2,23,184,274,318,395,476,577], [2,38,104,184,274,352,395,476,577], [2,38,104,184,274,395,476,577], [2,39,47,104,184,274,395,476,577], [2,39,104,184,274,395,476,577], [2,43,47,104,184,274,395,476,577], [2,43,81,104,184,274,395,476,577], [2,43,104,184,274,384,395,476,577], [2,43,104,184,274,395,476,577], [2,47,63,104,184,274,395,476,577], [2,47,81,104,184,274,395,476,577]]

def C10_2 : List (List ℕ) := Q10_2.map decK

def M10_2 : List (List ℕ) := [[68, 36], [136, 64], [68, 36], [136, 16], [136, 64], [68, 12, 65], [68, 12, 65], [36, 12], [68, 33, 36], [132, 80, 68], [96, 1, 8], [68, 36, 5], [68, 33, 36], [68, 48], [68, 36, 65], [36, 65, 68], [68, 36], [68, 36, 65], [36, 65, 68], [72, 48], [132, 66], [68, 36, 66], [129, 24], [68, 36], [136, 16], [136, 64], [192, 8], [84, 32], [24, 1, 128], [136, 16]]

def Q10_3 : List (List ℕ) := [[2,47,104,111,184,274,395,476,577], [2,47,104,135,184,274,395,476,577], [2,47,104,135,184,274,476,577], [2,47,104,135,274,395,476,577], [2,47,104,135,274,476,577], [2,47,104,154,184,274,395,476,577], [2,47,104,173,184,274,395,476,577], [2,47,104,184,233,274,395,476,577], [2,47,104,184,249,274,395,476,577], [2,47,104,184,253,274,395,476,577], [2,47,104,184,253,274,476,577], [2,47,104,184,257,274,395,476,577], [2,47,104,184,264,274,395,476,577], [2,47,104,184,274,301,395,476,577], [2,47,104,184,274,318,395,476,577], [2,47,104,184,274,352,395,476,577], [2,47,104,184,274,365,395,476,577], [2,47,104,184,274,384,395,476,577], [2,47,104,184,274,384,476,577], [2,47,104,184,274,395,422,476,577], [2,47,104,184,274,395,435,476,577], [2,47,104,184,274,395,454,476,577], [2,47,104,184,274,395,463,476,577], [2,47,104,184,274,395,476,493,577], [2,47,104,184,274,395,476,511,577], [2,47,104,184,274,395,476,539,577], [2,47,104,184,274,395,476,555,577], [2,47,104,184,274,395,476,572,577], [2,47,104,184,274,395,476,577,592], [2,47,104,184,274,395,476,577,600]]

def C10_3 : List (List ℕ) := Q10_3.map decK

def M10_3 : List (List ℕ) := [[132, 36], [132, 36, 192], [68, 36, 72], [68, 8, 66], [42], [20, 164], [132, 36], [132, 36], [132, 36], [132, 8, 192], [68, 24, 80], [12, 1, 128], [132, 8], [132, 9], [132, 8], [132, 20], [12, 20], [132, 10], [68, 10], [132, 10], [132, 8], [132, 8], [148, 12], [12, 20], [8, 1, 68, 32, 20], [84], [68, 12], [68, 8], [68, 8], [68, 8]]

def Q10_4 : List (List ℕ) := [[2,47,104,184,274,395,476,577,609], [2,47,104,184,274,395,476,577,616], [2,47,104,184,274,395,476,577,625], [2,47,104,184,274,395,476,577,629], [2,47,104,184,274,395,476,592], [2,47,104,184,274,395,476,600], [2,47,104,184,274,422,476,577], [2,47,104,184,274,476,572,577], [2,47,104,274,395,476,539,577], [2,54,104,184,274,395,435,476,577], [2,54,104,184,274,395,476,577], [2,60,104,184,274,395,454,476,577], [2,60,104,184,274,395,476,577], [2,62,81,104,184,274,395,476,577], [2,62,104,184,274,395,476,577], [2,63,81,104,184,274,395,476,577], [2,63,104,135,184,274,395,476,577], [2,63,104,135,184,274,476,577], [2,63,104,135,274,395,476,577], [2,63,104,135,274,476,577], [2,63,104,154,184,274,395,577], [2,63,104,184,257,274,395,577], [2,63,104,184,274,318,395,476,577], [2,63,104,184,274,365,395,577], [2,63,104,184,274,395,463,577], [2,63,104,184,274,395,476,511,577], [2,63,104,184,274,395,476,577,600], [2,63,104,184,274,395,476,595], [2,63,104,184,274,395,476,600], [2,63,104,184,274,395,511,577]]

def C10_4 : List (List ℕ) := Q10_4.map decK

def M10_4 : List (List ℕ) := [[68, 8], [68, 8], [68, 8], [68, 8], [68, 8], [68, 10], [68, 8, 5], [52, 8], [36, 64], [132, 32], [68, 32], [132, 10], [68, 12, 66], [129, 72], [68, 32], [65, 24], [132, 12, 68], [12, 5, 9, 68], [12, 5, 9, 68], [12], [68, 5, 17], [68, 5, 9], [68, 5, 132, 40], [12, 5, 65], [36, 5, 9], [33, 12, 36], [36, 9, 5], [36, 5, 9, 68], [36, 12], [36, 5, 9, 12]]

def Q10_5 : List (List ℕ) := [[2,63,104,184,274,417,476,577], [2,63,104,184,274,476,572,577], [2,63,104,184,312,395,476,577], [2,63,104,242,274,395,476,577], [2,63,104,274,395,476,539,577], [2,63,184,274,395,476,511,577], [2,71,104,184,274,395,476,539,577], [2,71,104,184,274,395,476,577], [2,71,104,274,395,476,539,577], [2,72,104,184,274,395,476,577], [2,78,104,184,274,395,476,572,577], [2,78,104,184,274,395,476,577], [2,78,104,184,274,476,572,577], [2,81,104,111,184,274,395,476,577], [2,81,104,135,184,274,395,476,577], [2,81,104,135,184,274,476,577], [2,81,104,135,274,395,476,577], [2,81,104,135,274,476,577], [2,81,104,154,184,274,395,476,577], [2,81,104,173,184,274,395,476,577], [2,81,104,184,248,274,395,476,577], [2,81,104,184,249,274,395,476,577], [2,81,104,184,253,274,395,476,577], [2,81,104,184,257,274,395,476,577], [2,81,104,184,264,274,395,476,577], [2,81,104,184,274,317,395,476,577], [2,81,104,184,274,318,395,476,577], [2,81,104,184,274,352,395,476,577], [2,81,104,184,274,365,395,476,577], [2,81,104,184,274,384,395,476,577]]

def C10_5 : List (List ℕ) := Q10_5.map decK

def M10_5 : List (List ℕ) := [[36, 5, 9], [68, 9, 5, 12], [36, 5, 9, 68], [12, 5, 33], [68, 17, 5, 20], [80, 65, 32], [68, 34], [68, 36, 66], [36, 20, 34], [36, 5, 9, 68], [68, 10], [68, 12, 66], [36, 12, 34], [132, 64], [132, 8, 64, 36], [68, 136], [68, 136], [0], [20, 1], [132, 320], [132, 64], [128, 64], [132, 8], [65, 164], [132, 64, 384], [132, 64], [128, 64], [132, 64], [68, 1], [132, 264]]

def Q10_6 : List (List ℕ) := [[2,81,104,184,274,395,421,476,577], [2,81,104,184,274,395,422,476,577], [2,81,104,184,274,395,435,476,577], [2,81,104,184,274,395,454,476,577], [2,81,104,184,274,395,463,476,577], [2,81,104,184,274,395,476,506,577], [2,81,104,184,274,395,476,511,577], [2,81,104,184,274,395,476,539,577], [2,81,104,184,274,395,476,555,577], [2,81,104,184,274,395,476,572,577], [2,81,104,184,274,395,476,577,600], [2,81,104,184,274,395,476,577,609], [2,81,104,184,274,395,476,577,616], [2,81,104,184,274,395,476,577,625], [2,81,104,184,274,395,476,577,629], [2,81,104,184,274,395,476,600], [2,81,104,184,274,476,572,577], [2,81,104,274,395,476,539,577], [2,81,184,274,395,476,577,600], [2,88,104,184,274,395,476,577], [2,88,104,184,274,395,476,577,609], [2,91,104,184,274,395,476,577], [2,91,104,184,274,395,476,577,616], [2,96,104,184,274,395,476,577], [2,96,104,184,274,395,476,577,625], [2,99,104,184,274,395,476,577], [2,99,104,184,274,395,476,577,629], [2,104,107,135,184,274,476,577], [2,104,107,135,274,395,476,577], [2,104,107,135,274,476,577]]

def C10_6 : List (List ℕ) := Q10_6.map decK

def M10_6 : List (List ℕ) := [[132, 8], [128, 8], [132, 32], [132, 8], [36, 1, 128, 276], [36, 1, 8], [32, 8, 1], [84, 1], [68, 36], [84, 1], [65, 32], [64, 32], [64, 32], [64, 32], [68, 32], [68, 36], [36, 192], [36, 192], [96, 80], [68, 34], [68, 34], [68, 34, 66], [66, 36], [68, 34], [68, 34], [96, 68, 66, 36], [96, 68, 66], [66, 10], [66, 10], [34]]

def Q10_7 : List (List ℕ) := [[2,104,107,184,274,395,476,577], [2,104,108,184,274,395,476,577], [2,104,110,184,274,395,476,577], [2,104,111,135,184,274,476,577], [2,104,111,135,274,395,476,577], [2,104,111,135,274,476,577], [2,104,111,184,274,395,476,511,577], [2,104,111,184,274,395,476,600], [2,104,111,184,274,476,572,577], [2,104,111,274,352,395,476,577], [2,104,111,274,395,476,539,577], [2,104,120,184,274,395,476,577], [2,104,120,274,318,395,476,577], [2,104,120,274,395,476,577], [2,104,122,135,184,274,395,476,577], [2,104,122,135,184,274,476,577], [2,104,122,135,274,395,476,577], [2,104,122,135,274,476,577], [2,104,122,184,274,395,476,577], [2,104,129,135,184,274,476,577], [2,104,129,135,274,395,476,577], [2,104,129,135,274,476,577], [2,104,129,184,274,395,476,577], [2,104,135,154,184,274,395,476,577], [2,104,135,154,184,274,476,577], [2,104,135,154,274,395,476,577], [2,104,135,154,274,476,577], [2,104,135,173,184,274,476,577], [2,104,135,173,274,395,476,577], [2,104,135,173,274,476,577]]

def C10_7 : List (List ℕ) := Q10_7.map decK

def M10_7 : List (List ℕ) := [[66, 34], [10, 3, 32], [66, 34], [66, 10], [66, 10], [34, 10], [34, 1, 8, 66, 18], [66, 34], [34, 66], [66, 34], [34, 16], [66, 34, 6], [66, 40, 3, 6], [34, 6], [34, 66, 10], [10, 3, 34], [10, 3, 18], [10], [34, 3, 8], [66, 10], [66, 10], [34], [66, 34], [34, 130, 18, 6], [6, 19, 66, 34, 10], [6, 3, 66, 18], [6], [66, 6], [66, 6], [34, 6]]

def Q10_8 : List (List ℕ) := [[2,104,135,184,230,274,476,577], [2,104,135,184,249,274,476,577], [2,104,135,184,253,274,476,577], [2,104,135,184,257,274,395,476,577], [2,104,135,184,257,274,476,577], [2,104,135,184,264,274,476,577], [2,104,135,184,274,318,476,577], [2,104,135,184,274,338,476,577], [2,104,135,184,274,352,476,577], [2,104,135,184,274,365,395,476,577], [2,104,135,184,274,365,476,577], [2,104,135,184,274,384,476,577], [2,104,135,184,274,395,463,476,577], [2,104,135,184,274,395,476,511,577], [2,104,135,184,274,395,476,600], [2,104,135,184,274,422,476,577], [2,104,135,184,274,435,476,577], [2,104,135,184,274,454,476,577], [2,104,135,184,274,463,476,577], [2,104,135,184,274,476,511,577], [2,104,135,184,274,476,525,577], [2,104,135,184,274,476,539,577], [2,104,135,184,274,476,555,577], [2,104,135,184,274,476,572,577], [2,104,135,184,274,476,577,600], [2,104,135,184,274,476,577,606], [2,104,135,184,274,476,577,609], [2,104,135,184,274,476,577,616], [2,104,135,184,274,476,577,625], [2,104,135,184,274,476,577,629]]

def C10_8 : List (List ℕ) := Q10_8.map decK

def M10_8 : List (List ℕ) := [[66, 69, 3, 6], [6, 66], [66, 6], [6, 130, 66], [6, 3, 66], [66, 6], [66, 36, 3, 6], [66, 3, 6], [6, 66], [18, 130, 66, 6], [6, 3, 66, 18], [66, 6], [130, 18, 6, 34], [66, 4, 18, 32], [66, 6, 3, 34], [66, 6, 3], [6, 66], [66, 6, 3], [6, 3, 66, 18], [6, 34, 68], [34, 3], [6, 34], [34, 6], [50, 6], [6, 34, 33], [34, 6], [6, 34], [34, 6], [34, 6], [34, 6]]

def Q10_9 : List (List ℕ) := [[2,104,135,184,274,476,600], [2,104,135,230,274,395,476,577], [2,104,135,230,274,476,577], [2,104,135,249,274,395,476,577], [2,104,135,249,274,476,577], [2,104,135,253,274,395,476,577], [2,104,135,253,274,476,577], [2,104,135,257,274,395,476,577], [2,104,135,257,274,476,577], [2,104,135,264,274,395,476,577], [2,104,135,264,274,476,577], [2,104,135,274,318,395,476,577], [2,104,135,274,318,476,577], [2,104,135,274,338,395,476,577], [2,104,135,274,338,476,577], [2,104,135,274,352,395,476,577], [2,104,135,274,352,476,577], [2,104,135,274,365,395,476,577], [2,104,135,274,365,476,577], [2,104,135,274,384,395,476,577], [2,104,135,274,384,476,577], [2,104,135,274,395,422,476,577], [2,104,135,274,395,435,476,577], [2,104,135,274,395,454,476,577], [2,104,135,274,395,463,476,577], [2,104,135,274,395,476,511,577], [2,104,135,274,395,476,525,577], [2,104,135,274,395,476,539,577], [2,104,135,274,395,476,555,577], [2,104,135,274,395,476,572,577]]

def C10_9 : List (List ℕ) := Q10_9.map decK

def M10_9 : List (List ℕ) := [[34, 6], [66, 69, 3, 6], [34], [66, 6, 3], [34, 6], [66, 6], [34, 6], [6, 3, 66], [6], [66, 6], [34, 6], [66, 20, 3, 6], [34], [66, 3, 6], [34], [66, 6, 3], [34, 6], [6, 35, 66, 18, 10], [6], [66, 6], [34, 6], [6, 66], [6, 66], [6, 66], [6, 3, 66, 10], [6, 34, 68], [34, 3], [42, 6], [34, 6], [6, 34]]

def Q10_10 : List (List ℕ) := [[2,104,135,274,395,476,577,600], [2,104,135,274,395,476,577,606], [2,104,135,274,395,476,577,609], [2,104,135,274,395,476,577,616], [2,104,135,274,395,476,577,625], [2,104,135,274,395,476,577,629], [2,104,135,274,395,476,600], [2,104,135,274,422,476,577], [2,104,135,274,435,476,577], [2,104,135,274,454,476,577], [2,104,135,274,463,476,577], [2,104,135,274,476,511,577], [2,104,135,274,476,525,577], [2,104,135,274,476,539,577], [2,104,135,274,476,555,577], [2,104,135,274,476,572,577], [2,104,135,274,476,577,600], [2,104,135,274,476,577,606], [2,104,135,274,476,577,609], [2,104,135,274,476,577,616], [2,104,135,274,476,577,625], [2,104,135,274,476,577,629], [2,104,135,274,476,600], [2,104,145,184,274,395,476,577], [2,104,145,274,395,422,476,577], [2,104,145,274,395,476,577], [2,104,150,184,274,395,476,577], [2,104,150,274,395,454,476,577], [2,104,150,274,395,476,577], [2,104,153,184,274,395,476,577]]

def C10_10 : List (List ℕ) := Q10_10.map decK

def M10_10 : List (List ℕ) := [[6, 34, 33], [34, 6], [34, 6], [34, 6], [6, 34], [34, 6], [34, 6], [34, 6], [34, 6], [34, 6], [6], [0], [18], [18, 6], [18, 6], [18, 6], [18, 6], [18, 6], [18, 6], [18, 6], [18, 6], [18, 6], [0], [66, 34, 6], [66, 6], [34, 6], [66, 34, 6], [66, 6], [34, 6], [10, 3, 32]]

def Q10_11 : List (List ℕ) := [[2,104,154,184,239,274,395,476,577], [2,104,154,184,257,274,395,577], [2,104,154,184,274,318,395,476,577], [2,104,154,184,274,395,476,511,577], [2,104,154,184,274,395,476,600], [2,104,154,184,274,395,539,577], [2,104,154,184,274,431,476,577], [2,104,154,184,274,476,572,577], [2,104,154,274,395,476,539,577], [2,104,159,184,274,395,476,511,577], [2,104,159,184,274,395,476,577], [2,104,160,184,274,395,476,577], [2,104,169,184,274,395,476,577], [2,104,169,184,274,476,572,577], [2,104,169,184,274,476,577], [2,104,169,274,395,476,572,577], [2,104,169,274,395,476,577], [2,104,169,274,476,572,577], [2,104,169,274,476,577], [2,104,173,184,274,395,476,511,577], [2,104,173,184,274,395,476,600], [2,104,173,184,274,395,476,616], [2,104,173,184,274,476,572,577], [2,104,173,274,352,395,476,577], [2,104,173,274,395,476,539,577], [2,104,173,274,395,476,577,609], [2,104,175,184,274,395,476,577], [2,104,175,184,274,395,476,600], [2,104,175,274,395,476,577], [2,104,175,274,395,476,577,600]]

def C10_11 : List (List ℕ) := Q10_11.map decK

def M10_11 : List (List ℕ) := [[136, 80, 1, 66], [10, 3, 64], [66, 130, 3], [10, 1, 32], [10, 3, 32], [6, 32], [34, 3, 8], [66, 3, 8], [34, 64], [32, 1, 18, 8, 66], [34, 82], [66, 34], [82, 34, 6], [34, 66, 6], [34, 6], [34, 6], [34, 6], [18, 6], [0], [34, 1, 18], [66, 34], [66, 32], [34, 66], [66, 34], [42, 16], [34, 16], [66, 34], [66, 34], [34, 6], [34, 18, 33]]

def Q10_12 : List (List ℕ) := [[2,104,175,274,395,476,600], [2,104,176,184,274,395,476,577], [2,104,178,184,274,395,476,577], [2,104,178,274,395,476,577], [2,104,178,274,395,476,577,625], [2,104,181,184,274,395,476,577], [2,104,184,186,274,395,476,577], [2,104,184,193,274,395,476,577], [2,104,184,210,274,395,476,577], [2,104,184,217,249,274,476,577], [2,104,184,217,274,395,476,577], [2,104,184,217,274,476,577], [2,104,184,230,274,395,476,577], [2,104,184,233,274,395,476,577], [2,104,184,235,249,274,395,577], [2,104,184,235,274,395,476,577], [2,104,184,235,274,395,577], [2,104,184,239,274,395,476,577], [2,104,184,242,274,395,476,577], [2,104,184,246,274,395,476,577], [2,104,184,247,274,395,476,577], [2,104,184,248,274,395,476,577], [2,104,184,249,274,395,476,511,577], [2,104,184,249,274,395,476,600], [2,104,184,249,274,476,572,577], [2,104,184,250,274,395,476,577], [2,104,184,252,274,395,476,577], [2,104,184,253,274,395,476,511,577], [2,104,184,253,274,395,476,600], [2,104,184,253,274,454,476,577]]

def C10_12 : List (List ℕ) := Q10_12.map decK

def M10_12 : List (List ℕ) := [[34, 18], [66, 34], [66, 34], [34, 18], [34, 18], [66, 34], [66, 34], [66, 48, 65, 3, 34], [66, 34], [66, 10], [66, 34, 10], [34, 10], [66, 65, 3, 34], [66, 34], [10, 64], [34, 6, 3], [10, 34], [34, 12, 66], [66, 34], [66, 34], [66, 33, 34], [66, 34], [34, 1, 18], [66, 34, 65], [34, 66], [34, 3, 4], [66, 6], [6, 1, 32, 66, 18], [66, 6], [66, 6]]

def Q10_13 : List (List ℕ) := [[2,104,184,253,274,476,572,577], [2,104,184,254,274,395,476,577], [2,104,184,255,274,395,476,577], [2,104,184,256,274,395,476,577], [2,104,184,257,274,308,395,476,577], [2,104,184,257,274,318,395,476,577], [2,104,184,257,274,365,395,577], [2,104,184,257,274,395,476,511,577], [2,104,184,257,274,395,476,600], [2,104,184,257,274,395,476,614], [2,104,184,257,274,395,555,577], [2,104,184,257,274,449,476,577], [2,104,184,257,274,476,572,577], [2,104,184,257,395,476,555,577], [2,104,184,259,274,395,476,511,577], [2,104,184,259,274,395,476,577], [2,104,184,261,274,395,476,577], [2,104,184,263,274,395,476,577], [2,104,184,263,274,476,572,577], [2,104,184,264,274,395,476,511,577], [2,104,184,264,274,395,476,600], [2,104,184,264,274,395,476,616], [2,104,184,264,274,476,572,577], [2,104,184,264,395,476,555,577], [2,104,184,264,395,476,577,616], [2,104,184,265,274,395,476,577], [2,104,184,265,274,395,476,600], [2,104,184,265,395,476,577], [2,104,184,265,395,476,577,600], [2,104,184,265,395,476,600]]

def C10_13 : List (List ℕ) := Q10_13.map decK

def M10_13 : List (List ℕ) := [[34, 4], [66, 6], [66, 34], [34, 3, 6], [65, 36, 66], [66, 130, 3], [66, 3, 4], [33, 4], [34, 3, 6], [34, 3, 6], [10, 34], [34, 3, 4], [66, 3, 4], [18, 3, 4], [34, 1, 4], [34, 3, 6], [66, 34], [66, 6], [34, 6], [34, 4, 1, 66], [66, 34], [66, 32], [34, 66], [34, 18], [34, 16], [66, 34], [66, 34], [34, 18], [34, 18, 33], [34, 18]]

def Q10_14 : List (List ℕ) := [[2,104,184,267,274,395,476,577], [2,104,184,270,274,395,476,577], [2,104,184,272,274,395,476,577], [2,104,184,274,288,395,476,577], [2,104,184,274,292,318,476,577], [2,104,184,274,292,395,476,577], [2,104,184,274,292,476,577], [2,104,184,274,295,395,476,577], [2,104,184,274,301,395,476,577], [2,104,184,274,303,318,395,476,577], [2,104,184,274,303,318,395,577], [2,104,184,274,303,395,476,577], [2,104,184,274,303,395,577], [2,104,184,274,308,395,476,577], [2,104,184,274,312,395,476,577], [2,104,184,274,315,395,476,577], [2,104,184,274,316,395,476,577], [2,104,184,274,317,395,476,577], [2,104,184,274,318,365,395,476,577], [2,104,184,274,318,395,463,476,577], [2,104,184,274,318,395,476,511,577], [2,104,184,274,318,395,476,600], [2,104,184,274,318,476,572,577], [2,104,184,274,323,352,476,577], [2,104,184,274,323,395,476,577], [2,104,184,274,323,476,577], [2,104,184,274,326,395,476,577], [2,104,184,274,338,395,476,577], [2,104,184,274,339,352,395,577], [2,104,184,274,339,395,476,577]]

def C10_14 : List (List ℕ) := Q10_14.map decK

def M10_14 : List (List ℕ) := [[66, 34], [66, 34], [66, 34], [66, 34, 3], [66, 24, 3, 18], [66, 6, 18], [34, 18], [66, 20, 65, 3, 34], [66, 6, 3], [66, 130, 18, 3], [18, 96], [34, 6, 3], [18, 34], [34, 20, 66], [66, 34], [66, 34], [66, 48, 65, 3, 34], [66, 34], [66, 130, 3], [34, 130, 3], [34, 20, 1, 66], [66, 40, 3, 34], [34, 80, 33, 3, 66], [66, 18], [66, 34, 18], [34, 18], [66, 34], [66, 3, 34], [18, 64], [34, 6, 3]]

def Q10_15 : List (List ℕ) := [[2,104,184,274,339,395,577], [2,104,184,274,344,395,476,577], [2,104,184,274,346,395,476,577], [2,104,184,274,349,395,476,577], [2,104,184,274,350,395,476,577], [2,104,184,274,351,395,476,577], [2,104,184,274,352,395,476,511,577], [2,104,184,274,352,395,476,600], [2,104,184,274,352,476,572,577], [2,104,184,274,363,395,476,577], [2,104,184,274,364,395,476,577], [2,104,184,274,365,395,412,476,577], [2,104,184,274,365,395,476,511,577], [2,104,184,274,365,395,476,600], [2,104,184,274,365,395,572,577], [2,104,184,274,365,476,572,577], [2,104,184,274,370,395,476,511,577], [2,104,184,274,370,395,476,577], [2,104,184,274,378,395,476,577], [2,104,184,274,378,476,539,577], [2,104,184,274,378,476,577], [2,104,184,274,381,395,476,577], [2,104,184,274,384,395,476,511,577], [2,104,184,274,384,395,476,600], [2,104,184,274,384,395,476,616], [2,104,184,274,384,454,476,577], [2,104,184,274,384,476,572,577], [2,104,184,274,384,476,577,625], [2,104,184,274,386,395,476,577], [2,104,184,274,386,395,476,600]]

def C10_15 : List (List ℕ) := Q10_15.map decK

def M10_15 : List (List ℕ) := [[18, 34], [66, 34], [66, 34], [66, 34], [66, 34], [66, 34], [34, 1, 10], [66, 34, 65], [34, 66], [66, 34], [34, 3, 4], [160, 68, 1, 34], [34, 1, 4], [34, 3, 4], [18, 32], [34, 64], [4, 1, 10, 32, 66], [6, 74], [74, 34, 18], [34, 18], [34, 18], [66, 6], [6, 1, 10], [66, 6], [66, 4], [66, 6], [42, 4], [34, 16], [66, 6], [66, 6]]

def Q10_16 : List (List ℕ) := [[2,104,184,274,386,476,577], [2,104,184,274,386,476,577,600], [2,104,184,274,386,476,600], [2,104,184,274,387,395,476,577], [2,104,184,274,387,476,577], [2,104,184,274,387,476,577,609], [2,104,184,274,389,395,476,577], [2,104,184,274,392,395,476,577], [2,104,184,274,395,399,476,577], [2,104,184,274,395,406,476,577], [2,104,184,274,395,408,422,577], [2,104,184,274,395,408,476,577], [2,104,184,274,395,408,577], [2,104,184,274,395,412,476,577], [2,104,184,274,395,417,476,577], [2,104,184,274,395,419,476,577], [2,104,184,274,395,420,476,577], [2,104,184,274,395,421,476,577], [2,104,184,274,395,422,476,511,577], [2,104,184,274,395,422,476,600], [2,104,184,274,395,424,476,577], [2,104,184,274,395,425,476,577], [2,104,184,274,395,429,476,577], [2,104,184,274,395,431,476,577], [2,104,184,274,395,432,476,577], [2,104,184,274,395,433,476,577], [2,104,184,274,395,434,476,577], [2,104,184,274,395,435,476,511,577], [2,104,184,274,395,435,476,600], [2,104,184,274,395,440,476,577]]

def C10_16 : List (List ℕ) := Q10_16.map decK

def M10_16 : List (List ℕ) := [[34, 18], [34, 18, 33], [34, 18], [66, 6], [34, 18], [34, 18], [66, 6], [66, 6], [66, 6], [66, 6], [34, 4], [18, 6, 3], [34, 18], [6, 48, 66], [66, 6], [66, 6], [66, 5, 6], [66, 6], [6, 1, 10], [66, 6, 65], [66, 6], [18, 6, 3], [74, 18], [74, 6], [66, 18], [66, 18], [66, 18], [18, 1, 4], [66, 18], [66, 18]]

def Q10_17 : List (List ℕ) := [[2,104,184,274,395,441,454,577], [2,104,184,274,395,441,476,577], [2,104,184,274,395,441,577], [2,104,184,274,395,446,476,577], [2,104,184,274,395,449,476,577], [2,104,184,274,395,451,476,577], [2,104,184,274,395,452,476,577], [2,104,184,274,395,453,476,577], [2,104,184,274,395,454,476,511,577], [2,104,184,274,395,454,476,600], [2,104,184,274,395,458,476,577], [2,104,184,274,395,462,476,577], [2,104,184,274,395,463,476,497,577], [2,104,184,274,395,463,476,511,577], [2,104,184,274,395,463,476,600], [2,104,184,274,395,463,476,629], [2,104,184,274,395,463,577,629], [2,104,184,274,395,464,476,577], [2,104,184,274,395,464,476,600], [2,104,184,274,395,464,577], [2,104,184,274,395,464,577,600], [2,104,184,274,395,464,600], [2,104,184,274,395,466,476,577], [2,104,184,274,395,469,476,577], [2,104,184,274,395,473,476,577], [2,104,184,274,395,476,485,577], [2,104,184,274,395,476,486,577], [2,104,184,274,395,476,493,577], [2,104,184,274,395,476,496,511,577], [2,104,184,274,395,476,496,577]]

def C10_17 : List (List ℕ) := Q10_17.map decK

def M10_17 : List (List ℕ) := [[34, 4], [18, 6, 3], [34, 18], [66, 18], [66, 6], [66, 18], [66, 18], [66, 6], [6, 1, 10], [66, 6, 65], [66, 18], [66, 18], [18, 132, 1], [18, 1, 4], [18, 3, 6], [66, 16], [66, 32], [18, 6, 3], [18, 6, 3], [34, 18], [34, 17, 18], [34, 18], [18, 3, 6], [18, 3, 6], [6, 3, 18], [18, 10, 34], [18, 3, 6], [6, 10, 34], [18, 4, 1], [18, 42]]

def Q10_18 : List (List ℕ) := [[2,104,184,274,395,476,497,577], [2,104,184,274,395,476,506,577], [2,104,184,274,395,476,511,539,577], [2,104,184,274,395,476,511,550,577], [2,104,184,274,395,476,511,555,577], [2,104,184,274,395,476,511,558,577], [2,104,184,274,395,476,511,572,577], [2,104,184,274,395,476,511,574,577], [2,104,184,274,395,476,511,577,600], [2,104,184,274,395,476,511,577,609], [2,104,184,274,395,476,511,577,616], [2,104,184,274,395,476,511,577,625], [2,104,184,274,395,476,511,577,629], [2,104,184,274,395,476,511,577,630], [2,104,184,274,395,476,511,600], [2,104,184,274,395,476,513,577], [2,104,184,274,395,476,525,577], [2,104,184,274,395,476,529,577], [2,104,184,274,395,476,531,577], [2,104,184,274,395,476,536,577], [2,104,184,274,395,476,539,600], [2,104,184,274,395,476,550,577], [2,104,184,274,395,476,551,577], [2,104,184,274,395,476,552,577], [2,104,184,274,395,476,553,577], [2,104,184,274,395,476,554,577], [2,104,184,274,395,476,555,600], [2,104,184,274,395,476,558,577], [2,104,184,274,395,476,561,577], [2,104,184,274,395,476,562,577]]

def C10_18 : List (List ℕ) := Q10_18.map decK

def M10_18 : List (List ℕ) := [[18, 68, 34], [18, 138, 34], [18, 1, 42], [48, 1, 34, 10], [18, 68, 1, 34], [18, 1, 4], [6, 1, 42], [36, 1, 34, 10], [17, 6], [6, 1, 16], [17, 6], [18, 1, 4], [48, 6, 1, 42], [17, 6], [18, 6, 34], [34, 18], [34, 3], [42, 18], [42, 18], [34, 18], [34, 18, 33], [34, 16], [34, 6], [34, 18], [34, 18], [34, 18], [34, 18], [34, 16], [34, 16], [42, 6]]

def Q10_19 : List (List ℕ) := [[2,104,184,274,395,476,565,577], [2,104,184,274,395,476,569,577], [2,104,184,274,395,476,572,600], [2,104,184,274,395,476,574,577], [2,104,184,274,395,476,575,577], [2,104,184,274,395,476,576,577], [2,104,184,274,395,476,577,584], [2,104,184,274,395,476,577,587], [2,104,184,274,395,476,577,592], [2,104,184,274,395,476,577,595], [2,104,184,274,395,476,577,604], [2,104,184,274,395,476,577,606], [2,104,184,274,395,476,577,607], [2,104,184,274,395,476,577,611], [2,104,184,274,395,476,577,613], [2,104,184,274,395,476,577,614], [2,104,184,274,395,476,577,620], [2,104,184,274,395,476,577,622], [2,104,184,274,395,476,577,623], [2,104,184,274,395,476,577,626], [2,104,184,274,395,476,577,627], [2,104,184,274,395,476,577,628], [2,104,184,274,395,476,577,630], [2,104,184,274,395,476,577,632], [2,104,184,274,395,476,577,633], [2,104,184,274,395,476,577,634], [2,104,184,274,395,476,584], [2,104,184,274,395,476,587], [2,104,184,274,395,476,592], [2,104,184,274,395,476,595]]

def C10_19 : List (List ℕ) := Q10_19.map decK

def M10_19 : List (List ℕ) := [[42, 6], [34, 6], [34, 6, 33], [34, 4], [34, 16], [34, 4], [34, 18], [34, 18], [34, 18], [34, 18], [34, 18], [34, 18], [34, 18], [34, 18], [34, 18], [42, 18], [34, 18], [34, 18], [34, 18], [34, 18], [34, 18], [34, 18], [34, 16], [34, 16], [34, 16], [34, 16], [34, 18], [34, 18], [34, 18], [34, 18]]

def Q10_20 : List (List ℕ) := [[2,104,184,274,395,476,600,609], [2,104,184,274,395,476,600,611], [2,104,184,274,395,476,600,616], [2,104,184,274,395,476,600,620], [2,104,184,274,395,476,600,625], [2,104,184,274,395,476,600,626], [2,104,184,274,395,476,600,629], [2,104,184,274,395,476,600,630], [2,104,184,274,395,476,614], [2,104,184,274,395,476,616,629], [2,104,184,274,406,476,577], [2,104,184,274,417,476,577], [2,104,184,274,422,454,476,577], [2,104,184,274,422,476,572,577], [2,104,184,274,431,476,577], [2,104,184,274,435,476,572,577], [2,104,184,274,449,476,577], [2,104,184,274,454,476,572,577], [2,104,184,274,463,476,565,577], [2,104,184,274,463,476,572,577], [2,104,184,274,476,511,572,577], [2,104,184,274,476,525,577], [2,104,184,274,476,539,572,577], [2,104,184,274,476,555,572,577], [2,104,184,274,476,562,572,577], [2,104,184,274,476,565,577], [2,104,184,274,476,572,574,577], [2,104,184,274,476,572,575,577], [2,104,184,274,476,572,576,577], [2,104,184,274,476,572,577,600]]

def C10_20 : List (List ℕ) := Q10_20.map decK

def M10_20 : List (List ℕ) := [[34, 18, 33], [34, 18], [34, 18, 33], [34, 18], [34, 18, 33], [34, 18], [34, 18, 33], [34, 18], [34, 18], [34, 18], [34, 18], [34, 18], [66, 6], [34, 6], [34, 18], [34, 66], [34, 18], [34, 6], [66, 3, 4], [66, 3, 4], [66, 6, 96, 18], [18, 38], [18, 66], [18, 66], [18, 6], [18, 34], [18, 4], [18, 32], [18, 4], [18, 34, 17]]

def Q10_21 : List (List ℕ) := [[2,104,184,274,476,572,577,609], [2,104,184,274,476,572,577,616], [2,104,184,274,476,572,577,625], [2,104,184,274,476,572,577,629], [2,104,184,274,476,572,577,634], [2,104,184,274,476,572,600], [2,104,184,312,395,476,577], [2,104,184,318,395,476,555,577], [2,104,210,274,395,476,577], [2,104,242,274,395,476,577], [2,104,249,274,352,395,476,577], [2,104,249,274,395,476,539,577], [2,104,253,274,395,476,539,577], [2,104,257,274,344,395,476,577], [2,104,257,274,395,476,539,577], [2,104,261,274,395,476,539,577], [2,104,264,274,395,476,539,577], [2,104,274,318,395,476,539,577], [2,104,274,344,395,476,577], [2,104,274,352,395,476,539,577], [2,104,274,365,395,429,476,577], [2,104,274,365,395,476,539,577], [2,104,274,378,395,476,539,577], [2,104,274,378,395,476,577], [2,104,274,378,476,539,577], [2,104,274,378,476,577], [2,104,274,384,395,476,539,577], [2,104,274,395,422,476,539,577], [2,104,274,395,429,476,577], [2,104,274,395,435,476,539,577]]

def C10_21 : List (List ℕ) := Q10_21.map decK

def M10_21 : List (List ℕ) := [[18, 34], [18, 34], [18, 34], [18, 34], [18, 32], [18, 34], [34, 18], [34, 18, 33, 3], [34, 18], [34, 18], [66, 34], [34, 18], [34, 66], [18, 3, 32], [66, 3, 16], [34, 18], [34, 66], [34, 72, 33, 3, 66], [34, 18], [34, 18], [34, 3, 16], [66, 3, 16], [34, 66, 10], [34, 10], [18, 10], [0], [34, 66], [34, 66], [34, 18], [34, 66]]

def Q10_22 : List (List ℕ) := [[2,104,274,395,454,476,539,577], [2,104,274,395,463,476,531,577], [2,104,274,395,463,476,539,577], [2,104,274,395,476,511,539,577], [2,104,274,395,476,525,577], [2,104,274,395,476,529,539,577], [2,104,274,395,476,531,577], [2,104,274,395,476,539,550,577], [2,104,274,395,476,539,555,577], [2,104,274,395,476,539,561,577], [2,104,274,395,476,539,572,577], [2,104,274,395,476,539,575,577], [2,104,274,395,476,539,577,600], [2,104,274,395,476,539,577,609], [2,104,274,395,476,539,577,616], [2,104,274,395,476,539,577,625], [2,104,274,395,476,539,577,629], [2,104,274,395,476,539,577,632], [2,104,274,395,476,539,600], [2,104,274,476,525,577], [2,104,274,476,539,572,577]]

def C10_22 : List (List ℕ) := Q10_22.map decK

def M10_22 : List (List ℕ) := [[34, 66], [66, 3, 8], [66, 3, 8], [66, 10, 96, 18], [18, 42], [18, 10], [18, 34], [18, 8], [18, 34], [18, 8], [18, 34], [18, 32], [18, 34, 17], [18, 34], [18, 34], [18, 34], [18, 34], [18, 32], [18, 34], [0], [10, 34]]

def W10 : List (List ℕ × List (List ℕ)) := [(decK [2,19,104,184,253,274,395,476,577], C10_0), (decK [2,20,104,184,274,395,476,577], C10_1), (decK [2,47,81,104,184,274,395,476,577], C10_2), (decK [2,47,104,184,274,395,476,577,600], C10_3), (decK [2,63,104,184,274,395,511,577], C10_4), (decK [2,81,104,184,274,384,395,476,577], C10_5), (decK [2,104,107,135,274,476,577], C10_6), (decK [2,104,135,173,274,476,577], C10_7), (decK [2,104,135,184,274,476,577,629], C10_8), (decK [2,104,135,274,395,476,572,577], C10_9), (decK [2,104,153,184,274,395,476,577], C10_10), (decK [2,104,175,274,395,476,577,600], C10_11), (decK [2,104,184,253,274,454,476,577], C10_12), (decK [2,104,184,265,395,476,600], C10_13), (decK [2,104,184,274,339,395,476,577], C10_14), (decK [2,104,184,274,386,395,476,600], C10_15), (decK [2,104,184,274,395,440,476,577], C10_16), (decK [2,104,184,274,395,476,496,577], C10_17), (decK [2,104,184,274,395,476,562,577], C10_18), (decK [2,104,184,274,395,476,595], C10_19), (decK [2,104,184,274,476,572,577,600], C10_20), (decK [2,104,274,395,435,476,539,577], C10_21), (decK [2,104,274,476,539,572,577], C10_22)]

def Q9_0 : List (List ℕ) := [[2,2,8,104,135,274,476,577], [2,2,104,135,274,476,577], [2,3,19,104,135,274,476,577], [2,3,104,135,274,476,577], [2,4,8,104,135,274,476,577], [2,4,104,135,274,476,577], [2,5,8,104,135,274,476,577], [2,5,81,104,135,274,476,577], [2,5,104,129,135,274,476,577], [2,5,104,135,184,274,476,577], [2,5,104,135,274,395,476,577], [2,5,104,135,274,476,577], [2,5,104,184,274,395,476,577], [2,8,19,104,135,274,476,577], [2,8,23,104,135,274,476,577], [2,8,47,104,135,274,476,577], [2,8,63,104,135,184,274,476,577], [2,8,63,104,135,274,395,476,577], [2,8,63,104,135,274,476,577], [2,8,63,104,184,274,395,476,577], [2,8,81,104,135,274,476,577], [2,8,104,107,135,274,476,577], [2,8,104,107,184,274,476,577], [2,8,104,107,274,395,476,577], [2,8,104,107,274,476,577], [2,8,104,111,135,274,476,577], [2,8,104,111,274,395,476,577], [2,8,104,122,135,274,476,577], [2,8,104,129,135,274,476,577], [2,8,104,129,184,274,476,577]]

def C9_0 : List (List ℕ) := Q9_0.map decK

def M9_0 : List (List ℕ) := [[72, 40], [36, 12], [80, 72], [36, 12], [65, 72, 40, 17], [36, 12], [72, 40], [17, 72], [80, 68, 36], [9, 68], [9, 68], [36, 8], [33, 68], [72, 40], [72], [72, 40], [136], [136], [72, 24], [136], [72, 40], [68, 36, 80], [68, 36], [68, 20], [36, 20, 40], [68, 36], [68, 20], [36, 20, 64, 33, 5], [68, 36, 80], [68, 36]]

def Q9_1 : List (List ℕ) := [[2,8,104,129,274,395,476,577], [2,8,104,129,274,476,577], [2,8,104,135,154,274,476,577], [2,8,104,135,173,274,476,577], [2,8,104,135,184,257,274,476,577], [2,8,104,135,184,274,476,511,577], [2,8,104,135,184,274,476,577], [2,8,104,135,184,274,476,581], [2,8,104,135,184,274,476,600], [2,8,104,135,184,282,476,577], [2,8,104,135,230,274,476,577], [2,8,104,135,249,274,476,577], [2,8,104,135,253,274,476,577], [2,8,104,135,257,274,395,476,577], [2,8,104,135,257,274,476,577], [2,8,104,135,264,274,476,577], [2,8,104,135,274,282,476,577], [2,8,104,135,274,318,476,577], [2,8,104,135,274,338,476,577], [2,8,104,135,274,352,476,577], [2,8,104,135,274,365,476,577], [2,8,104,135,274,384,476,577], [2,8,104,135,274,395,476,511,577], [2,8,104,135,274,395,476,577], [2,8,104,135,274,395,476,581], [2,8,104,135,274,395,476,600], [2,8,104,135,274,422,476,577], [2,8,104,135,274,435,476,577], [2,8,104,135,274,454,476,577], [2,8,104,135,274,463,476,577]]

def C9_1 : List (List ℕ) := Q9_1.map decK

def M9_1 : List (List ℕ) := [[68, 20], [36, 20, 40], [100, 12, 5], [68, 36], [68], [36, 8], [68, 36], [68, 36], [65, 68], [68, 36, 1], [68, 72, 1], [68, 36], [68, 36], [36], [68, 12, 16, 36], [68], [68, 1], [68, 1], [68, 1], [68, 20], [84, 12, 5], [68, 20], [20, 8], [68, 20], [68, 20], [65, 68], [68, 20], [68, 20], [68, 20], [84, 12, 5]]

def Q9_2 : List (List ℕ) := [[2,8,104,135,274,476,481,577], [2,8,104,135,274,476,511,577], [2,8,104,135,274,476,525,577], [2,8,104,135,274,476,539,577], [2,8,104,135,274,476,555,577], [2,8,104,135,274,476,572,577], [2,8,104,135,274,476,577], [2,8,104,135,274,476,577,581], [2,8,104,135,274,476,577,600], [2,8,104,135,274,476,577,606], [2,8,104,135,274,476,577,609], [2,8,104,135,274,476,577,616], [2,8,104,135,274,476,577,625], [2,8,104,135,274,476,577,629], [2,8,104,135,274,476,581], [2,8,104,135,274,476,600], [2,8,104,135,282,395,476,577], [2,8,104,135,282,476,577], [2,8,104,173,274,395,476,577], [2,8,104,184,253,274,476,577], [2,8,104,184,257,274,395,476,577], [2,8,104,184,274,384,476,577], [2,8,104,184,274,395,476,511,577], [2,8,104,184,274,395,476,577], [2,8,104,184,274,395,476,581], [2,8,104,184,274,395,476,584], [2,8,104,184,274,395,476,592], [2,8,104,184,274,395,476,600], [2,8,104,184,274,476,525,577], [2,8,104,184,282,395,476,577]]

def C9_2 : List (List ℕ) := Q9_2.map decK

def M9_2 : List (List ℕ) := [[20, 32, 72, 5], [8, 36, 20], [36, 20], [36, 20], [36, 1, 12], [36, 20], [36, 20, 40], [36, 20], [36, 1, 20], [36, 20], [36, 20], [36, 20], [36, 20], [36, 20], [36, 20, 40], [36, 40], [68, 20, 1], [36, 20, 40], [68, 20], [68, 36], [132], [68, 20], [64, 32], [68, 20], [68, 20], [68, 20], [68, 20], [65, 68], [52], [68, 1, 20]]

def Q9_3 : List (List ℕ) := [[2,8,104,230,274,476,577], [2,8,104,274,395,476,525,577], [2,8,104,274,476,525,577], [2,8,135,230,274,476,577], [2,10,104,150,274,395,476,577], [2,10,104,184,274,395,476,577], [2,11,19,104,135,274,476,577], [2,11,104,135,274,476,577], [2,14,104,169,184,274,476,577], [2,14,104,169,274,395,476,577], [2,14,104,169,274,476,572,577], [2,14,104,169,274,476,577], [2,14,104,184,274,395,476,577], [2,14,104,184,274,476,572,577], [2,15,19,104,135,274,476,577], [2,15,81,104,135,274,476,577], [2,15,104,135,173,274,476,577], [2,15,104,135,184,274,476,577], [2,15,104,135,274,395,476,577], [2,15,104,135,274,476,577], [2,15,104,184,274,395,476,577], [2,15,104,184,274,476,572,577], [2,16,104,184,274,395,476,577], [2,17,104,178,274,395,476,577], [2,17,104,184,274,395,476,577], [2,18,104,184,274,395,476,577], [2,19,23,104,135,274,476,577], [2,19,23,184,274,395,476,600], [2,19,47,104,135,274,476,577], [2,19,63,104,135,274,395,476,577]]

def C9_3 : List (List ℕ) := Q9_3.map decK

def M9_3 : List (List ℕ) := [[36, 5], [44], [28], [36, 5], [68, 20], [68, 20], [65, 24], [36, 12], [68, 36], [84], [36, 20], [36, 20, 40], [68, 20], [36, 20], [80, 72], [64, 16], [64, 8], [36], [68, 8], [36, 8], [20], [20], [68, 32], [68, 32], [68, 32], [68, 32], [72, 16], [65, 32], [72, 40], [136, 16]]

def Q9_4 : List (List ℕ) := [[2,19,63,104,135,274,476,577], [2,19,63,184,274,395,476,600], [2,19,81,104,135,274,476,577], [2,19,104,107,135,274,476,577], [2,19,104,107,274,395,476,577], [2,19,104,110,274,395,476,577], [2,19,104,111,135,274,476,577], [2,19,104,111,274,395,476,584], [2,19,104,111,274,395,476,600], [2,19,104,111,274,476,572,577], [2,19,104,120,274,395,476,577], [2,19,104,122,135,274,476,577], [2,19,104,129,135,274,476,577], [2,19,104,129,274,395,476,577], [2,19,104,135,145,274,476,577], [2,19,104,135,154,274,476,577], [2,19,104,135,173,274,476,577], [2,19,104,135,184,274,476,584], [2,19,104,135,184,274,476,600], [2,19,104,135,230,274,476,577], [2,19,104,135,249,274,476,577], [2,19,104,135,253,274,476,577], [2,19,104,135,257,274,395,476,577], [2,19,104,135,257,274,476,577], [2,19,104,135,264,274,476,577], [2,19,104,135,274,288,476,577], [2,19,104,135,274,318,476,577], [2,19,104,135,274,338,476,577], [2,19,104,135,274,352,476,577], [2,19,104,135,274,365,476,577]]

def C9_4 : List (List ℕ) := Q9_4.map decK

def M9_4 : List (List ℕ) := [[24, 1, 64], [33], [80, 72], [68, 80, 36], [68, 20], [68, 32], [68, 16], [68, 32], [68, 32], [36, 64], [68, 32], [20, 36], [80, 68, 36], [68, 20], [72, 68, 36], [12, 36], [72, 68], [64, 8], [65, 8], [72, 68, 1], [72, 68], [68, 8], [36, 8], [12, 1, 64], [68, 8], [72, 68], [72, 68], [68, 1, 8], [72, 68], [12, 84]]

def Q9_5 : List (List ℕ) := [[2,19,104,135,274,384,476,577], [2,19,104,135,274,395,476,511,577], [2,19,104,135,274,395,476,584], [2,19,104,135,274,395,476,600], [2,19,104,135,274,399,476,577], [2,19,104,135,274,422,476,577], [2,19,104,135,274,435,476,577], [2,19,104,135,274,454,476,577], [2,19,104,135,274,463,476,577], [2,19,104,135,274,476,485,577], [2,19,104,135,274,476,511,577], [2,19,104,135,274,476,525,577], [2,19,104,135,274,476,539,577], [2,19,104,135,274,476,555,577], [2,19,104,135,274,476,572,577], [2,19,104,135,274,476,577,584], [2,19,104,135,274,476,577,600], [2,19,104,135,274,476,577,606], [2,19,104,135,274,476,577,609], [2,19,104,135,274,476,577,616], [2,19,104,135,274,476,577,625], [2,19,104,135,274,476,577,629], [2,19,104,135,274,476,584], [2,19,104,135,274,476,600], [2,19,104,145,274,395,476,577], [2,19,104,150,274,395,476,577], [2,19,104,160,274,395,476,577], [2,19,104,169,184,274,476,577], [2,19,104,169,274,395,476,577], [2,19,104,169,274,476,572,577]]

def C9_5 : List (List ℕ) := Q9_5.map decK

def M9_5 : List (List ℕ) := [[72, 68], [8, 20, 1], [68, 20], [68, 1, 8], [72, 68], [72, 68], [72, 68], [68, 20], [12, 84], [8, 20], [40, 1, 20], [36, 20], [40, 36], [40, 36, 12], [36, 20], [40, 36], [40, 36], [40, 36], [40, 36], [40, 36], [40, 36], [40, 36], [40, 36], [40, 36], [68, 20], [68, 20], [65, 32, 5], [68, 8], [84], [36, 20]]

def Q9_6 : List (List ℕ) := [[2,19,104,169,274,476,577], [2,19,104,173,274,395,476,584], [2,19,104,173,274,395,476,600], [2,19,104,173,274,395,476,616], [2,19,104,173,274,476,572,577], [2,19,104,175,274,395,476,577], [2,19,104,175,274,395,476,584], [2,19,104,175,274,395,476,600], [2,19,104,176,274,395,476,577], [2,19,104,178,274,395,476,577], [2,19,104,181,274,395,476,577], [2,19,104,184,217,274,476,577], [2,19,104,184,235,274,395,577], [2,19,104,184,265,395,476,577], [2,19,104,184,265,395,476,600], [2,19,104,184,274,275,476,577], [2,19,104,184,274,283,395,577], [2,19,104,184,274,292,476,577], [2,19,104,184,274,303,395,577], [2,19,104,184,274,323,476,577], [2,19,104,184,274,339,395,577], [2,19,104,184,274,378,476,577], [2,19,104,184,274,385,476,577], [2,19,104,184,274,385,476,584], [2,19,104,184,274,386,476,577], [2,19,104,184,274,386,476,600], [2,19,104,184,274,387,476,577], [2,19,104,184,274,395,408,577], [2,19,104,184,274,395,441,577], [2,19,104,184,274,395,464,577]]

def C9_6 : List (List ℕ) := Q9_6.map decK

def M9_6 : List (List ℕ) := [[40, 36], [68, 32], [65, 36], [68, 32], [36, 64], [68, 32], [64, 32], [65, 32], [68, 32], [68, 32], [68, 32], [68, 16], [24, 68], [68, 32], [64, 32], [68, 32], [36, 64], [68, 32], [36, 64], [68, 32], [36, 64], [68, 32], [68, 32], [64, 32], [68, 32], [65, 32], [68, 32], [68, 32], [68, 32], [68, 32]]

def Q9_7 : List (List ℕ) := [[2,19,104,184,274,395,464,600], [2,19,104,184,274,395,476,577], [2,19,104,184,274,395,476,579], [2,19,104,184,274,395,476,581], [2,19,104,184,274,395,476,582], [2,19,104,184,274,395,476,584], [2,19,104,184,274,395,476,587], [2,19,104,184,274,395,476,592], [2,19,104,184,274,395,476,595], [2,19,104,184,274,395,476,600], [2,19,104,184,274,395,476,614], [2,19,104,184,274,396,476,577], [2,19,104,184,274,398,476,577], [2,19,104,184,274,406,476,577], [2,19,104,184,274,417,476,577], [2,19,104,184,274,431,476,577], [2,19,104,184,274,449,476,577], [2,19,104,184,274,476,525,577], [2,19,104,184,274,476,565,577], [2,19,104,184,274,476,572,584], [2,19,104,184,274,476,572,600], [2,19,104,184,282,395,476,577], [2,19,104,184,286,395,476,577], [2,19,104,184,312,395,476,577], [2,19,104,217,274,476,577], [2,19,104,242,274,395,476,577], [2,19,104,261,274,395,476,577], [2,19,104,274,344,395,476,577], [2,19,104,274,378,476,539,577], [2,19,104,274,378,476,577]]

def C9_7 : List (List ℕ) := Q9_7.map decK

def M9_7 : List (List ℕ) := [[64, 32], [68, 32], [68, 32], [68, 32], [68, 32], [64, 32], [68, 32], [68, 32], [68, 32], [65, 32], [68, 32], [68, 32], [68, 32], [68, 32], [68, 32], [68, 32], [68, 32], [68, 32], [36, 64], [32, 64], [33, 64], [68, 1, 20], [68, 32], [68, 32], [36, 8], [84], [68, 32], [76], [36, 16], [44, 16]]

def Q9_8 : List (List ℕ) := [[2,19,104,274,395,476,513,577], [2,19,104,274,395,476,525,577], [2,19,104,274,395,476,536,577], [2,19,104,274,395,476,539,577], [2,19,104,274,395,476,539,584], [2,19,104,274,395,476,539,600], [2,19,104,274,476,525,577], [2,19,104,274,476,539,572,577], [2,19,184,239,274,395,476,577], [2,20,47,104,135,274,476,577], [2,20,104,135,274,476,577], [2,21,104,135,274,476,577], [2,21,104,184,274,395,476,600], [2,22,81,104,135,274,476,577], [2,22,104,135,274,476,577], [2,23,47,104,135,274,476,577], [2,23,47,184,274,395,476,600], [2,23,81,104,135,274,476,577], [2,23,104,120,274,395,476,577], [2,23,104,135,184,274,476,600], [2,23,104,135,264,476,577], [2,23,104,135,274,318,476,577], [2,23,104,135,274,395,476,600], [2,23,104,135,274,476,511,577], [2,23,104,135,274,476,577,600], [2,23,104,135,274,476,587], [2,23,104,135,274,476,600], [2,23,104,135,318,476,577], [2,23,104,138,274,476,577], [2,23,104,169,274,476,577]]

def C9_8 : List (List ℕ) := Q9_8.map decK

def M9_8 : List (List ℕ) := [[36, 16], [44], [36, 16], [44], [44], [33, 16], [20, 32], [20, 64], [5], [80, 72], [36, 12], [36, 12], [65, 5, 32], [72, 16], [36, 12], [72, 16], [65, 8], [72, 16], [68, 48], [68, 8], [36, 9, 12], [68, 24, 12], [68, 8], [40, 1], [36, 12, 5], [36, 9, 12], [36, 24], [36, 12], [36, 9, 12], [36, 9, 12]]

def Q9_9 : List (List ℕ) := [[2,23,104,175,274,395,476,600], [2,23,104,184,264,395,476,600], [2,23,104,184,265,395,476,600], [2,23,104,184,274,292,476,577], [2,23,104,184,274,386,476,600], [2,23,104,184,274,395,464,600], [2,23,104,184,274,395,476,584], [2,23,104,184,274,395,476,592], [2,23,104,184,274,395,476,600], [2,23,104,184,274,406,476,600], [2,23,104,184,274,476,572,600], [2,23,104,196,274,476,577], [2,23,104,201,274,476,577], [2,23,104,210,274,395,476,600], [2,23,104,274,378,476,577], [2,23,104,274,395,476,539,600], [2,23,104,274,476,525,577], [2,23,135,274,318,476,577], [2,23,184,274,395,476,511,600], [2,25,104,184,274,323,476,577], [2,25,104,184,274,395,476,577], [2,26,104,184,274,395,476,577], [2,32,104,135,184,274,476,577], [2,32,104,135,274,338,476,577], [2,32,104,135,274,395,476,577], [2,32,104,135,274,476,577], [2,32,104,184,274,395,476,577], [2,33,104,184,274,395,476,577], [2,33,104,274,344,395,476,577], [2,35,104,184,274,395,476,577]]

def C9_9 : List (List ℕ) := Q9_9.map decK

def M9_9 : List (List ℕ) := [[68, 32], [68, 32], [68, 32], [68, 48], [68, 32], [68, 32], [68], [68], [68, 32], [68, 32], [36, 64], [36, 9, 12], [12, 33, 5], [68, 32], [36, 17, 20], [36, 64], [20, 33, 36], [40, 9], [16, 1, 4], [68, 20], [68, 20], [68, 32], [68, 66], [68, 66, 1], [68, 66], [36, 34, 12], [68, 66], [68, 34], [68, 34], [68, 32]]

def Q9_10 : List (List ℕ) := [[2,36,104,184,274,395,476,577], [2,37,104,184,274,395,476,577], [2,38,104,111,274,395,476,577], [2,38,104,135,184,274,476,577], [2,38,104,135,274,352,476,577], [2,38,104,135,274,395,476,577], [2,38,104,135,274,476,577], [2,38,104,173,274,395,476,577], [2,38,104,184,274,323,476,577], [2,38,104,184,274,339,395,577], [2,38,104,184,274,395,476,577], [2,38,104,184,274,395,476,589], [2,38,104,184,274,395,476,600], [2,38,104,184,274,476,572,577], [2,38,104,210,274,395,476,577], [2,38,104,249,274,395,476,577], [2,38,104,274,395,476,539,577], [2,38,184,274,395,476,600], [2,39,47,104,135,274,476,577], [2,39,104,135,274,476,577], [2,42,104,184,274,378,476,577], [2,42,104,184,274,395,476,577], [2,42,104,274,378,395,476,577], [2,42,104,274,378,476,539,577], [2,42,104,274,378,476,577], [2,42,104,274,395,476,539,577], [2,43,47,104,135,274,476,577], [2,43,81,104,135,274,476,577], [2,43,104,135,184,274,476,577], [2,43,104,135,274,384,476,577]]

def C9_10 : List (List ℕ) := Q9_10.map decK

def M9_10 : List (List ℕ) := [[68, 32], [68, 32], [66, 32, 5], [68, 10], [68, 10], [68, 8, 66], [36, 12, 34], [66, 36], [68, 34], [36, 66], [68, 34], [68, 34], [65, 36, 66], [36, 66], [68, 34], [66, 32], [36, 18], [34, 18], [65, 24], [36, 12], [84], [68, 20], [68, 12], [36, 12], [36, 12, 48], [36, 12], [80, 72], [64, 16], [68, 8], [64, 8]]

def Q9_11 : List (List ℕ) := [[2,43,104,135,274,395,476,577], [2,43,104,135,274,476,577], [2,43,104,184,274,395,476,577], [2,43,104,274,395,476,539,577], [2,44,104,184,274,387,476,577], [2,44,104,184,274,395,476,577], [2,45,104,184,274,395,476,577], [2,46,104,184,274,395,476,577], [2,47,63,104,135,184,274,476,577], [2,47,63,104,135,274,476,577], [2,47,63,184,274,395,476,600], [2,47,81,104,135,274,476,577], [2,47,104,107,135,274,476,577], [2,47,104,107,184,274,476,577], [2,47,104,111,135,274,476,577], [2,47,104,116,274,395,476,577], [2,47,104,120,274,395,476,577], [2,47,104,122,135,274,476,577], [2,47,104,129,135,274,476,577], [2,47,104,129,184,274,476,577], [2,47,104,135,154,274,476,577], [2,47,104,135,173,274,476,577], [2,47,104,135,184,257,274,476,577], [2,47,104,135,184,274,476,511,577], [2,47,104,135,184,274,476,592], [2,47,104,135,184,274,476,600], [2,47,104,135,217,274,476,577], [2,47,104,135,230,274,476,577], [2,47,104,135,233,274,476,577], [2,47,104,135,249,274,476,577]]

def C9_11 : List (List ℕ) := Q9_11.map decK

def M9_11 : List (List ℕ) := [[20], [36, 8], [20], [12], [68, 8], [68, 8], [68, 32], [68, 32], [136, 16], [24, 1, 64], [9], [80, 72], [68, 80, 36], [68, 36], [68, 16], [68, 8], [68, 8], [20, 36], [80, 68, 36], [68, 36], [12, 100], [72, 68], [68, 8], [8, 36, 1], [68, 36], [68, 1, 8], [72, 68, 36], [72, 68, 1], [72, 68], [72, 68]]

def Q9_12 : List (List ℕ) := [[2,47,104,135,253,274,476,577], [2,47,104,135,257,274,476,577], [2,47,104,135,264,274,476,577], [2,47,104,135,274,301,476,577], [2,47,104,135,274,318,476,577], [2,47,104,135,274,338,476,577], [2,47,104,135,274,352,476,577], [2,47,104,135,274,365,476,577], [2,47,104,135,274,384,476,577], [2,47,104,135,274,395,476,592], [2,47,104,135,274,395,476,600], [2,47,104,135,274,422,476,577], [2,47,104,135,274,435,476,577], [2,47,104,135,274,454,476,577], [2,47,104,135,274,463,476,577], [2,47,104,135,274,476,493,577], [2,47,104,135,274,476,511,577], [2,47,104,135,274,476,525,577], [2,47,104,135,274,476,539,577], [2,47,104,135,274,476,555,577], [2,47,104,135,274,476,572,577], [2,47,104,135,274,476,577,592], [2,47,104,135,274,476,577,600], [2,47,104,135,274,476,577,606], [2,47,104,135,274,476,577,609], [2,47,104,135,274,476,577,616], [2,47,104,135,274,476,577,625], [2,47,104,135,274,476,577,629], [2,47,104,135,274,476,592], [2,47,104,135,274,476,600]]

def C9_12 : List (List ℕ) := Q9_12.map decK

def M9_12 : List (List ℕ) := [[68, 8], [12, 1, 64], [68, 8], [72, 68], [72, 68], [68, 1, 8], [68, 20], [12, 20], [72, 68], [64, 8], [65, 8], [72, 68], [72, 68], [72, 68], [12, 84], [8, 20], [40, 1, 20], [36, 20], [36, 20], [40, 36, 12], [40, 36], [40, 36], [40, 36], [40, 36], [40, 36], [40, 36], [40, 36], [40, 36], [40, 36], [40, 36]]

def Q9_13 : List (List ℕ) := [[2,47,104,145,274,395,476,577], [2,47,104,145,274,476,577], [2,47,104,150,274,395,476,577], [2,47,104,169,274,395,476,577], [2,47,104,169,274,476,572,577], [2,47,104,169,274,476,577], [2,47,104,174,274,395,476,577], [2,47,104,174,274,395,476,592], [2,47,104,175,274,395,476,577], [2,47,104,175,274,395,476,600], [2,47,104,178,274,395,476,577], [2,47,104,184,217,274,476,577], [2,47,104,184,235,274,395,577], [2,47,104,184,252,274,476,577], [2,47,104,184,253,274,476,592], [2,47,104,184,253,274,476,600], [2,47,104,184,263,274,476,577], [2,47,104,184,265,395,476,577], [2,47,104,184,265,395,476,600], [2,47,104,184,274,292,476,577], [2,47,104,184,274,296,395,577], [2,47,104,184,274,303,395,577], [2,47,104,184,274,323,476,577], [2,47,104,184,274,339,395,577], [2,47,104,184,274,378,476,577], [2,47,104,184,274,381,476,577], [2,47,104,184,274,384,476,592], [2,47,104,184,274,384,476,600], [2,47,104,184,274,384,476,616], [2,47,104,184,274,386,476,577]]

def C9_13 : List (List ℕ) := Q9_13.map decK

def M9_13 : List (List ℕ) := [[68, 8], [36, 8], [68, 8], [68, 8], [36, 8], [52, 8], [68, 8], [64, 8], [68, 8], [65, 8], [68, 8], [68, 36], [20, 8], [68, 8], [68, 8], [68, 8], [68, 8], [68, 8], [64, 8], [68, 8], [36, 8], [36, 8], [68, 20], [36, 8], [84], [65, 8, 5], [68, 8], [65, 12], [68, 8], [68, 8]]

def Q9_14 : List (List ℕ) := [[2,47,104,184,274,386,476,592], [2,47,104,184,274,386,476,600], [2,47,104,184,274,387,476,577], [2,47,104,184,274,389,476,577], [2,47,104,184,274,392,476,577], [2,47,104,184,274,395,408,577], [2,47,104,184,274,395,441,577], [2,47,104,184,274,395,464,577], [2,47,104,184,274,395,464,600], [2,47,104,184,274,395,476,577], [2,47,104,184,274,395,476,581], [2,47,104,184,274,395,476,584], [2,47,104,184,274,395,476,585], [2,47,104,184,274,395,476,587], [2,47,104,184,274,395,476,590], [2,47,104,184,274,395,476,592], [2,47,104,184,274,395,476,595], [2,47,104,184,274,395,476,600], [2,47,104,184,274,395,476,614], [2,47,104,184,274,417,476,577], [2,47,104,184,274,449,476,577], [2,47,104,184,274,476,525,577], [2,47,104,184,274,476,551,577], [2,47,104,184,274,476,569,577], [2,47,104,184,274,476,572,577], [2,47,104,184,274,476,572,592], [2,47,104,184,274,476,572,600], [2,47,104,184,282,395,476,577], [2,47,104,184,299,395,476,577], [2,47,104,184,312,395,476,577]]

def C9_14 : List (List ℕ) := Q9_14.map decK

def M9_14 : List (List ℕ) := [[64, 8], [65, 8], [68, 8], [68, 8], [68, 8], [96, 12], [68, 8], [68, 8], [64, 8], [68, 8], [68, 8], [68, 8], [68, 8], [68, 8], [68, 8], [64, 8], [68, 8], [65, 8], [68, 8], [84], [84], [52], [36, 8], [36, 8], [52], [52], [33, 8], [68, 1, 20], [68, 8], [68, 8]]

def Q9_15 : List (List ℕ) := [[2,47,104,202,274,395,476,577], [2,47,104,210,274,395,476,577], [2,47,104,232,274,395,476,577], [2,47,104,242,274,395,476,577], [2,47,104,253,274,476,539,577], [2,47,104,274,344,395,476,577], [2,47,104,274,378,395,476,577], [2,47,104,274,378,476,539,577], [2,47,104,274,378,476,577], [2,47,104,274,384,476,539,577], [2,47,104,274,395,429,476,577], [2,47,104,274,395,476,525,577], [2,47,104,274,395,476,531,577], [2,47,104,274,395,476,539,592], [2,47,104,274,395,476,539,600], [2,47,104,274,476,525,577], [2,47,104,274,476,539,572,577], [2,47,184,274,395,412,476,577], [2,48,104,184,274,395,476,577], [2,49,104,184,274,395,476,577], [2,49,104,274,395,429,476,577], [2,50,104,184,274,395,476,577], [2,50,104,184,274,431,476,577], [2,51,104,184,274,395,476,577], [2,52,104,184,274,395,476,577], [2,53,104,184,274,395,476,577], [2,54,104,135,184,274,476,577], [2,54,104,135,274,395,476,577], [2,54,104,135,274,435,476,577], [2,54,104,135,274,476,577]]

def C9_15 : List (List ℕ) := Q9_15.map decK

def M9_15 : List (List ℕ) := [[68, 8], [68, 8], [68, 8], [68, 8], [36, 64], [68, 16], [68, 16], [36, 12], [48, 36], [36, 64], [68, 32], [68, 32], [36, 64], [32, 64], [33, 64], [20, 32], [20, 32], [17], [68, 8], [68, 32], [68, 16], [68, 8], [68, 8], [20], [68, 32], [68, 32], [68, 8], [68, 8], [68, 8], [40, 36]]

def Q9_16 : List (List ℕ) := [[2,54,104,184,274,395,476,577], [2,54,104,184,274,395,476,593], [2,54,104,184,274,395,476,600], [2,54,104,184,274,476,572,577], [2,54,104,274,395,476,539,577], [2,56,104,184,274,395,476,577], [2,56,104,184,274,449,476,577], [2,57,104,184,274,395,476,577], [2,58,104,184,274,395,476,577], [2,59,104,184,274,395,476,577], [2,60,104,135,184,274,476,577], [2,60,104,135,274,395,476,577], [2,60,104,135,274,454,476,577], [2,60,104,135,274,476,577], [2,60,104,150,274,395,476,577], [2,60,104,184,253,274,476,577], [2,60,104,184,274,384,476,577], [2,60,104,184,274,395,441,577], [2,60,104,184,274,395,476,577], [2,60,104,184,274,395,476,594], [2,60,104,184,274,395,476,600], [2,60,104,184,274,406,476,577], [2,60,104,184,274,422,476,577], [2,60,104,184,274,476,572,577], [2,60,104,274,395,476,539,577], [2,60,184,274,395,476,600], [2,61,104,184,274,395,476,577], [2,62,81,104,135,274,476,577], [2,62,104,135,274,476,577], [2,63,81,104,135,274,476,577]]

def C9_16 : List (List ℕ) := Q9_16.map decK

def M9_16 : List (List ℕ) := [[68, 32], [64, 32], [96], [36, 64], [36, 64], [68, 10], [68, 10], [68, 32], [68, 32], [68, 8], [68, 8, 66], [68, 10], [68, 10], [36, 12, 34], [68, 10], [66, 8, 5], [66, 12], [68, 10], [68, 10], [68, 10], [65, 12, 66], [68, 10], [66, 8], [36, 10], [36, 66], [34, 6], [68, 34], [65, 24], [36, 8], [24, 1, 64]]

def Q9_17 : List (List ℕ) := [[2,63,104,107,135,274,476,577], [2,63,104,122,135,274,577], [2,63,104,129,135,274,476,577], [2,63,104,135,154,274,577], [2,63,104,135,184,230,274,476,577], [2,63,104,135,184,274,395,476,600], [2,63,104,135,184,274,476,600], [2,63,104,135,225,274,476,577], [2,63,104,135,230,274,395,476,577], [2,63,104,135,230,274,476,577], [2,63,104,135,257,274,577], [2,63,104,135,274,318,476,577], [2,63,104,135,274,338,476,577], [2,63,104,135,274,365,577], [2,63,104,135,274,395,476,600], [2,63,104,135,274,463,577], [2,63,104,135,274,476,511,577], [2,63,104,135,274,476,525,577], [2,63,104,135,274,476,577,600], [2,63,104,135,274,476,595], [2,63,104,135,274,476,600], [2,63,104,135,274,511,577], [2,63,104,135,312,476,577], [2,63,104,141,274,476,577], [2,63,104,154,184,274,395,600], [2,63,104,169,274,476,577], [2,63,104,175,274,395,476,600], [2,63,104,184,230,274,395,476,577], [2,63,104,184,257,274,395,600], [2,63,104,184,265,395,476,600]]

def C9_17 : List (List ℕ) := Q9_17.map decK

def M9_17 : List (List ℕ) := [[68, 20], [20, 17, 5, 12], [68, 20], [12, 5, 9, 20], [132, 8], [12, 64], [12, 5], [68, 20, 12], [132, 8], [68, 12], [12, 5, 9], [12, 5, 68, 40], [68, 12], [12, 5, 9, 36], [12, 5], [12, 5, 9], [9], [36, 1], [12, 5], [12, 5, 9, 36], [12, 36], [12, 9, 5], [12, 5, 9, 36], [12, 5, 9, 36], [65, 20], [12, 5, 9, 36], [33, 68, 8], [4], [65, 12], [33, 68, 8]]

def Q9_18 : List (List ℕ) := [[2,63,104,184,274,308,395,577], [2,63,104,184,274,365,395,600], [2,63,104,184,274,386,476,600], [2,63,104,184,274,395,463,600], [2,63,104,184,274,395,464,600], [2,63,104,184,274,395,476,600], [2,63,104,184,274,395,497,577], [2,63,104,184,274,395,511,600], [2,63,104,184,274,417,476,600], [2,63,104,184,274,476,572,600], [2,63,104,184,312,395,476,600], [2,63,104,213,274,476,577], [2,63,104,225,274,476,577], [2,63,104,242,274,395,476,600], [2,63,104,274,378,476,577], [2,63,104,274,395,476,539,600], [2,63,104,274,476,525,577], [2,63,135,274,476,511,577], [2,63,184,274,308,395,577], [2,63,184,274,395,476,511,600], [2,67,104,135,184,274,476,577], [2,67,104,135,274,395,476,577], [2,67,104,135,274,476,525,577], [2,67,104,135,274,476,577], [2,67,104,184,274,395,476,577], [2,67,104,184,274,476,525,577], [2,67,104,274,395,476,525,577], [2,67,104,274,476,525,577], [2,68,104,184,274,395,476,577], [2,68,104,274,395,476,539,577]]

def C9_18 : List (List ℕ) := Q9_18.map decK

def M9_18 : List (List ℕ) := [[65, 8], [9, 68], [33, 68, 8], [33, 12], [33, 68, 8], [33, 68, 8], [33, 8], [33, 8], [33, 68, 8], [65, 68, 8], [33, 5, 8], [12, 5, 9, 36], [12, 9, 5], [9, 68, 32], [20, 5, 17, 36], [65, 68, 16], [36, 33], [36, 17, 33], [48, 17, 4], [17, 4], [68, 1, 36, 66], [68, 1, 20, 66], [36, 34, 1, 20], [36, 34, 12], [68, 1, 20, 66], [36, 1, 20, 34], [36, 1, 12, 34], [20, 18, 36], [68, 32], [32, 64]]

def Q9_19 : List (List ℕ) := [[2,69,104,184,274,395,476,577], [2,69,104,274,395,476,531,577], [2,70,104,184,274,395,476,577], [2,71,104,111,274,395,476,577], [2,71,104,135,184,274,476,577], [2,71,104,135,274,395,476,577], [2,71,104,135,274,476,539,577], [2,71,104,135,274,476,577], [2,71,104,154,184,274,395,577], [2,71,104,173,274,395,476,577], [2,71,104,184,274,378,476,577], [2,71,104,184,274,395,476,577], [2,71,104,184,274,395,476,597], [2,71,104,184,274,395,476,600], [2,71,104,184,274,476,572,577], [2,71,104,242,274,395,476,577], [2,71,104,249,274,395,476,577], [2,71,104,261,274,395,476,577], [2,71,104,274,378,395,476,577], [2,71,104,274,378,476,539,577], [2,71,104,274,378,476,577], [2,71,104,274,395,476,529,577], [2,71,104,274,395,476,539,577], [2,71,104,274,395,476,539,597], [2,71,104,274,395,476,539,600], [2,71,104,274,395,476,550,577], [2,71,104,274,476,539,572,577], [2,71,184,274,395,476,511,577], [2,71,184,274,395,476,600], [2,71,274,395,476,511,539,577]]

def C9_19 : List (List ℕ) := Q9_19.map decK

def M9_19 : List (List ℕ) := [[68, 32], [96, 20], [96, 68], [68, 34], [68, 10], [68, 8, 20, 66], [36, 10], [36, 10, 12, 34], [20, 10], [68, 34], [84, 34], [68, 34], [68, 34], [65, 36], [36, 66], [68, 34], [68], [68, 34], [68, 16, 12, 66], [36, 18], [36, 18, 20, 34], [36, 18], [36, 18], [36, 18], [33, 16], [36], [20, 66], [48], [34, 18], [24, 1]]

def Q9_20 : List (List ℕ) := [[2,71,274,395,476,539,600], [2,72,104,135,274,476,577], [2,72,104,184,274,395,476,600], [2,74,104,184,274,395,476,577], [2,74,104,274,395,476,539,577], [2,75,104,184,274,395,476,577], [2,75,104,184,274,476,572,577], [2,76,104,184,274,395,476,577], [2,76,104,184,274,476,565,577], [2,77,104,184,274,395,476,577], [2,78,104,135,184,274,476,577], [2,78,104,135,274,395,476,577], [2,78,104,135,274,476,572,577], [2,78,104,135,274,476,577], [2,78,104,169,184,274,476,577], [2,78,104,169,274,395,476,577], [2,78,104,169,274,476,572,577], [2,78,104,169,274,476,577], [2,78,104,184,253,274,476,577], [2,78,104,184,263,274,476,577], [2,78,104,184,274,365,395,577], [2,78,104,184,274,384,476,577], [2,78,104,184,274,395,476,577], [2,78,104,184,274,395,476,599], [2,78,104,184,274,395,476,600], [2,78,104,184,274,417,476,577], [2,78,104,184,274,422,476,577], [2,78,104,184,274,476,562,577], [2,78,104,184,274,476,572,577], [2,78,104,184,274,476,572,599]]

def C9_20 : List (List ℕ) := Q9_20.map decK

def M9_20 : List (List ℕ) := [[18, 10], [12, 40, 5, 9, 36], [68, 32], [68, 34], [36, 18], [68, 32], [32, 64], [68, 8], [96, 12], [72, 68], [68, 8, 36, 66], [68, 10], [36, 10], [36, 10, 12, 34], [68, 8, 36, 66], [84, 10], [36, 10], [36, 10, 12, 34], [68, 10], [68, 10], [68, 34], [68, 10], [68, 10], [68, 10], [65, 12], [68, 10], [68], [36, 10], [36, 10], [36, 10]]

def Q9_21 : List (List ℕ) := [[2,78,104,184,274,476,572,600], [2,78,104,184,274,476,574,577], [2,78,104,274,395,476,539,577], [2,78,104,274,476,539,572,577], [2,78,184,274,395,476,511,577], [2,78,184,274,395,476,600], [2,78,184,274,476,511,572,577], [2,78,184,274,476,572,600], [2,79,104,184,274,395,476,577], [2,79,104,184,274,476,572,577], [2,79,104,274,395,476,539,577], [2,80,104,184,274,395,476,577], [2,80,104,184,274,476,572,577], [2,81,104,107,135,274,476,577], [2,81,104,111,135,274,476,577], [2,81,104,120,274,395,476,577], [2,81,104,122,135,274,476,577], [2,81,104,129,135,274,476,577], [2,81,104,135,154,274,476,577], [2,81,104,135,173,274,476,577], [2,81,104,135,229,274,476,577], [2,81,104,135,230,274,476,577], [2,81,104,135,248,274,476,577], [2,81,104,135,249,274,476,577], [2,81,104,135,253,274,476,577], [2,81,104,135,257,274,476,577], [2,81,104,135,264,274,476,577], [2,81,104,135,274,317,476,577], [2,81,104,135,274,318,476,577], [2,81,104,135,274,338,476,577]]

def C9_21 : List (List ℕ) := Q9_21.map decK

def M9_21 : List (List ℕ) := [[33, 8], [36], [36, 66], [20, 34], [36], [34, 6], [20, 1], [18, 6], [68, 34], [36, 66], [36, 66], [68, 10], [36, 10], [68, 16, 36], [68, 16], [64, 32], [20, 1], [68, 16, 192, 36], [12, 1, 64], [192, 12], [68, 8, 36], [64, 1, 8], [12, 1], [12, 1], [68, 8], [9, 100], [68, 8, 192], [68, 8], [64, 8], [68, 1, 8]]

def Q9_22 : List (List ℕ) := [[2,81,104,135,274,352,476,577], [2,81,104,135,274,365,476,577], [2,81,104,135,274,384,476,577], [2,81,104,135,274,421,476,577], [2,81,104,135,274,422,476,577], [2,81,104,135,274,435,476,577], [2,81,104,135,274,454,476,577], [2,81,104,135,274,463,476,577], [2,81,104,135,274,476,506,577], [2,81,104,135,274,476,511,577], [2,81,104,135,274,476,525,577], [2,81,104,135,274,476,539,577], [2,81,104,135,274,476,555,577], [2,81,104,135,274,476,572,577], [2,81,104,135,274,476,577,600], [2,81,104,135,274,476,577,606], [2,81,104,135,274,476,577,609], [2,81,104,135,274,476,577,616], [2,81,104,135,274,476,577,625], [2,81,104,135,274,476,577,629], [2,81,104,135,274,476,600], [2,81,104,144,274,395,476,577], [2,81,104,145,274,395,476,577], [2,81,104,150,274,395,476,577], [2,81,104,169,184,274,476,577], [2,81,104,169,274,395,476,577], [2,81,104,169,274,476,572,577], [2,81,104,169,274,476,577], [2,81,104,175,274,395,476,577], [2,81,104,178,274,395,476,577]]

def C9_22 : List (List ℕ) := Q9_22.map decK

def M9_22 : List (List ℕ) := [[12, 1], [12, 1, 64], [192, 12], [12, 1], [12, 1], [12, 1], [12, 1], [12, 1, 64, 148], [12, 1, 32, 20], [8, 1, 32], [36, 1, 20], [36, 8], [12, 32], [36, 8], [33, 8], [32, 8], [12, 1], [32, 8], [12, 1], [12, 32], [36, 12], [68, 8], [64, 8], [68, 8], [12, 1], [84], [36, 8], [36, 72], [64, 32], [64, 32]]

def Q9_23 : List (List ℕ) := [[2,81,104,184,216,274,476,577], [2,81,104,184,217,274,476,577], [2,81,104,184,235,274,395,577], [2,81,104,184,265,395,476,577], [2,81,104,184,274,292,476,577], [2,81,104,184,274,303,395,577], [2,81,104,184,274,323,476,577], [2,81,104,184,274,339,395,577], [2,81,104,184,274,378,476,577], [2,81,104,184,274,386,476,577], [2,81,104,184,274,387,476,577], [2,81,104,184,274,395,408,577], [2,81,104,184,274,395,441,577], [2,81,104,184,274,395,464,577], [2,81,104,184,274,395,476,577], [2,81,104,184,274,395,476,595], [2,81,104,184,274,405,476,577], [2,81,104,184,274,406,476,577], [2,81,104,184,274,416,476,577], [2,81,104,184,274,417,476,577], [2,81,104,184,274,431,476,577], [2,81,104,184,274,449,476,577], [2,81,104,184,274,476,525,577], [2,81,104,184,274,476,565,577], [2,81,104,184,311,395,476,577], [2,81,104,184,312,395,476,577], [2,81,104,209,274,395,476,577], [2,81,104,210,274,395,476,577], [2,81,104,241,274,395,476,577], [2,81,104,242,274,395,476,577]]

def C9_23 : List (List ℕ) := Q9_23.map decK

def M9_23 : List (List ℕ) := [[68, 16], [64, 16], [16, 64], [64, 32], [64, 32], [32, 64], [68, 32], [32, 64], [84], [64, 32], [64, 32], [64, 32], [64, 32], [192, 32], [64, 32], [20], [64, 32], [64, 32], [64, 32], [64, 32], [64, 32], [64, 32], [68, 32], [32, 64], [64, 32], [64, 32], [64, 32], [64, 32], [64, 32], [64, 32]]

def Q9_24 : List (List ℕ) := [[2,81,104,274,344,395,476,577], [2,81,104,274,378,395,476,577], [2,81,104,274,378,476,539,577], [2,81,104,274,378,476,577], [2,81,104,274,395,429,476,577], [2,81,104,274,395,476,525,577], [2,81,104,274,395,476,531,577], [2,81,104,274,476,525,577], [2,81,104,274,476,539,572,577], [2,81,135,274,476,577,600], [2,81,184,274,395,476,497,577], [2,83,104,184,274,395,476,577], [2,85,104,135,184,274,476,577], [2,85,104,135,274,395,476,577], [2,85,104,135,274,476,577], [2,85,104,135,274,476,577,606], [2,85,104,184,274,395,476,577], [2,86,104,184,274,395,476,577], [2,88,104,135,184,274,476,577], [2,88,104,135,274,395,476,577], [2,88,104,135,274,476,577], [2,88,104,135,274,476,577,609], [2,88,104,173,274,395,476,577], [2,88,104,184,274,387,476,577], [2,88,104,184,274,395,476,577], [2,88,104,184,274,395,476,584], [2,88,104,184,274,395,476,600], [2,88,104,184,274,476,572,577], [2,88,104,274,395,476,539,577], [2,89,104,184,274,395,476,577]]

def C9_24 : List (List ℕ) := Q9_24.map decK

def M9_24 : List (List ℕ) := [[64, 32], [20, 1], [36, 16], [36, 80], [64, 32], [68, 32], [32, 64], [20, 96], [16, 64], [48, 36], [128], [68, 32], [72, 68], [72, 68], [36, 10, 34], [40, 36, 34], [68, 32], [68, 32], [68, 8], [72, 68], [36, 10, 34], [36, 10], [64, 32], [68, 32], [68, 32], [64, 32], [72], [36, 64], [36, 64], [68, 32]]

def Q9_25 : List (List ℕ) := [[2,90,104,184,274,395,476,577], [2,90,104,184,274,395,476,614], [2,91,104,135,184,274,476,577], [2,91,104,135,274,395,476,577], [2,91,104,135,274,476,577], [2,91,104,135,274,476,577,616], [2,91,104,184,264,395,476,577], [2,91,104,184,274,395,476,577], [2,91,104,184,274,395,476,587], [2,91,104,184,274,395,476,600], [2,91,104,184,274,476,572,577], [2,91,104,274,395,476,539,577], [2,93,104,184,274,395,476,577], [2,94,104,184,274,395,476,577], [2,96,104,135,184,274,476,577], [2,96,104,135,274,395,476,577], [2,96,104,135,274,476,577], [2,96,104,135,274,476,577,625], [2,96,104,178,274,395,476,577], [2,96,104,184,274,384,476,577], [2,96,104,184,274,395,476,577], [2,96,104,184,274,395,476,592], [2,96,104,184,274,395,476,600], [2,96,104,184,274,476,572,577], [2,96,104,274,395,476,539,577], [2,97,104,184,274,395,476,577], [2,98,104,184,274,395,476,577], [2,99,104,135,184,274,476,577], [2,99,104,135,274,395,476,577], [2,99,104,135,274,476,577]]

def C9_25 : List (List ℕ) := Q9_25.map decK

def M9_25 : List (List ℕ) := [[68, 32], [64, 32], [12, 1], [12, 1], [36, 10, 34], [34, 12], [64, 32], [68, 32], [64, 32], [65, 32], [36, 64], [36, 64], [68, 34], [68, 32], [72, 68], [68, 8], [36, 10, 34], [36, 10], [68, 32], [64, 32], [68, 32], [64, 32], [96], [36, 64], [36, 64], [68, 32], [68, 34], [72, 68], [72, 68], [40, 36, 34, 12]]

def Q9_26 : List (List ℕ) := [[2,99,104,135,274,476,577,629], [2,99,104,184,274,395,463,577], [2,99,104,184,274,395,476,577], [2,99,104,184,274,395,476,595], [2,99,104,184,274,395,476,600], [2,99,104,184,274,476,572,577], [2,99,104,274,395,476,539,577], [2,101,104,184,274,395,476,577], [2,101,104,274,395,476,539,577], [2,102,104,184,274,395,476,577], [2,103,104,184,274,395,476,577], [2,103,104,184,274,476,572,577], [2,104,105,107,135,274,476,577], [2,104,105,135,274,476,577], [2,104,106,135,274,476,577], [2,104,107,122,135,274,476,577], [2,104,107,135,154,274,476,577], [2,104,107,135,184,274,476,511,577], [2,104,107,135,257,274,476,577], [2,104,107,135,274,365,476,577], [2,104,107,135,274,395,476,511,577], [2,104,107,135,274,463,476,577], [2,104,107,135,274,476,511,577], [2,104,107,135,274,476,577], [2,104,107,135,274,476,600], [2,104,107,135,338,476,577], [2,104,107,184,274,395,476,511,577], [2,104,107,274,338,476,577], [2,104,107,274,476,525,577], [2,104,108,135,274,476,577]]

def C9_26 : List (List ℕ) := Q9_26.map decK

def M9_26 : List (List ℕ) := [[40, 36, 34], [160], [96, 68], [96], [33, 64], [40, 68], [48, 68], [68, 34], [36, 66], [96, 68], [68, 34], [36, 66], [35, 66], [10, 3, 18], [34, 10], [18, 66, 34], [66, 10, 34], [34], [66, 18, 10], [66, 10, 18], [18], [66, 18, 10], [10, 34, 18], [34, 10], [34, 3, 10], [34, 3], [18], [34, 3], [18], [10, 3, 34, 18]]

def Q9_27 : List (List ℕ) := [[2,104,109,169,274,476,577], [2,104,110,135,274,476,577], [2,104,111,135,274,395,476,511,577], [2,104,111,135,274,476,511,577], [2,104,111,135,274,476,600], [2,104,111,135,338,476,577], [2,104,111,159,274,395,476,577], [2,104,111,169,274,476,577], [2,104,111,274,323,476,577], [2,104,111,274,378,476,577], [2,104,111,274,395,476,485,577], [2,104,111,274,476,525,577], [2,104,114,120,274,476,577], [2,104,114,135,274,476,577], [2,104,114,184,274,476,577], [2,104,114,274,292,476,577], [2,104,114,274,318,476,577], [2,104,114,274,395,476,577], [2,104,114,274,476,577], [2,104,115,274,395,476,577], [2,104,116,274,395,476,577], [2,104,117,184,274,395,476,577], [2,104,119,274,395,476,577], [2,104,120,135,274,476,577], [2,104,120,274,292,476,577], [2,104,120,274,303,395,577], [2,104,120,274,395,476,511,577], [2,104,120,274,395,476,577], [2,104,120,274,395,476,600], [2,104,120,274,476,572,577]]

def C9_27 : List (List ℕ) := Q9_27.map decK

def M9_27 : List (List ℕ) := [[34, 10], [34, 10], [18, 1, 8], [10, 1, 34, 18], [34, 10], [34, 3], [18, 32, 3], [34, 10], [34, 16], [34, 16], [10, 16, 3], [18, 32], [34, 6], [34, 10, 6], [34, 6], [34, 6], [34, 12, 3, 6], [34, 6], [18, 6], [34, 4], [34, 4], [34, 18], [34, 16], [34, 10], [34, 16], [18, 32], [6, 1, 16], [34, 16], [34, 24, 3], [18, 32]]

def Q9_28 : List (List ℕ) := [[2,104,121,129,135,274,476,577], [2,104,121,135,274,476,577], [2,104,122,129,135,274,476,577], [2,104,122,135,223,274,476,577], [2,104,122,135,230,274,476,577], [2,104,122,135,257,274,577], [2,104,122,135,274,318,476,577], [2,104,122,135,274,338,476,577], [2,104,122,135,274,476,511,577], [2,104,122,135,274,476,525,577], [2,104,122,135,274,476,577], [2,104,122,135,274,476,600], [2,104,122,135,274,525,577], [2,104,122,274,476,525,577], [2,104,126,135,184,274,476,511,577], [2,104,126,135,184,274,476,577], [2,104,126,135,274,395,476,511,577], [2,104,126,135,274,395,476,577], [2,104,126,135,274,476,511,577], [2,104,126,135,274,476,577], [2,104,126,184,274,395,476,511,577], [2,104,126,184,274,395,476,577], [2,104,127,135,274,476,577], [2,104,129,135,154,274,476,577], [2,104,129,135,184,274,476,511,577], [2,104,129,135,257,274,476,577], [2,104,129,135,274,365,476,577], [2,104,129,135,274,395,476,511,577], [2,104,129,135,274,463,476,577], [2,104,129,135,274,476,511,577]]

def C9_28 : List (List ℕ) := Q9_28.map decK

def M9_28 : List (List ℕ) := [[34, 130], [10, 3, 18], [18, 66, 34], [24, 34, 112, 10], [10, 64], [10, 18], [10, 66, 3], [3, 10], [10, 1, 18], [18], [10, 3, 18], [10, 3], [10, 4], [34, 16], [34], [34, 8], [18], [18, 8], [8, 34, 18], [18, 10, 34], [64], [18, 32], [34, 10, 3], [10, 66, 34], [34], [66, 10], [10, 66, 18], [18], [66, 18, 130, 10], [18, 8, 34, 4]]

def Q9_29 : List (List ℕ) := [[2,104,129,135,274,476,577], [2,104,129,135,274,476,600], [2,104,129,135,274,476,606], [2,104,129,135,274,476,616], [2,104,129,184,274,395,476,511,577], [2,104,129,274,338,476,577], [2,104,129,274,476,525,577], [2,104,129,274,476,577,606], [2,104,130,135,274,476,577], [2,104,130,135,274,476,600], [2,104,130,175,274,476,577], [2,104,130,175,274,476,600], [2,104,130,184,274,476,577], [2,104,130,184,274,476,600], [2,104,130,274,386,476,577], [2,104,130,274,386,476,600], [2,104,130,274,395,476,577], [2,104,130,274,395,476,600], [2,104,130,274,476,577], [2,104,130,274,476,577,600], [2,104,130,274,476,600], [2,104,131,135,274,476,577], [2,104,133,135,274,476,577], [2,104,135,145,274,476,577], [2,104,135,150,274,476,577], [2,104,135,153,274,476,577], [2,104,135,154,169,274,476,577], [2,104,135,154,230,274,476,577], [2,104,135,154,239,274,476,577], [2,104,135,154,257,274,577]]

def C9_29 : List (List ℕ) := Q9_29.map decK

def M9_29 : List (List ℕ) := [[34, 10], [34, 3, 10], [34], [34], [18], [34, 3], [18], [18, 4], [34, 10, 6], [34, 3, 10, 6], [34, 6], [6, 34], [34, 6], [6, 34], [34, 6], [6, 34], [34, 6], [6, 34], [18, 6], [6, 18, 17], [18, 6], [34, 10], [34, 10], [34, 6], [34, 6], [6, 3, 34, 18], [34, 18, 10], [66, 6], [6, 1, 20, 34], [6, 3, 18]]

def Q9_30 : List (List ℕ) := [[2,104,135,154,274,318,476,577], [2,104,135,154,274,338,476,577], [2,104,135,154,274,476,511,577], [2,104,135,154,274,476,525,577], [2,104,135,154,274,476,600], [2,104,135,154,274,525,577], [2,104,135,159,184,274,476,577], [2,104,135,159,274,395,476,511,577], [2,104,135,159,274,395,476,577], [2,104,135,159,274,476,511,577], [2,104,135,159,274,476,577], [2,104,135,160,274,476,577], [2,104,135,169,274,476,577], [2,104,135,173,274,395,476,511,577], [2,104,135,173,274,476,511,577], [2,104,135,173,274,476,600], [2,104,135,173,274,476,606], [2,104,135,173,274,476,616], [2,104,135,175,274,476,577], [2,104,135,175,274,476,600], [2,104,135,176,274,476,577], [2,104,135,178,274,476,577], [2,104,135,181,274,476,577], [2,104,135,184,219,274,577], [2,104,135,184,223,274,395,476,577], [2,104,135,184,223,274,476,577], [2,104,135,184,230,274,476,511,577], [2,104,135,184,235,274,577], [2,104,135,184,239,274,395,476,577], [2,104,135,184,239,274,476,577]]

def C9_30 : List (List ℕ) := Q9_30.map decK

def M9_30 : List (List ℕ) := [[6, 66, 3], [66, 6, 3], [6, 1, 18], [34, 18], [6, 3, 34], [10, 6], [6, 34], [18, 1, 4], [18, 66, 4], [4, 1, 18], [6, 18, 34], [34, 6], [50, 6], [18, 1, 4], [6, 1, 18], [34, 6], [34, 4], [34, 4], [34, 6], [34, 6], [34, 6], [34, 6], [34, 6], [18, 6], [34, 4, 64], [6, 1, 34], [68, 2], [18, 6], [34, 4], [6, 1, 34]]

def Q9_31 : List (List ℕ) := [[2,104,135,184,253,274,476,511,577], [2,104,135,184,257,338,476,577], [2,104,135,184,265,476,577], [2,104,135,184,265,476,600], [2,104,135,184,274,303,577], [2,104,135,184,274,308,395,476,577], [2,104,135,184,274,308,476,577], [2,104,135,184,274,327,577], [2,104,135,184,274,338,476,511,577], [2,104,135,184,274,339,577], [2,104,135,184,274,370,476,511,577], [2,104,135,184,274,370,476,577], [2,104,135,184,274,384,476,511,577], [2,104,135,184,274,395,412,476,577], [2,104,135,184,274,395,476,497,577], [2,104,135,184,274,395,476,511,600], [2,104,135,184,274,408,577], [2,104,135,184,274,412,476,577], [2,104,135,184,274,422,476,511,577], [2,104,135,184,274,441,577], [2,104,135,184,274,454,476,511,577], [2,104,135,184,274,464,577], [2,104,135,184,274,464,600], [2,104,135,184,274,476,481,577], [2,104,135,184,274,476,485,577], [2,104,135,184,274,476,493,577], [2,104,135,184,274,476,496,577], [2,104,135,184,274,476,497,577], [2,104,135,184,274,476,506,577], [2,104,135,184,274,476,511,525,577]]

def C9_31 : List (List ℕ) := Q9_31.map decK

def M9_31 : List (List ℕ) := [[34, 1, 4], [18], [34, 6], [6, 34], [34, 6], [18, 32, 4], [6, 1, 36, 18], [34, 6], [6], [34, 6], [18, 1, 4], [18, 66, 4], [18, 1, 4], [18, 4], [18, 4], [64, 4], [34, 6], [6, 1, 18], [18, 4], [34, 6], [18, 4], [34, 6], [34, 6], [18, 34, 4], [6, 18], [18, 34, 4], [6, 1], [6, 1, 18], [6, 1], [18, 32, 4]]

def Q9_32 : List (List ℕ) := [[2,104,135,184,274,476,511,549,577], [2,104,135,184,274,476,511,572,577], [2,104,135,184,274,476,511,574,577], [2,104,135,184,274,476,511,600], [2,104,135,184,274,476,577], [2,104,135,184,274,476,581], [2,104,135,184,274,476,584], [2,104,135,184,274,476,587], [2,104,135,184,274,476,592], [2,104,135,184,274,476,595], [2,104,135,184,274,476,614], [2,104,135,184,282,476,577], [2,104,135,184,312,476,577], [2,104,135,185,274,476,577], [2,104,135,186,274,476,577], [2,104,135,190,274,476,577], [2,104,135,193,274,476,577], [2,104,135,201,274,476,577], [2,104,135,210,274,476,577], [2,104,135,217,274,476,577], [2,104,135,219,230,274,476,577], [2,104,135,219,230,274,577], [2,104,135,219,274,395,577], [2,104,135,219,274,476,577], [2,104,135,219,274,577], [2,104,135,223,274,395,476,577], [2,104,135,223,274,476,577], [2,104,135,225,274,476,577], [2,104,135,227,274,476,577], [2,104,135,228,274,476,577]]

def C9_32 : List (List ℕ) := Q9_32.map decK

def M9_32 : List (List ℕ) := [[32, 4], [18, 32, 4], [18, 4], [5, 34], [34, 6], [34, 6], [34, 6], [34, 6], [34, 6], [6, 34], [34, 6], [34, 3], [6, 34], [34, 6], [34, 6], [34, 33, 3, 6], [34, 20, 3, 6], [34, 3, 10, 6], [6, 34], [34, 6], [10, 1, 66], [10, 9], [10, 6], [6, 3, 34, 10], [10, 6], [6, 1, 18], [6, 34, 12], [34, 3, 10, 6], [34, 6], [34, 33, 3, 6]]

def Q9_33 : List (List ℕ) := [[2,104,135,229,274,476,577], [2,104,135,230,257,274,476,577], [2,104,135,230,274,365,476,577], [2,104,135,230,274,395,476,511,577], [2,104,135,230,274,463,476,577], [2,104,135,230,274,476,511,577], [2,104,135,230,274,476,577], [2,104,135,230,274,476,600], [2,104,135,233,274,476,577], [2,104,135,235,249,274,577], [2,104,135,235,274,395,577], [2,104,135,235,274,476,577], [2,104,135,235,274,577], [2,104,135,239,274,395,476,577], [2,104,135,239,274,476,577], [2,104,135,242,274,476,577], [2,104,135,246,274,476,577], [2,104,135,247,274,476,577], [2,104,135,248,274,476,577], [2,104,135,249,274,395,476,511,577], [2,104,135,249,274,476,511,577], [2,104,135,249,274,476,577], [2,104,135,249,274,476,600], [2,104,135,250,274,476,577], [2,104,135,252,274,476,577], [2,104,135,253,274,476,511,577], [2,104,135,253,274,476,600], [2,104,135,253,338,476,577], [2,104,135,254,274,476,577], [2,104,135,255,274,476,577]]

def C9_33 : List (List ℕ) := Q9_33.map decK

def M9_33 : List (List ℕ) := [[34, 6], [66, 6], [66, 6], [68, 2], [6, 66], [34, 4], [34, 33, 3, 6], [34, 3, 33, 6], [34, 6], [10, 4], [10, 6], [6, 3, 34, 18, 10], [10, 6], [6, 1, 18], [6, 34, 36], [6, 34], [34, 6], [34, 6, 33], [34, 6], [18, 4], [6, 1, 18], [6, 34], [6, 34], [6, 3, 34, 18], [34, 6], [6, 1, 34, 18], [34, 6], [34, 3], [34, 6], [34, 6]]

def Q9_34 : List (List ℕ) := [[2,104,135,256,274,476,577], [2,104,135,257,274,308,476,577], [2,104,135,257,274,318,476,577], [2,104,135,257,274,331,476,577], [2,104,135,257,274,338,476,577], [2,104,135,257,274,365,577], [2,104,135,257,274,476,511,577], [2,104,135,257,274,476,525,577], [2,104,135,257,274,476,600], [2,104,135,257,274,476,614], [2,104,135,257,274,555,577], [2,104,135,257,338,395,476,577], [2,104,135,257,338,476,577], [2,104,135,257,476,555,577], [2,104,135,259,274,476,511,577], [2,104,135,259,274,476,577], [2,104,135,260,274,476,577], [2,104,135,261,274,476,577], [2,104,135,263,274,476,577], [2,104,135,264,274,476,511,577], [2,104,135,264,274,476,600], [2,104,135,264,274,476,616], [2,104,135,264,338,476,577], [2,104,135,264,476,555,577], [2,104,135,264,476,577,616], [2,104,135,265,274,476,577], [2,104,135,265,274,476,600], [2,104,135,265,395,476,577], [2,104,135,265,395,476,600], [2,104,135,265,476,577]]

def C9_34 : List (List ℕ) := Q9_34.map decK

def M9_34 : List (List ℕ) := [[6, 3, 34], [6, 1, 36], [6, 66, 3], [66, 34, 6], [66, 6], [6, 3, 10], [5, 2], [34], [6, 3, 34], [6, 3, 34], [10, 6], [10], [10], [6, 3], [6, 1], [6, 3, 34], [34, 6], [34, 6], [34, 6], [6, 1, 34], [34, 6], [34, 4], [34, 3], [18, 6], [18, 4], [34, 6], [34, 6], [34, 6], [6, 34], [18, 6]]

def Q9_35 : List (List ℕ) := [[2,104,135,265,476,577,600], [2,104,135,265,476,600], [2,104,135,266,274,476,577], [2,104,135,267,274,476,577], [2,104,135,270,274,476,577], [2,104,135,272,274,476,577], [2,104,135,274,282,476,577], [2,104,135,274,288,476,577], [2,104,135,274,292,476,577], [2,104,135,274,295,476,577], [2,104,135,274,301,476,577], [2,104,135,274,303,318,476,577], [2,104,135,274,303,318,577], [2,104,135,274,303,395,577], [2,104,135,274,303,476,577], [2,104,135,274,303,577], [2,104,135,274,308,395,476,577], [2,104,135,274,308,476,577], [2,104,135,274,312,476,577], [2,104,135,274,315,476,577], [2,104,135,274,316,476,577], [2,104,135,274,317,476,577], [2,104,135,274,318,365,476,577], [2,104,135,274,318,463,476,577], [2,104,135,274,318,476,511,577], [2,104,135,274,318,476,600], [2,104,135,274,323,476,577], [2,104,135,274,326,476,577], [2,104,135,274,327,338,476,577], [2,104,135,274,327,338,577]]

def C9_35 : List (List ℕ) := Q9_35.map decK

def M9_35 : List (List ℕ) := [[18, 6, 17], [18, 6], [34, 6], [34, 6], [34, 6], [34, 6], [34, 3, 6], [34, 6, 3], [34, 6], [34, 20, 3, 6], [34, 6, 3], [6, 66, 18, 3], [18, 36], [18, 6], [6, 3, 34, 18], [18, 6], [6, 1, 20, 10], [6, 20, 34], [34, 6], [34, 6], [34, 20, 33, 3, 6], [34, 6], [6, 66, 3], [6, 66, 3], [6, 1, 20, 34], [34, 12, 3, 6], [34, 6], [34, 6], [18, 66], [18]]

def Q9_36 : List (List ℕ) := [[2,104,135,274,327,395,577], [2,104,135,274,327,476,577], [2,104,135,274,327,577], [2,104,135,274,331,476,577], [2,104,135,274,333,476,577], [2,104,135,274,335,476,577], [2,104,135,274,336,476,577], [2,104,135,274,337,476,577], [2,104,135,274,338,365,476,577], [2,104,135,274,338,395,476,511,577], [2,104,135,274,338,463,476,577], [2,104,135,274,338,476,511,577], [2,104,135,274,338,476,577], [2,104,135,274,338,476,600], [2,104,135,274,339,352,577], [2,104,135,274,339,395,577], [2,104,135,274,339,476,577], [2,104,135,274,339,577], [2,104,135,274,344,476,577], [2,104,135,274,346,476,577], [2,104,135,274,349,476,577], [2,104,135,274,350,476,577], [2,104,135,274,351,476,577], [2,104,135,274,352,395,476,511,577], [2,104,135,274,352,476,511,577], [2,104,135,274,352,476,577], [2,104,135,274,352,476,600], [2,104,135,274,359,476,577], [2,104,135,274,363,476,577], [2,104,135,274,364,476,577]]

def C9_36 : List (List ℕ) := Q9_36.map decK

def M9_36 : List (List ℕ) := [[18, 6], [6, 3, 34, 18], [18, 6], [34, 3, 6], [34, 6], [34, 6], [34, 6], [34, 6], [66, 6, 3], [6], [66, 6], [6, 34], [34, 3, 6], [34, 3, 33, 6], [18, 4], [18, 6], [6, 3, 34, 18, 10], [18, 6], [6, 34], [34, 6], [34, 6], [34, 6], [34, 6], [10, 4], [6, 1, 10], [6, 34], [6, 34, 33], [6, 34], [6, 34], [6, 3, 34, 10]]

def Q9_37 : List (List ℕ) := [[2,104,135,274,365,378,476,577], [2,104,135,274,365,412,476,577], [2,104,135,274,365,476,511,577], [2,104,135,274,365,476,525,577], [2,104,135,274,365,476,600], [2,104,135,274,365,525,577], [2,104,135,274,370,395,476,577], [2,104,135,274,370,476,511,577], [2,104,135,274,370,476,577], [2,104,135,274,378,476,577], [2,104,135,274,381,476,577], [2,104,135,274,384,476,511,577], [2,104,135,274,384,476,600], [2,104,135,274,384,476,606], [2,104,135,274,384,476,616], [2,104,135,274,386,476,577], [2,104,135,274,386,476,600], [2,104,135,274,387,476,577], [2,104,135,274,389,476,577], [2,104,135,274,392,476,577], [2,104,135,274,395,408,577], [2,104,135,274,395,412,476,577], [2,104,135,274,395,441,577], [2,104,135,274,395,464,577], [2,104,135,274,395,464,600], [2,104,135,274,395,476,481,577], [2,104,135,274,395,476,485,577], [2,104,135,274,395,476,493,577], [2,104,135,274,395,476,496,577], [2,104,135,274,395,476,497,577]]

def C9_37 : List (List ℕ) := Q9_37.map decK

def M9_37 : List (List ℕ) := [[34, 10, 18], [6, 1, 36, 10], [6, 1, 10], [34, 10], [6, 3, 34], [18, 6], [6, 10], [4, 1, 10], [6, 10, 34], [42, 6], [34, 6], [6, 1, 10], [34, 6], [34, 4], [34, 4], [34, 6], [34, 6], [34, 6], [34, 6], [34, 6], [34, 6], [6, 1, 10], [34, 6], [34, 6], [34, 6], [10, 34, 4], [10, 34, 4], [6, 10], [6, 1], [6, 1, 10]]

def Q9_38 : List (List ℕ) := [[2,104,135,274,395,476,506,577], [2,104,135,274,395,476,511,525,577], [2,104,135,274,395,476,511,539,577], [2,104,135,274,395,476,511,549,577], [2,104,135,274,395,476,511,550,577], [2,104,135,274,395,476,511,600], [2,104,135,274,395,476,577], [2,104,135,274,395,476,581], [2,104,135,274,395,476,584], [2,104,135,274,395,476,587], [2,104,135,274,395,476,592], [2,104,135,274,395,476,595], [2,104,135,274,395,476,614], [2,104,135,274,399,476,577], [2,104,135,274,406,476,577], [2,104,135,274,408,422,577], [2,104,135,274,408,476,577], [2,104,135,274,408,577], [2,104,135,274,412,476,577], [2,104,135,274,417,476,577], [2,104,135,274,419,476,577], [2,104,135,274,420,476,577], [2,104,135,274,421,476,577], [2,104,135,274,422,476,511,577], [2,104,135,274,422,476,577], [2,104,135,274,422,476,600], [2,104,135,274,424,476,577], [2,104,135,274,425,476,577], [2,104,135,274,429,476,577], [2,104,135,274,431,476,577]]

def C9_38 : List (List ℕ) := Q9_38.map decK

def M9_38 : List (List ℕ) := [[6, 1], [10, 32, 4], [10, 32, 4], [32, 4], [10, 4], [5, 34], [34, 6], [34, 6], [34, 6], [34, 6], [34, 6], [6, 34], [34, 6], [34, 6], [6, 34], [18, 4], [6, 3, 34, 18, 10], [18, 6], [6, 34, 36], [6, 34], [34, 6], [34, 6, 33], [34, 6], [6, 1, 10], [6, 34], [6, 34], [34, 6], [6, 3, 34, 10], [34, 6], [34, 6]]

def Q9_39 : List (List ℕ) := [[2,104,135,274,432,476,577], [2,104,135,274,433,476,577], [2,104,135,274,434,476,577], [2,104,135,274,435,476,511,577], [2,104,135,274,435,476,600], [2,104,135,274,440,476,577], [2,104,135,274,441,454,577], [2,104,135,274,441,476,577], [2,104,135,274,441,577], [2,104,135,274,446,476,577], [2,104,135,274,449,476,577], [2,104,135,274,451,476,577], [2,104,135,274,452,476,577], [2,104,135,274,453,476,577], [2,104,135,274,454,476,511,577], [2,104,135,274,454,476,577], [2,104,135,274,454,476,600], [2,104,135,274,458,476,577], [2,104,135,274,462,476,577], [2,104,135,274,463,476,497,577], [2,104,135,274,463,476,511,577], [2,104,135,274,463,476,518,577], [2,104,135,274,463,476,525,577], [2,104,135,274,463,476,600], [2,104,135,274,463,476,629], [2,104,135,274,463,577,629], [2,104,135,274,464,476,577], [2,104,135,274,464,476,600], [2,104,135,274,464,577], [2,104,135,274,464,577,600]]

def C9_39 : List (List ℕ) := Q9_39.map decK

def M9_39 : List (List ℕ) := [[34, 6], [34, 6], [34, 6], [6, 1, 10], [6, 34], [6, 34], [18, 4], [6, 3, 34, 18, 10], [18, 6], [34, 6], [6, 34], [34, 6], [34, 6], [34, 6], [6, 1, 10], [6, 34], [6, 34, 33], [6, 34], [6, 34], [6, 1, 68, 10], [6, 1, 10], [66, 10], [34, 10], [6, 3, 34], [34, 4], [34, 16], [6, 3, 34, 18, 10], [6, 3, 34, 18], [18, 6], [18, 5, 6]]

def Q9_40 : List (List ℕ) := [[2,104,135,274,464,600], [2,104,135,274,465,476,577], [2,104,135,274,466,476,577], [2,104,135,274,469,476,577], [2,104,135,274,473,476,577], [2,104,135,274,476,481,577], [2,104,135,274,476,485,577], [2,104,135,274,476,486,577], [2,104,135,274,476,493,577], [2,104,135,274,476,496,511,577], [2,104,135,274,476,496,577], [2,104,135,274,476,497,577], [2,104,135,274,476,506,577], [2,104,135,274,476,511,525,577], [2,104,135,274,476,511,539,577], [2,104,135,274,476,511,549,577], [2,104,135,274,476,511,550,577], [2,104,135,274,476,511,555,577], [2,104,135,274,476,511,558,577], [2,104,135,274,476,511,572,577], [2,104,135,274,476,511,574,577], [2,104,135,274,476,511,577,600], [2,104,135,274,476,511,577,606], [2,104,135,274,476,511,577,609], [2,104,135,274,476,511,577,616], [2,104,135,274,476,511,577,625], [2,104,135,274,476,511,577,629], [2,104,135,274,476,511,577,630], [2,104,135,274,476,511,600], [2,104,135,274,476,512,577]]

def C9_40 : List (List ℕ) := Q9_40.map decK

def M9_40 : List (List ℕ) := [[18, 6], [6, 3, 34, 18, 10], [6, 3, 34, 18, 10], [6, 3, 34, 10], [6, 3, 34, 18, 10], [10, 18, 6], [6, 10, 18], [6, 3, 18], [6, 10, 18], [6, 1, 10], [6, 26], [6, 36, 18], [6, 74, 18], [10, 64, 18, 32, 4], [6, 1, 10], [18, 4], [20, 1, 10], [6, 36, 1, 18], [6, 1], [6, 1, 10], [20, 1, 10], [6, 1], [6, 1, 10], [6, 1, 10], [6, 1], [6, 1, 10], [20, 26, 1], [5, 18], [6, 18], [18, 3, 6]]

def Q9_41 : List (List ℕ) := [[2,104,135,274,476,513,577], [2,104,135,274,476,516,577], [2,104,135,274,476,518,577], [2,104,135,274,476,523,577], [2,104,135,274,476,525,577], [2,104,135,274,476,525,600], [2,104,135,274,476,529,577], [2,104,135,274,476,531,577], [2,104,135,274,476,536,577], [2,104,135,274,476,539,577], [2,104,135,274,476,539,600], [2,104,135,274,476,549,577], [2,104,135,274,476,550,577], [2,104,135,274,476,551,577], [2,104,135,274,476,552,577], [2,104,135,274,476,553,577], [2,104,135,274,476,554,577], [2,104,135,274,476,555,600], [2,104,135,274,476,558,577], [2,104,135,274,476,560,577], [2,104,135,274,476,561,577], [2,104,135,274,476,562,577], [2,104,135,274,476,565,577], [2,104,135,274,476,569,577], [2,104,135,274,476,572,577], [2,104,135,274,476,572,600], [2,104,135,274,476,574,577], [2,104,135,274,476,575,577], [2,104,135,274,476,576,577], [2,104,135,274,476,577]]

def C9_41 : List (List ℕ) := Q9_41.map decK

def M9_41 : List (List ℕ) := [[18, 6], [26, 6], [26, 6], [18, 3], [18, 3], [18, 3, 17], [18, 6], [18, 6], [18, 6], [18, 4], [18, 5, 3], [18], [18, 4], [18, 6], [18, 6], [18, 6], [18, 6], [18, 6], [18, 4], [18], [18, 4], [18, 6], [18, 6], [18, 6], [18, 4], [18, 5, 3], [18, 4], [18, 4], [18, 4], [18, 6]]

def Q9_42 : List (List ℕ) := [[2,104,135,274,476,577,581], [2,104,135,274,476,577,584], [2,104,135,274,476,577,587], [2,104,135,274,476,577,592], [2,104,135,274,476,577,595], [2,104,135,274,476,577,602], [2,104,135,274,476,577,604], [2,104,135,274,476,577,605], [2,104,135,274,476,577,606], [2,104,135,274,476,577,607], [2,104,135,274,476,577,609], [2,104,135,274,476,577,610], [2,104,135,274,476,577,611], [2,104,135,274,476,577,613], [2,104,135,274,476,577,614], [2,104,135,274,476,577,620], [2,104,135,274,476,577,621], [2,104,135,274,476,577,622], [2,104,135,274,476,577,623], [2,104,135,274,476,577,625], [2,104,135,274,476,577,626], [2,104,135,274,476,577,627], [2,104,135,274,476,577,628], [2,104,135,274,476,577,630], [2,104,135,274,476,577,631], [2,104,135,274,476,577,632], [2,104,135,274,476,577,633], [2,104,135,274,476,577,634], [2,104,135,274,476,581], [2,104,135,274,476,584]]

def C9_42 : List (List ℕ) := Q9_42.map decK

def M9_42 : List (List ℕ) := [[18, 6], [18, 6], [18, 6], [18, 6], [6, 18], [18, 6], [18, 6], [18, 6], [18, 6], [18, 6], [18, 6], [6, 18], [6, 18], [18, 6], [26, 6], [18, 6], [18, 6], [6, 18], [18, 6], [18, 6], [6, 18], [18, 6], [6, 18], [18, 4], [18, 4], [18, 4], [18, 4], [18, 4], [18, 6], [18, 6]]

def Q9_43 : List (List ℕ) := [[2,104,135,274,476,587], [2,104,135,274,476,592], [2,104,135,274,476,595], [2,104,135,274,476,600,606], [2,104,135,274,476,600,609], [2,104,135,274,476,600,610], [2,104,135,274,476,600,611], [2,104,135,274,476,600,616], [2,104,135,274,476,600,620], [2,104,135,274,476,600,625], [2,104,135,274,476,600,626], [2,104,135,274,476,600,629], [2,104,135,274,476,600,630], [2,104,135,274,476,614], [2,104,135,274,476,616,629], [2,104,135,282,395,476,577], [2,104,135,282,476,577], [2,104,135,312,395,476,577], [2,104,135,312,476,577], [2,104,135,318,338,476,577], [2,104,135,318,476,555,577], [2,104,138,184,274,476,577], [2,104,138,274,395,476,577], [2,104,138,274,406,476,577], [2,104,138,274,476,577], [2,104,139,184,274,395,476,577], [2,104,141,184,274,476,577], [2,104,141,274,395,476,577], [2,104,141,274,417,476,577], [2,104,141,274,476,577]]

def C9_43 : List (List ℕ) := Q9_43.map decK

def M9_43 : List (List ℕ) := [[18, 6], [18, 6], [18, 6], [18, 6, 17], [6, 18, 17], [6, 18], [6, 18], [18, 6, 17], [18, 6], [6, 18, 17], [6, 18], [18, 6, 17], [18, 6], [18, 6], [18, 6], [34, 3], [18], [6, 34], [18, 6], [34, 3, 33], [18, 6, 17, 3], [34, 6], [34, 6], [6, 34], [18, 6], [18, 32], [34, 6], [42, 6], [6, 34], [18, 6]]

def Q9_44 : List (List ℕ) := [[2,104,143,274,395,476,577], [2,104,144,274,395,476,577], [2,104,145,184,274,395,476,511,577], [2,104,145,274,395,408,577], [2,104,145,274,395,476,511,577], [2,104,145,274,395,476,577], [2,104,145,274,395,476,600], [2,104,145,274,454,476,577], [2,104,145,274,476,572,577], [2,104,147,184,274,476,577], [2,104,147,257,274,476,577], [2,104,147,274,395,476,577], [2,104,147,274,449,476,577], [2,104,147,274,476,577], [2,104,149,274,395,476,577], [2,104,150,184,274,395,476,511,577], [2,104,150,253,274,476,577], [2,104,150,274,384,476,577], [2,104,150,274,395,441,577], [2,104,150,274,395,476,511,577], [2,104,150,274,395,476,577], [2,104,150,274,395,476,600], [2,104,150,274,422,476,577], [2,104,150,274,476,572,577], [2,104,152,274,395,476,577], [2,104,154,169,274,476,577], [2,104,154,184,274,395,485,577], [2,104,154,274,378,476,577], [2,104,154,274,476,525,577], [2,104,155,184,274,395,476,577]]

def C9_44 : List (List ℕ) := Q9_44.map decK

def M9_44 : List (List ℕ) := [[34, 4], [34, 4], [18, 1], [34, 4], [36, 1, 10], [34, 4], [34, 6], [34, 6], [18, 4], [34, 6], [6, 3, 34], [42, 4], [6, 34], [18, 6], [34, 4], [18, 1], [34, 4], [34, 4], [34, 4], [6, 1, 10], [34, 4], [34, 6], [34, 6], [18, 4], [34, 16], [10, 3, 18], [8, 1], [34, 16], [34, 16], [18, 10]]

def Q9_45 : List (List ℕ) := [[2,104,156,184,274,395,476,577], [2,104,157,184,274,395,476,577], [2,104,158,184,274,395,476,577], [2,104,159,173,274,395,476,577], [2,104,159,184,274,395,476,577], [2,104,159,184,274,395,476,600], [2,104,159,184,274,476,572,577], [2,104,159,249,274,395,476,577], [2,104,162,274,395,476,511,577], [2,104,162,274,395,476,577], [2,104,163,169,274,476,577], [2,104,165,184,274,476,577], [2,104,165,274,395,476,577], [2,104,165,274,463,476,577], [2,104,165,274,476,565,577], [2,104,165,274,476,577], [2,104,169,173,274,476,577], [2,104,169,184,274,395,476,511,577], [2,104,169,184,274,476,511,572,577], [2,104,169,184,274,476,511,577], [2,104,169,184,274,476,577], [2,104,169,184,274,476,600], [2,104,169,245,274,476,577], [2,104,169,249,274,476,577], [2,104,169,253,274,476,577], [2,104,169,257,274,476,577], [2,104,169,263,274,476,577], [2,104,169,264,274,476,577], [2,104,169,274,318,476,577], [2,104,169,274,348,476,577]]

def C9_45 : List (List ℕ) := Q9_45.map decK

def M9_45 : List (List ℕ) := [[18, 32], [18, 34], [18, 32], [34, 18], [18, 32], [33, 64], [18, 64], [2], [48, 1, 4], [34, 16], [34, 10], [34, 6], [42, 4], [6, 3, 34, 10], [18, 6], [18, 6], [34, 6], [18, 1, 4], [18, 32, 4], [6, 1, 18], [34, 6], [6, 34], [34, 33, 3, 6], [6, 34], [34, 4], [6, 3, 34], [34, 6], [34, 6], [34, 20, 3, 6], [34, 3, 6]]

def Q9_46 : List (List ℕ) := [[2,104,169,274,352,476,577], [2,104,169,274,365,476,577], [2,104,169,274,384,476,577], [2,104,169,274,395,476,511,577], [2,104,169,274,395,476,577], [2,104,169,274,395,476,600], [2,104,169,274,422,476,577], [2,104,169,274,431,476,577], [2,104,169,274,435,476,577], [2,104,169,274,454,476,577], [2,104,169,274,463,476,577], [2,104,169,274,476,511,572,577], [2,104,169,274,476,511,577], [2,104,169,274,476,525,577], [2,104,169,274,476,539,577], [2,104,169,274,476,555,577], [2,104,169,274,476,562,577], [2,104,169,274,476,572,577], [2,104,169,274,476,572,600], [2,104,169,274,476,574,577], [2,104,169,274,476,575,577], [2,104,169,274,476,576,577], [2,104,169,274,476,577], [2,104,169,274,476,577,600], [2,104,169,274,476,577,608], [2,104,169,274,476,577,609], [2,104,169,274,476,577,616], [2,104,169,274,476,577,625], [2,104,169,274,476,577,629], [2,104,169,274,476,577,634]]

def C9_46 : List (List ℕ) := Q9_46.map decK

def M9_46 : List (List ℕ) := [[6, 34], [34, 4], [42, 4], [6, 1, 42], [42, 4], [34, 6], [34, 6], [34, 6], [34, 6], [34, 6], [6, 3, 34, 10], [6, 1, 10], [6, 18, 36], [18, 3], [18, 4], [18, 6], [18, 6], [18, 4], [18, 5, 3], [18, 4], [18, 4], [18, 4], [18, 6], [18, 6, 17], [18, 6], [18, 6], [18, 6], [18, 6], [18, 6], [18, 4]]

def Q9_47 : List (List ℕ) := [[2,104,169,274,476,600], [2,104,171,184,274,395,476,511,577], [2,104,171,274,395,476,511,577], [2,104,171,274,395,476,577], [2,104,171,274,476,572,577], [2,104,172,274,395,476,577], [2,104,172,274,476,572,577], [2,104,173,274,323,476,577], [2,104,173,274,378,476,577], [2,104,173,274,387,476,577], [2,104,173,274,395,476,485,577], [2,104,173,274,476,525,577], [2,104,174,274,395,476,577], [2,104,174,274,395,476,592], [2,104,175,265,395,476,577], [2,104,175,265,395,476,600], [2,104,175,274,386,476,577], [2,104,175,274,386,476,600], [2,104,175,274,395,464,577], [2,104,175,274,395,464,600], [2,104,175,274,395,476,511,577], [2,104,175,274,395,476,511,600], [2,104,175,274,395,476,577], [2,104,175,274,395,476,584], [2,104,175,274,395,476,600], [2,104,175,274,395,476,616], [2,104,175,274,395,476,620], [2,104,175,274,476,572,577], [2,104,175,274,476,572,600], [2,104,177,274,395,476,577]]

def C9_47 : List (List ℕ) := Q9_47.map decK

def M9_47 : List (List ℕ) := [[18, 6], [18, 1], [36, 1, 34, 10], [34, 4], [18, 4], [34, 4], [18, 4], [34, 16], [42, 16], [34, 16], [18, 10], [18, 32], [34, 16], [34, 16], [34, 16], [34, 18], [34, 16], [34, 18], [34, 16], [34, 16], [36, 1, 16], [17, 4], [34, 16], [34, 16], [34, 18], [34, 16], [34, 18], [18, 32], [18, 5, 3], [34, 16]]

def Q9_48 : List (List ℕ) := [[2,104,177,274,395,476,600], [2,104,178,274,384,476,577], [2,104,178,274,395,476,511,577], [2,104,178,274,395,476,577], [2,104,178,274,395,476,600], [2,104,178,274,476,572,577], [2,104,179,274,395,476,577], [2,104,179,274,395,476,600], [2,104,180,274,395,476,577], [2,104,182,274,395,476,511,577], [2,104,182,274,395,476,577], [2,104,182,274,395,476,600], [2,104,183,274,395,476,577], [2,104,183,274,476,572,577], [2,104,184,187,274,476,577], [2,104,184,191,274,395,577], [2,104,184,192,274,395,476,577], [2,104,184,196,274,476,577], [2,104,184,201,274,476,577], [2,104,184,204,274,395,577], [2,104,184,211,274,395,476,577], [2,104,184,213,274,476,577], [2,104,184,215,274,476,577], [2,104,184,216,274,476,577], [2,104,184,217,235,274,577], [2,104,184,217,274,395,476,511,577], [2,104,184,217,274,476,511,577], [2,104,184,217,274,476,577], [2,104,184,217,274,476,600], [2,104,184,219,274,395,577]]

def C9_48 : List (List ℕ) := Q9_48.map decK

def M9_48 : List (List ℕ) := [[34, 18], [34, 16], [36, 1, 16], [34, 16], [34, 18], [18, 32], [34, 16], [34, 18], [34, 16], [48, 1, 4], [34, 16], [34, 18], [34, 16], [18, 32], [34, 8], [10, 32], [34, 1, 12], [34, 10], [34, 10], [10, 32], [18, 4], [50, 10], [34, 8], [34, 8], [18, 8], [18, 1], [40, 1, 18], [34, 8], [34, 10], [10, 32]]

def Q9_49 : List (List ℕ) := [[2,104,184,223,274,395,476,577], [2,104,184,225,274,476,577], [2,104,184,230,274,395,476,511,577], [2,104,184,231,274,395,476,577], [2,104,184,234,274,395,577], [2,104,184,235,239,274,395,577], [2,104,184,235,274,395,511,577], [2,104,184,235,274,395,577], [2,104,184,235,274,395,600], [2,104,184,235,274,439,577], [2,104,184,235,274,572,577], [2,104,184,236,274,395,476,577], [2,104,184,237,274,395,476,577], [2,104,184,238,274,395,476,577], [2,104,184,239,274,395,476,577], [2,104,184,239,274,395,476,600], [2,104,184,239,274,431,476,577], [2,104,184,239,274,476,572,577], [2,104,184,244,274,476,577], [2,104,184,253,274,370,476,577], [2,104,184,253,274,476,493,577], [2,104,184,257,338,395,476,577], [2,104,184,259,274,395,476,600], [2,104,184,265,386,476,577], [2,104,184,265,386,476,600], [2,104,184,265,395,464,577], [2,104,184,265,395,464,600], [2,104,184,265,395,476,511,577], [2,104,184,265,395,476,511,600], [2,104,184,265,395,476,577]]

def C9_49 : List (List ℕ) := Q9_49.map decK

def M9_49 : List (List ℕ) := [[34, 1, 4], [34, 10], [18, 1, 32], [18, 6], [10, 32], [72, 1, 4], [18, 32], [10, 32], [10, 33, 3], [10, 32], [10, 32], [18, 32], [34, 1, 4], [18, 32], [34, 1, 4], [33, 6], [6, 1, 32], [66, 1, 4], [34, 10], [18, 4, 3], [18, 4, 3], [2], [34, 3], [34, 16], [34, 18], [34, 16], [34, 16], [48, 1, 4], [18, 1, 4], [34, 16]]

def Q9_50 : List (List ℕ) := [[2,104,184,265,395,476,587], [2,104,184,265,395,476,600], [2,104,184,265,476,572,577], [2,104,184,265,476,572,600], [2,104,184,269,395,476,577], [2,104,184,269,395,476,600], [2,104,184,271,395,476,577], [2,104,184,271,395,476,600], [2,104,184,273,395,476,511,577], [2,104,184,273,395,476,577], [2,104,184,273,395,476,600], [2,104,184,274,275,476,577], [2,104,184,274,283,395,577], [2,104,184,274,285,395,476,577], [2,104,184,274,289,395,476,577], [2,104,184,274,291,476,577], [2,104,184,274,292,303,577], [2,104,184,274,292,476,511,577], [2,104,184,274,292,476,577], [2,104,184,274,292,476,600], [2,104,184,274,293,395,577], [2,104,184,274,294,395,476,577], [2,104,184,274,296,395,577], [2,104,184,274,298,395,476,577], [2,104,184,274,302,395,577], [2,104,184,274,303,308,395,577], [2,104,184,274,303,395,577], [2,104,184,274,303,395,600], [2,104,184,274,303,395,618], [2,104,184,274,303,457,577]]

def C9_50 : List (List ℕ) := Q9_50.map decK

def M9_50 : List (List ℕ) := [[34, 16], [34, 18], [18, 32], [18, 5, 3], [34, 16], [34, 18], [34, 16], [34, 18], [48, 1, 4], [34, 16], [34, 18], [34, 16], [18, 32], [34, 1, 10], [10, 6], [34, 16], [34, 16], [18, 1, 4], [34, 16], [34, 24, 3], [18, 32], [34, 1, 20], [18, 32], [6, 1, 10], [18, 32], [65, 36, 66], [18, 32], [18, 34], [18, 32], [18, 32]]

def Q9_51 : List (List ℕ) := [[2,104,184,274,303,572,577], [2,104,184,274,305,395,476,577], [2,104,184,274,306,395,476,577], [2,104,184,274,307,395,476,577], [2,104,184,274,308,395,476,577], [2,104,184,274,308,395,476,600], [2,104,184,274,308,395,476,614], [2,104,184,274,308,395,476,619], [2,104,184,274,308,449,476,577], [2,104,184,274,308,476,572,577], [2,104,184,274,314,476,577], [2,104,184,274,320,476,577], [2,104,184,274,322,476,577], [2,104,184,274,323,339,577], [2,104,184,274,323,395,476,511,577], [2,104,184,274,323,476,511,577], [2,104,184,274,323,476,577], [2,104,184,274,323,476,600], [2,104,184,274,327,395,577], [2,104,184,274,331,476,577], [2,104,184,274,338,395,476,511,577], [2,104,184,274,339,361,395,577], [2,104,184,274,339,395,511,577], [2,104,184,274,339,395,577], [2,104,184,274,339,395,600], [2,104,184,274,339,461,577], [2,104,184,274,339,572,577], [2,104,184,274,341,395,476,577], [2,104,184,274,347,476,577], [2,104,184,274,354,476,577]]

def C9_51 : List (List ℕ) := Q9_51.map decK

def M9_51 : List (List ℕ) := [[18, 32], [33, 64], [33, 6, 48], [33, 66], [33, 6, 48], [33, 6], [33, 6, 48], [33, 6], [5, 34, 48], [5, 66, 80], [34, 18], [42, 16], [34, 16], [34, 16], [10, 1], [18, 1, 10], [34, 16], [34, 18], [18, 32], [34, 18], [34, 1], [80, 1, 4], [10, 32], [18, 32], [18, 34], [18, 32], [18, 32], [34, 1, 10], [34, 18], [34, 16]]

def Q9_52 : List (List ℕ) := [[2,104,184,274,360,395,577], [2,104,184,274,361,395,476,577], [2,104,184,274,365,395,493,577], [2,104,184,274,366,395,476,577], [2,104,184,274,367,395,476,577], [2,104,184,274,368,395,476,577], [2,104,184,274,369,395,476,577], [2,104,184,274,370,384,476,577], [2,104,184,274,370,395,476,577], [2,104,184,274,370,395,476,600], [2,104,184,274,370,422,476,577], [2,104,184,274,374,476,577], [2,104,184,274,378,395,476,511,577], [2,104,184,274,378,476,511,577], [2,104,184,274,378,476,577], [2,104,184,274,378,476,600], [2,104,184,274,380,395,476,511,577], [2,104,184,274,380,476,511,577], [2,104,184,274,380,476,577], [2,104,184,274,382,476,511,577], [2,104,184,274,382,476,577], [2,104,184,274,383,476,577], [2,104,184,274,384,476,493,577], [2,104,184,274,385,476,577], [2,104,184,274,385,476,584], [2,104,184,274,386,464,577], [2,104,184,274,386,464,600], [2,104,184,274,386,476,511,577], [2,104,184,274,386,476,511,600], [2,104,184,274,386,476,577]]

def C9_52 : List (List ℕ) := Q9_52.map decK

def M9_52 : List (List ℕ) := [[18, 32], [34, 1, 4], [32, 1], [10, 34], [10, 32], [10, 6], [10, 32], [10, 6], [10, 4], [5, 64], [2], [42, 16], [10, 1, 16], [18, 1, 42], [42, 16], [34, 18], [10, 1], [48, 1, 34, 10], [34, 16], [48, 1, 4], [34, 16], [34, 16], [6, 10], [34, 16], [34, 16], [34, 16], [34, 16], [48, 1, 4], [17, 4], [34, 16]]

def Q9_53 : List (List ℕ) := [[2,104,184,274,386,476,592], [2,104,184,274,386,476,600], [2,104,184,274,386,476,616], [2,104,184,274,386,476,620], [2,104,184,274,387,476,511,577], [2,104,184,274,387,476,577], [2,104,184,274,387,476,600], [2,104,184,274,388,476,577], [2,104,184,274,388,476,600], [2,104,184,274,390,476,577], [2,104,184,274,390,476,600], [2,104,184,274,391,476,577], [2,104,184,274,393,476,511,577], [2,104,184,274,393,476,577], [2,104,184,274,393,476,600], [2,104,184,274,394,476,577], [2,104,184,274,395,397,476,577], [2,104,184,274,395,400,577], [2,104,184,274,395,407,577], [2,104,184,274,395,408,412,577], [2,104,184,274,395,408,511,577], [2,104,184,274,395,408,577], [2,104,184,274,395,408,600], [2,104,184,274,395,409,476,577], [2,104,184,274,395,410,476,577], [2,104,184,274,395,411,476,577], [2,104,184,274,395,412,476,577], [2,104,184,274,395,412,476,600], [2,104,184,274,395,426,476,577], [2,104,184,274,395,436,577]]

def C9_53 : List (List ℕ) := Q9_53.map decK

def M9_53 : List (List ℕ) := [[34, 16], [34, 18], [34, 16], [34, 18], [48, 1, 4], [34, 16], [34, 18], [34, 16], [34, 18], [34, 16], [34, 18], [34, 16], [48, 1, 4], [34, 16], [34, 18], [34, 16], [10, 18], [34, 16], [34, 16], [36, 1, 16], [10, 16], [34, 16], [34, 48, 3], [10, 16], [18, 1, 4], [10, 16], [18, 1, 4], [17, 6], [10, 16], [34, 16]]

def Q9_54 : List (List ℕ) := [[2,104,184,274,395,437,476,577], [2,104,184,274,395,441,456,577], [2,104,184,274,395,441,511,577], [2,104,184,274,395,441,577], [2,104,184,274,395,441,600], [2,104,184,274,395,443,476,577], [2,104,184,274,395,455,577], [2,104,184,274,395,456,476,577], [2,104,184,274,395,459,577], [2,104,184,274,395,464,497,577], [2,104,184,274,395,464,497,600], [2,104,184,274,395,464,511,577], [2,104,184,274,395,464,511,600], [2,104,184,274,395,464,577], [2,104,184,274,395,464,595], [2,104,184,274,395,464,600], [2,104,184,274,395,468,577], [2,104,184,274,395,468,600], [2,104,184,274,395,470,577], [2,104,184,274,395,470,600], [2,104,184,274,395,472,577], [2,104,184,274,395,474,577], [2,104,184,274,395,474,600], [2,104,184,274,395,475,577], [2,104,184,274,395,476,481,577], [2,104,184,274,395,476,482,577], [2,104,184,274,395,476,483,577], [2,104,184,274,395,476,484,577], [2,104,184,274,395,476,485,577], [2,104,184,274,395,476,485,584]]

def C9_54 : List (List ℕ) := Q9_54.map decK

def M9_54 : List (List ℕ) := [[18, 1, 4], [36, 1, 16], [10, 16], [34, 16], [34, 18], [6, 1, 10], [34, 16], [18, 1, 4], [34, 16], [18, 1, 4], [17, 4], [10, 16], [17, 4], [34, 16], [34, 16], [34, 16], [34, 16], [34, 18], [34, 16], [34, 18], [34, 16], [34, 16], [34, 18], [34, 16], [10, 34, 16], [18, 1], [18, 10], [18, 1], [18, 10], [10, 18]]

def Q9_55 : List (List ℕ) := [[2,104,184,274,395,476,485,600], [2,104,184,274,395,476,486,600], [2,104,184,274,395,476,489,577], [2,104,184,274,395,476,490,577], [2,104,184,274,395,476,491,577], [2,104,184,274,395,476,492,577], [2,104,184,274,395,476,493,577], [2,104,184,274,395,476,493,592], [2,104,184,274,395,476,493,600], [2,104,184,274,395,476,494,577], [2,104,184,274,395,476,495,577], [2,104,184,274,395,476,496,577], [2,104,184,274,395,476,497,577], [2,104,184,274,395,476,497,600], [2,104,184,274,395,476,497,629], [2,104,184,274,395,476,499,577], [2,104,184,274,395,476,501,577], [2,104,184,274,395,476,502,577], [2,104,184,274,395,476,503,577], [2,104,184,274,395,476,504,577], [2,104,184,274,395,476,505,577], [2,104,184,274,395,476,506,577], [2,104,184,274,395,476,508,577], [2,104,184,274,395,476,509,577], [2,104,184,274,395,476,510,577], [2,104,184,274,395,476,511,525,577], [2,104,184,274,395,476,511,549,577], [2,104,184,274,395,476,511,577], [2,104,184,274,395,476,511,584], [2,104,184,274,395,476,511,587]]

def C9_55 : List (List ℕ) := Q9_55.map decK

def M9_55 : List (List ℕ) := [[17, 3], [18, 3], [18, 1, 10], [10, 6], [6, 10], [10, 6], [10, 6], [10, 6], [5, 3], [10, 16], [6, 1, 10], [10, 16], [18, 1, 4], [17, 6], [34], [10, 16], [18, 1, 4], [17, 34], [18, 1, 4], [10, 16], [18, 1, 4], [10, 16], [10, 16], [17, 32], [10, 16], [33, 128, 10], [1, 32], [48, 1, 4], [18, 1, 4], [17, 4]]

def Q9_56 : List (List ℕ) := [[2,104,184,274,395,476,511,592], [2,104,184,274,395,476,511,595], [2,104,184,274,395,476,511,614], [2,104,184,274,395,476,511,615], [2,104,184,274,395,476,579], [2,104,184,274,395,476,581], [2,104,184,274,395,476,582], [2,104,184,274,395,476,584], [2,104,184,274,395,476,585], [2,104,184,274,395,476,586], [2,104,184,274,395,476,587], [2,104,184,274,395,476,589], [2,104,184,274,395,476,590], [2,104,184,274,395,476,592], [2,104,184,274,395,476,593], [2,104,184,274,395,476,594], [2,104,184,274,395,476,595], [2,104,184,274,395,476,597], [2,104,184,274,395,476,598], [2,104,184,274,395,476,599], [2,104,184,274,395,476,600], [2,104,184,274,395,476,603], [2,104,184,274,395,476,612], [2,104,184,274,395,476,614], [2,104,184,274,395,476,615], [2,104,184,274,395,476,618], [2,104,184,274,395,476,619], [2,104,184,274,396,476,577], [2,104,184,274,398,476,577], [2,104,184,274,400,406,577]]

def C9_56 : List (List ℕ) := Q9_56.map decK

def M9_56 : List (List ℕ) := [[18, 1, 4], [48, 1, 4], [48, 1, 4], [17, 4], [34, 16], [34, 16], [34, 16], [34, 16], [34, 16], [34, 16], [34, 16], [34, 18], [34, 16], [34, 16], [34, 16], [34, 18], [34, 18], [34, 18], [34, 18], [34, 18], [34, 18], [34, 16], [34, 16], [34, 16], [34, 16], [34, 18], [34, 18], [34, 16], [34, 16], [18, 32]]

def Q9_57 : List (List ℕ) := [[2,104,184,274,404,476,577], [2,104,184,274,405,476,577], [2,104,184,274,406,476,511,577], [2,104,184,274,406,476,577], [2,104,184,274,406,476,587], [2,104,184,274,406,476,600], [2,104,184,274,408,417,577], [2,104,184,274,412,476,572,577], [2,104,184,274,416,476,577], [2,104,184,274,417,476,511,577], [2,104,184,274,417,476,577], [2,104,184,274,417,476,595], [2,104,184,274,417,476,600], [2,104,184,274,418,476,577], [2,104,184,274,422,476,493,577], [2,104,184,274,423,476,577], [2,104,184,274,430,476,577], [2,104,184,274,431,476,511,577], [2,104,184,274,431,476,577], [2,104,184,274,431,476,600], [2,104,184,274,439,476,577], [2,104,184,274,441,449,577], [2,104,184,274,448,476,577], [2,104,184,274,449,476,511,577], [2,104,184,274,449,476,577], [2,104,184,274,449,476,600], [2,104,184,274,449,476,614], [2,104,184,274,450,476,511,577], [2,104,184,274,450,476,577], [2,104,184,274,457,476,577]]

def C9_57 : List (List ℕ) := Q9_57.map decK

def M9_57 : List (List ℕ) := [[34, 18], [34, 16], [48, 1, 4], [34, 18], [34, 18], [34, 18, 33], [18, 32], [36], [34, 16], [48, 1, 4], [34, 18], [34, 18], [34, 18, 33], [34, 18], [2], [34, 16], [34, 16], [36, 1, 16], [34, 16], [34, 18], [34, 18], [18, 32], [34, 16], [48, 1, 4], [34, 18], [34, 18, 33], [34, 18], [48, 1, 4], [34, 18], [34, 18]]

def Q9_58 : List (List ℕ) := [[2,104,184,274,461,476,577], [2,104,184,274,464,566,577], [2,104,184,274,464,566,600], [2,104,184,274,464,572,577], [2,104,184,274,464,572,600], [2,104,184,274,476,485,572,577], [2,104,184,274,476,493,572,577], [2,104,184,274,476,496,572,577], [2,104,184,274,476,497,565,577], [2,104,184,274,476,497,572,577], [2,104,184,274,476,506,572,577], [2,104,184,274,476,511,525,577], [2,104,184,274,476,511,565,577], [2,104,184,274,476,511,572,600], [2,104,184,274,476,518,577], [2,104,184,274,476,525,577], [2,104,184,274,476,525,600], [2,104,184,274,476,544,577], [2,104,184,274,476,557,577], [2,104,184,274,476,559,577], [2,104,184,274,476,563,577], [2,104,184,274,476,563,600], [2,104,184,274,476,564,577], [2,104,184,274,476,565,577], [2,104,184,274,476,565,600], [2,104,184,274,476,566,577], [2,104,184,274,476,566,600], [2,104,184,274,476,567,577], [2,104,184,274,476,568,577], [2,104,184,274,476,570,577]]

def C9_58 : List (List ℕ) := Q9_58.map decK

def M9_58 : List (List ℕ) := [[34, 18], [18, 32], [18, 5], [18, 32], [18, 5], [66, 10], [10, 4], [66, 1], [6, 1, 64], [66, 1, 4], [66, 1], [66, 1, 10], [80, 1, 4], [5, 64], [26, 32], [18, 36], [34, 18, 17], [18, 32], [18, 32], [18, 32], [18, 34], [34, 18, 17], [18, 32], [18, 32], [18, 48, 3], [18, 34], [18, 34, 17], [18, 32], [18, 34], [18, 32]]

def Q9_59 : List (List ℕ) := [[2,104,184,274,476,570,600], [2,104,184,274,476,571,577], [2,104,184,274,476,572,577], [2,104,184,274,476,572,584], [2,104,184,274,476,572,587], [2,104,184,274,476,572,592], [2,104,184,274,476,572,595], [2,104,184,274,476,572,599], [2,104,184,274,476,572,614], [2,104,184,274,476,573,577], [2,104,184,282,395,476,577], [2,104,184,286,395,476,577], [2,104,184,299,395,476,577], [2,104,184,303,312,395,577], [2,104,184,308,395,476,555,577], [2,104,184,311,395,476,577], [2,104,184,312,395,476,511,577], [2,104,184,312,395,476,577], [2,104,184,312,395,476,595], [2,104,184,312,395,476,600], [2,104,184,312,417,476,577], [2,104,184,312,476,572,577], [2,104,196,210,274,476,577], [2,104,196,274,395,476,577], [2,104,196,274,476,577], [2,104,201,274,395,476,577], [2,104,201,274,476,577], [2,104,202,274,395,476,577], [2,104,204,210,274,395,577], [2,104,206,274,395,476,577]]

def C9_59 : List (List ℕ) := Q9_59.map decK

def M9_59 : List (List ℕ) := [[18, 5, 3], [18, 32], [18, 32], [18, 32], [18, 32], [18, 96], [18, 34], [18, 34], [18, 32], [18, 32], [34, 3], [34, 18], [34, 18], [10, 32], [16, 1], [34, 16], [48, 1, 4], [34, 18], [34, 18], [34, 18], [34, 18], [18, 34], [6, 34], [34, 6], [18, 6], [34, 6], [18, 6], [34, 16], [6, 32], [34, 18]]

def Q9_60 : List (List ℕ) := [[2,104,209,274,395,476,577], [2,104,210,274,395,476,511,577], [2,104,210,274,395,476,577], [2,104,210,274,395,476,587], [2,104,210,274,395,476,600], [2,104,210,274,406,476,577], [2,104,210,274,476,572,577], [2,104,213,242,274,476,577], [2,104,213,274,395,476,577], [2,104,213,274,476,577], [2,104,217,274,352,476,577], [2,104,217,274,476,539,577], [2,104,225,274,395,476,577], [2,104,225,274,476,577], [2,104,230,274,338,476,577], [2,104,230,274,476,525,577], [2,104,232,274,395,476,577], [2,104,235,242,274,395,577], [2,104,239,274,395,476,539,577], [2,104,241,274,395,476,577], [2,104,242,274,395,476,511,577], [2,104,242,274,395,476,577], [2,104,242,274,395,476,595], [2,104,242,274,395,476,600], [2,104,242,274,417,476,577], [2,104,242,274,476,572,577], [2,104,242,312,395,476,577], [2,104,243,274,395,476,577], [2,104,249,274,323,476,577], [2,104,249,274,378,476,577]]

def C9_60 : List (List ℕ) := Q9_60.map decK

def M9_60 : List (List ℕ) := [[34, 16], [48, 1, 4], [34, 18], [34, 18], [34, 18, 33], [34, 18], [18, 34], [6, 34], [34, 6], [18, 6], [34, 6], [18, 4], [34, 6], [18, 6], [34, 3, 33], [18, 17, 3, 34], [34, 16], [6, 32], [48], [34, 16], [48, 1, 4], [34, 18], [34, 18], [34, 18, 33], [34, 18], [18, 34], [34, 18], [34, 18], [34, 18], [34, 18]]

def Q9_61 : List (List ℕ) := [[2,104,249,274,395,476,485,577], [2,104,249,274,476,525,577], [2,104,251,274,378,476,577], [2,104,253,274,378,476,577], [2,104,253,274,476,525,577], [2,104,257,274,320,476,577], [2,104,257,274,331,476,577], [2,104,257,274,378,476,577], [2,104,257,274,476,525,577], [2,104,260,274,476,525,577], [2,104,261,274,378,476,577], [2,104,264,274,378,476,577], [2,104,264,274,476,525,577], [2,104,265,395,476,539,577], [2,104,265,395,476,539,600], [2,104,274,292,476,539,577], [2,104,274,303,362,395,577], [2,104,274,303,395,539,577], [2,104,274,308,344,395,476,577], [2,104,274,308,395,476,539,577], [2,104,274,310,395,476,577], [2,104,274,318,378,476,577], [2,104,274,318,476,525,577], [2,104,274,320,344,476,577], [2,104,274,320,395,476,577], [2,104,274,320,476,577], [2,104,274,323,476,539,577], [2,104,274,325,395,476,577], [2,104,274,331,395,476,577], [2,104,274,331,476,577]]

def C9_61 : List (List ℕ) := Q9_61.map decK

def M9_61 : List (List ℕ) := [[2], [34, 18], [34, 18], [34, 18], [18, 32], [18, 3, 34], [18, 3], [18, 3, 34], [34], [18, 34], [34, 18], [34, 18], [18, 34], [18, 32], [18, 9, 3], [18, 32], [10, 32], [10, 32], [33, 18, 40], [17, 66, 72], [34, 10], [34, 24, 3, 18], [18, 40, 17, 3, 34], [10, 34], [34, 10], [18, 10], [18, 8], [34, 16], [34, 10], [18, 10]]

def Q9_62 : List (List ℕ) := [[2,104,274,338,476,525,577], [2,104,274,339,344,395,577], [2,104,274,343,395,476,577], [2,104,274,344,395,476,511,577], [2,104,274,344,395,476,577], [2,104,274,344,395,476,600], [2,104,274,344,395,476,614], [2,104,274,344,449,476,577], [2,104,274,344,476,572,577], [2,104,274,345,395,476,511,577], [2,104,274,345,395,476,577], [2,104,274,352,378,476,577], [2,104,274,352,476,525,577], [2,104,274,362,395,476,577], [2,104,274,365,378,476,577], [2,104,274,365,476,525,577], [2,104,274,370,395,476,539,577], [2,104,274,372,378,476,577], [2,104,274,374,395,476,577], [2,104,274,374,463,476,577], [2,104,274,374,476,531,577], [2,104,274,374,476,577], [2,104,274,378,384,476,577], [2,104,274,378,395,476,511,539,577], [2,104,274,378,395,476,511,577], [2,104,274,378,395,476,577], [2,104,274,378,395,476,600], [2,104,274,378,415,476,577], [2,104,274,378,422,476,577], [2,104,274,378,429,476,577]]

def C9_62 : List (List ℕ) := Q9_62.map decK

def M9_62 : List (List ℕ) := [[18, 3, 34], [10, 32], [34, 16], [48, 1, 8], [34, 18], [34, 18, 33], [34, 18], [34, 18], [18, 34], [48, 1, 8], [34, 18], [34, 18], [34, 18], [34, 18], [18, 3, 6], [34, 16], [6, 64], [34, 18], [34, 10], [10, 3, 34, 6], [18, 10], [18, 10], [34, 10], [6, 32, 8], [10, 1, 6], [34, 10], [10, 34], [34, 33, 3, 10], [10, 34], [34, 10]]

def Q9_63 : List (List ℕ) := [[2,104,274,378,435,476,577], [2,104,274,378,447,476,577], [2,104,274,378,454,476,577], [2,104,274,378,463,476,577], [2,104,274,378,476,511,539,577], [2,104,274,378,476,511,577], [2,104,274,378,476,525,577], [2,104,274,378,476,529,577], [2,104,274,378,476,539,577], [2,104,274,378,476,539,600], [2,104,274,378,476,550,577], [2,104,274,378,476,555,577], [2,104,274,378,476,561,577], [2,104,274,378,476,572,577], [2,104,274,378,476,575,577], [2,104,274,378,476,577], [2,104,274,378,476,577,600], [2,104,274,378,476,577,609], [2,104,274,378,476,577,616], [2,104,274,378,476,577,624], [2,104,274,378,476,577,625], [2,104,274,378,476,577,629], [2,104,274,378,476,577,632], [2,104,274,378,476,600], [2,104,274,380,476,539,577], [2,104,274,383,476,539,577], [2,104,274,384,476,525,577], [2,104,274,386,476,539,577], [2,104,274,386,476,539,600], [2,104,274,387,476,539,577]]

def C9_63 : List (List ℕ) := Q9_63.map decK

def M9_63 : List (List ℕ) := [[34, 10], [34, 3, 10], [10, 34], [10, 3, 34, 6], [10, 1, 6], [10, 18, 40], [18, 3], [18, 10], [18, 8], [18, 9, 3], [18, 8], [18, 10], [18, 8], [18, 8], [18, 8], [18, 10], [18, 10, 17], [18, 10], [18, 10], [18, 10], [18, 10], [18, 10], [18, 8], [18, 10], [18, 8], [18, 8], [18, 32], [18, 32], [18, 9, 3], [18, 32]]

def Q9_64 : List (List ℕ) := [[2,104,274,394,476,539,577], [2,104,274,395,408,438,577], [2,104,274,395,408,539,577], [2,104,274,395,412,429,476,577], [2,104,274,395,412,476,539,577], [2,104,274,395,414,476,577], [2,104,274,395,428,476,577], [2,104,274,395,429,476,511,577], [2,104,274,395,429,476,577], [2,104,274,395,429,476,600], [2,104,274,395,438,476,577], [2,104,274,395,441,460,577], [2,104,274,395,441,539,577], [2,104,274,395,445,476,577], [2,104,274,395,460,476,577], [2,104,274,395,464,532,577], [2,104,274,395,464,532,600], [2,104,274,395,464,539,577], [2,104,274,395,464,539,600], [2,104,274,395,476,485,539,577], [2,104,274,395,476,493,539,577], [2,104,274,395,476,496,539,577], [2,104,274,395,476,497,531,577], [2,104,274,395,476,497,539,577], [2,104,274,395,476,506,539,577], [2,104,274,395,476,511,525,577], [2,104,274,395,476,511,531,577], [2,104,274,395,476,511,539,600], [2,104,274,395,476,515,577], [2,104,274,395,476,518,577]]

def C9_64 : List (List ℕ) := Q9_64.map decK

def M9_64 : List (List ℕ) := [[18, 32], [18, 32], [18, 32], [10, 1, 32], [66, 1, 8], [34, 18], [34, 16], [40, 1, 16], [34, 16], [34, 18], [34, 18], [18, 32], [18, 32], [34, 18], [34, 18], [18, 32], [18, 9], [18, 32], [18, 9], [10, 6], [66, 6], [66, 1], [10, 1, 64], [66, 1, 8], [66, 1], [66, 1, 6], [80, 1, 8], [9, 64], [18, 32], [22, 32]]

def Q9_65 : List (List ℕ) := [[2,104,274,395,476,525,577], [2,104,274,395,476,525,600], [2,104,274,395,476,527,577], [2,104,274,395,476,528,577], [2,104,274,395,476,530,577], [2,104,274,395,476,530,600], [2,104,274,395,476,531,577], [2,104,274,395,476,531,600], [2,104,274,395,476,532,577], [2,104,274,395,476,532,600], [2,104,274,395,476,533,577], [2,104,274,395,476,534,577], [2,104,274,395,476,535,577], [2,104,274,395,476,537,577], [2,104,274,395,476,537,600], [2,104,274,395,476,538,577], [2,104,274,395,476,539,577], [2,104,274,395,476,539,584], [2,104,274,395,476,539,587], [2,104,274,395,476,539,592], [2,104,274,395,476,539,595], [2,104,274,395,476,539,597], [2,104,274,395,476,539,614], [2,104,274,395,476,543,577], [2,104,274,406,476,539,577], [2,104,274,417,476,539,577], [2,104,274,422,476,525,577], [2,104,274,429,476,572,577], [2,104,274,431,476,539,577], [2,104,274,435,476,525,577]]

def C9_65 : List (List ℕ) := Q9_65.map decK

def M9_65 : List (List ℕ) := [[18, 40], [34, 18, 17], [18, 32], [18, 32], [18, 34], [34, 18, 17], [18, 32], [18, 48, 3], [18, 34], [18, 34, 17], [18, 34], [18, 32], [18, 32], [18, 32], [18, 9, 3], [18, 32], [18, 32], [18, 96], [18, 32], [18, 32], [18, 34], [18, 34], [18, 32], [18, 32], [18, 34], [18, 34], [34, 18], [18, 32], [18, 32], [18, 40]]

def Q9_66 : List (List ℕ) := [[2,104,274,449,476,539,577], [2,104,274,454,476,525,577], [2,104,274,463,476,518,577], [2,104,274,463,476,525,577], [2,104,274,476,511,525,577], [2,104,274,476,511,539,572,577], [2,104,274,476,516,525,577], [2,104,274,476,518,577], [2,104,274,476,525,539,577], [2,104,274,476,525,549,577], [2,104,274,476,525,555,577], [2,104,274,476,525,560,577], [2,104,274,476,525,572,577], [2,104,274,476,525,577], [2,104,274,476,525,577,600], [2,104,274,476,525,577,606], [2,104,274,476,525,577,609], [2,104,274,476,525,577,616], [2,104,274,476,525,577,625], [2,104,274,476,525,577,629], [2,104,274,476,525,577,631], [2,104,274,476,525,600], [2,104,274,476,531,565,577], [2,104,274,476,531,572,577], [2,104,274,476,539,565,577], [2,104,274,476,539,572,600], [2,104,312,395,476,539,577]]

def C9_66 : List (List ℕ) := Q9_66.map decK

def M9_66 : List (List ℕ) := [[18, 34], [34, 18], [34, 3], [34], [34, 10, 48], [66, 1, 32], [10, 34], [10, 18], [18, 8], [10, 9], [10, 18], [10], [18, 8], [10, 18], [18, 10, 9], [10, 18], [18, 10], [10, 18], [18, 10], [10, 18], [10, 16], [10, 18], [10, 32], [10, 32], [10, 32], [10, 33, 17, 3], [18, 34]]

def W9 : List (List ℕ × List (List ℕ)) := [(decK [2,8,104,129,184,274,476,577], C9_0), (decK [2,8,104,135,274,463,476,577], C9_1), (decK [2,8,104,184,282,395,476,577], C9_2), (decK [2,19,63,104,135,274,395,476,577], C9_3), (decK [2,19,104,135,274,365,476,577], C9_4), (decK [2,19,104,169,274,476,572,577], C9_5), (decK [2,19,104,184,274,395,464,577], C9_6), (decK [2,19,104,274,378,476,577], C9_7), (decK [2,23,104,169,274,476,577], C9_8), (decK [2,35,104,184,274,395,476,577], C9_9), (decK [2,43,104,135,274,384,476,577], C9_10), (decK [2,47,104,135,249,274,476,577], C9_11), (decK [2,47,104,135,274,476,600], C9_12), (decK [2,47,104,184,274,386,476,577], C9_13), (decK [2,47,104,184,312,395,476,577], C9_14), (decK [2,54,104,135,274,476,577], C9_15), (decK [2,63,81,104,135,274,476,577], C9_16), (decK [2,63,104,184,265,395,476,600], C9_17), (decK [2,68,104,274,395,476,539,577], C9_18), (decK [2,71,274,395,476,511,539,577], C9_19), (decK [2,78,104,184,274,476,572,599], C9_20), (decK [2,81,104,135,274,338,476,577], C9_21), (decK [2,81,104,178,274,395,476,577], C9_22), (decK [2,81,104,242,274,395,476,577], C9_23), (decK [2,89,104,184,274,395,476,577], C9_24), (decK [2,99,104,135,274,476,577], C9_25), (decK [2,104,108,135,274,476,577], C9_26), (decK [2,104,120,274,476,572,577], C9_27), (decK [2,104,129,135,274,476,511,577], C9_28), (decK [2,104,135,154,257,274,577], C9_29), (decK [2,104,135,184,239,274,476,577], C9_30), (decK [2,104,135,184,274,476,511,525,577], C9_31), (decK [2,104,135,228,274,476,577], C9_32), (decK [2,104,135,255,274,476,577], C9_33), (decK [2,104,135,265,476,577], C9_34), (decK [2,104,135,274,327,338,577], C9_35), (decK [2,104,135,274,364,476,577], C9_36), (decK [2,104,135,274,395,476,497,577], C9_37), (decK [2,104,135,274,431,476,577], C9_38), (decK [2,104,135,274,464,577,600], C9_39), (decK [2,104,135,274,476,512,577], C9_40), (decK [2,104,135,274,476,577], C9_41), (decK [2,104,135,274,476,584], C9_42), (decK [2,104,141,274,476,577], C9_43), (decK [2,104,155,184,274,395,476,577], C9_44), (decK [2,104,169,274,348,476,577], C9_45), (decK [2,104,169,274,476,577,634], C9_46), (decK [2,104,177,274,395,476,577], C9_47), (decK [2,104,184,219,274,395,577], C9_48), (decK [2,104,184,265,395,476,577], C9_49), (decK [2,104,184,274,303,457,577], C9_50), (decK [2,104,184,274,354,476,577], C9_51), (decK [2,104,184,274,386,476,577], C9_52), (decK [2,104,184,274,395,436,577], C9_53), (decK [2,104,184,274,395,476,485,584], C9_54), (decK [2,104,184,274,395,476,511,587], C9_55), (decK [2,104,184,274,400,406,577], C9_56), (decK [2,104,184,274,457,476,577], C9_57), (decK [2,104,184,274,476,570,577], C9_58), (decK [2,104,206,274,395,476,577], C9_59), (decK [2,104,249,274,378,476,577], C9_60), (decK [2,104,274,331,476,577], C9_61), (decK [2,104,274,378,429,476,577], C9_62), (decK [2,104,274,387,476,539,577], C9_63), (decK [2,104,274,395,476,518,577], C9_64), (decK [2,104,274,435,476,525,577], C9_65), (decK [2,104,312,395,476,539,577], C9_66)]

def Q8_0 : List (List ℕ) := [[1,1,104,135,274,476,577], [2,5,104,135,274,476,577], [2,5,104,135,281,476,577], [2,5,104,135,282,476,577], [2,5,104,274,476,525,577], [2,6,104,135,274,476,577], [2,7,104,135,274,476,577], [2,8,23,135,274,476,600], [2,8,63,104,107,274,476,577], [2,8,63,104,122,135,274,577], [2,8,63,104,129,274,476,577], [2,8,63,104,135,154,274,577], [2,8,63,104,135,257,274,577], [2,8,63,104,135,274,365,577], [2,8,63,104,135,274,463,577], [2,8,63,104,135,274,476,577], [2,8,63,104,135,274,476,581], [2,8,63,104,135,274,476,595], [2,8,63,104,135,274,476,600], [2,8,63,104,135,274,481,577], [2,8,63,104,135,274,511,577], [2,8,63,104,135,282,476,577], [2,8,63,104,135,312,476,577], [2,8,63,104,225,274,476,577], [2,8,63,104,274,476,525,577], [2,8,63,135,184,274,476,600], [2,8,63,135,274,318,476,577], [2,8,63,135,274,395,476,600], [2,8,63,135,274,476,511,577], [2,8,63,135,274,476,577,600]]

def C8_0 : List (List ℕ) := Q8_0.map decK

def M8_0 : List (List ℕ) := [[36, 33, 5], [9, 36], [20], [20, 1], [36], [36, 8], [36, 8], [33], [64, 8], [9, 16], [65, 8], [72, 32], [9], [40, 64], [9], [72], [72], [72], [64], [8], [16], [72], [72], [72], [40, 1], [1], [1, 32], [1], [64, 32], [1]]

def Q8_1 : List (List ℕ) := [[2,8,63,135,274,476,600], [2,8,63,184,274,395,476,600], [2,8,104,106,274,476,577], [2,8,104,107,257,274,476,577], [2,8,104,107,274,476,511,577], [2,8,104,107,274,476,577], [2,8,104,107,274,476,581], [2,8,104,107,274,476,600], [2,8,104,107,282,476,577], [2,8,104,114,274,476,577], [2,8,104,114,282,476,577], [2,8,104,122,135,257,274,577], [2,8,104,122,135,274,476,600], [2,8,104,127,274,476,577], [2,8,104,129,257,274,476,577], [2,8,104,129,274,476,511,577], [2,8,104,129,274,476,577], [2,8,104,129,274,476,581], [2,8,104,129,274,476,600], [2,8,104,129,274,476,616], [2,8,104,129,282,476,577], [2,8,104,130,274,476,577], [2,8,104,130,274,476,581], [2,8,104,130,274,476,600], [2,8,104,131,274,476,577], [2,8,104,133,274,476,577], [2,8,104,135,154,257,274,577], [2,8,104,135,154,274,476,600], [2,8,104,135,219,274,476,577], [2,8,104,135,219,274,577]]

def C8_1 : List (List ℕ) := Q8_1.map decK

def M8_1 : List (List ℕ) := [[33], [1], [36, 20], [36, 64, 16], [1, 32], [36, 20], [36, 20], [36, 1], [36, 1, 20], [36, 20], [36, 1, 20], [5, 16], [20], [36, 1, 20], [36], [1, 32], [36, 20], [36, 20], [36, 1], [36], [36, 1, 20], [36, 20], [36, 20], [33, 36], [36, 20], [36, 20], [5, 8], [68, 8], [36, 8], [24, 20, 36]]

def Q8_2 : List (List ℕ) := [[2,8,104,135,223,274,476,577], [2,8,104,135,235,274,577], [2,8,104,135,239,274,476,577], [2,8,104,135,256,274,476,577], [2,8,104,135,257,274,365,577], [2,8,104,135,257,274,476,577], [2,8,104,135,257,274,476,581], [2,8,104,135,257,274,476,600], [2,8,104,135,257,274,476,614], [2,8,104,135,257,282,476,577], [2,8,104,135,257,338,476,577], [2,8,104,135,257,476,555,577], [2,8,104,135,258,274,476,577], [2,8,104,135,259,274,476,577], [2,8,104,135,265,476,577], [2,8,104,135,265,476,600], [2,8,104,135,274,276,476,577], [2,8,104,135,274,276,577], [2,8,104,135,274,278,476,577], [2,8,104,135,274,303,476,577], [2,8,104,135,274,303,577], [2,8,104,135,274,308,476,577], [2,8,104,135,274,327,476,577], [2,8,104,135,274,327,577], [2,8,104,135,274,339,577], [2,8,104,135,274,365,476,600], [2,8,104,135,274,408,577], [2,8,104,135,274,412,476,577], [2,8,104,135,274,441,577], [2,8,104,135,274,463,476,600]]

def C8_2 : List (List ℕ) := Q8_2.map decK

def M8_2 : List (List ℕ) := [[8, 1, 64], [20, 36], [36, 8], [68], [5, 8], [68], [68], [68], [68], [68], [4], [4], [68], [68], [36, 20], [33, 36], [68, 32], [36], [65, 32], [68, 32], [36], [64, 1, 32, 8], [20], [36, 20], [36, 20], [68, 8], [36, 20], [20, 8], [36, 20], [68]]

def Q8_3 : List (List ℕ) := [[2,8,104,135,274,464,476,600], [2,8,104,135,274,464,577], [2,8,104,135,274,464,600], [2,8,104,135,274,476,481,600], [2,8,104,135,274,476,486,577], [2,8,104,135,274,476,497,577], [2,8,104,135,274,476,511,577], [2,8,104,135,274,476,511,581], [2,8,104,135,274,476,511,600], [2,8,104,135,274,476,577], [2,8,104,135,274,476,578], [2,8,104,135,274,476,580], [2,8,104,135,274,476,581], [2,8,104,135,274,476,584], [2,8,104,135,274,476,587], [2,8,104,135,274,476,592], [2,8,104,135,274,476,595], [2,8,104,135,274,476,600], [2,8,104,135,274,476,614], [2,8,104,135,276,282,476,577], [2,8,104,135,276,282,577], [2,8,104,135,280,476,577], [2,8,104,135,281,476,577], [2,8,104,135,282,476,511,577], [2,8,104,135,282,476,577], [2,8,104,135,282,476,581], [2,8,104,135,282,476,600], [2,8,104,135,312,476,577], [2,8,104,225,274,476,577], [2,8,104,230,274,476,511,577]]

def C8_3 : List (List ℕ) := Q8_3.map decK

def M8_3 : List (List ℕ) := [[68, 32], [36, 20], [36], [32, 64], [4], [32, 1, 64, 8], [32, 8], [32], [32], [36, 20], [36, 20], [36, 20], [36, 20], [36, 20], [36], [36, 20], [36, 20], [33, 36], [36, 20], [68, 16], [20], [36, 1, 20], [36, 20], [32], [36, 1, 20], [32, 1, 20], [33], [36, 1, 20], [36, 20], [32]]

def Q8_4 : List (List ℕ) := [[2,8,104,257,274,331,476,577], [2,8,104,257,274,476,525,577], [2,8,104,260,274,476,577], [2,8,104,274,331,476,577], [2,8,104,274,476,511,525,577], [2,8,104,274,476,511,549,577], [2,8,104,274,476,512,577], [2,8,104,274,476,523,577], [2,8,104,274,476,525,577], [2,8,104,274,476,525,581], [2,8,104,274,476,525,600], [2,8,104,282,476,525,577], [2,8,135,223,274,476,577], [2,8,135,230,274,476,511,577], [2,9,104,147,257,274,476,577], [2,9,104,147,274,476,577], [2,10,104,135,274,476,577], [2,10,104,138,274,476,577], [2,12,104,169,274,476,577], [2,13,104,165,274,476,577], [2,14,63,104,141,274,476,577], [2,14,63,104,169,274,476,577], [2,14,104,109,274,476,577], [2,14,104,135,274,476,577], [2,14,104,141,274,476,577], [2,14,104,163,274,476,577], [2,14,104,169,257,274,476,577], [2,14,104,169,274,476,511,577], [2,14,104,169,274,476,577], [2,14,104,169,274,476,583]]

def C8_4 : List (List ℕ) := Q8_4.map decK

def M8_4 : List (List ℕ) := [[68], [36], [36], [36, 12], [64, 16], [0], [20, 1, 12], [20, 12], [20, 12], [20, 12], [20, 1], [20, 1, 12], [4], [4], [68], [36, 20], [36, 20], [36, 20], [9, 36], [36, 20], [72], [72], [36, 20], [36, 20], [36, 20], [36, 20], [68], [32, 8], [36, 20], [36, 20]]

def Q8_5 : List (List ℕ) := [[2,14,104,169,274,476,600], [2,14,104,169,287,476,577], [2,14,104,274,476,525,577], [2,15,104,135,274,476,577], [2,15,104,169,274,476,577], [2,15,104,274,476,525,577], [2,16,104,135,274,476,577], [2,17,104,135,274,476,577], [2,18,104,135,274,476,577], [2,19,23,135,274,476,600], [2,19,63,135,274,395,476,600], [2,19,63,135,274,476,600], [2,19,104,114,274,476,577], [2,19,104,130,274,476,577], [2,19,104,130,274,476,584], [2,19,104,130,274,476,600], [2,19,104,135,219,274,577], [2,19,104,135,235,274,577], [2,19,104,135,257,338,476,577], [2,19,104,135,265,476,577], [2,19,104,135,265,476,600], [2,19,104,135,274,283,577], [2,19,104,135,274,303,577], [2,19,104,135,274,327,577], [2,19,104,135,274,339,577], [2,19,104,135,274,408,577], [2,19,104,135,274,441,577], [2,19,104,135,274,464,577], [2,19,104,135,274,464,600], [2,19,104,135,274,476,577]]

def C8_5 : List (List ℕ) := Q8_5.map decK

def M8_5 : List (List ℕ) := [[33, 36], [36, 1, 20], [20, 12], [20], [20], [36], [36, 8], [40, 36], [40, 36], [33, 8], [1, 8], [9, 32], [40, 36], [40, 36], [40], [40], [24, 20], [24, 20], [4], [40, 36], [40], [40, 36], [40, 36], [40, 36], [40, 36], [40, 36], [40, 36], [40, 36], [40], [40, 36]]

def Q8_6 : List (List ℕ) := [[2,19,104,135,274,476,579], [2,19,104,135,274,476,581], [2,19,104,135,274,476,582], [2,19,104,135,274,476,584], [2,19,104,135,274,476,587], [2,19,104,135,274,476,592], [2,19,104,135,274,476,595], [2,19,104,135,274,476,600], [2,19,104,135,274,476,614], [2,19,104,135,282,476,577], [2,19,104,135,286,476,577], [2,19,104,135,312,476,577], [2,19,104,138,274,476,577], [2,19,104,141,274,476,577], [2,19,104,147,274,476,577], [2,19,104,165,274,476,577], [2,19,104,169,274,476,577], [2,19,104,169,274,476,584], [2,19,104,169,274,476,600], [2,19,104,225,274,476,577], [2,19,104,274,331,476,577], [2,19,104,274,378,476,600], [2,19,104,274,476,525,577], [2,19,104,274,476,525,584], [2,19,104,274,476,525,600], [2,19,135,223,274,476,577], [2,21,104,135,274,476,600], [2,23,47,135,274,476,600], [2,23,104,114,274,476,577], [2,23,104,126,135,274,476,577]]

def C8_6 : List (List ℕ) := Q8_6.map decK

def M8_6 : List (List ℕ) := [[40, 36], [40, 36], [40, 36], [40], [40, 36], [40, 36], [40, 36], [40], [40, 36], [36, 1, 20], [40, 36], [40, 36], [40, 36], [40, 36], [40, 36], [40, 36], [40, 36], [40], [40], [36, 8], [36, 16], [33, 16], [36, 16], [12, 32], [16, 32], [4], [33, 8, 5], [33, 8], [36, 24], [4]]

def Q8_7 : List (List ℕ) := [[2,23,104,130,274,476,600], [2,23,104,135,264,476,600], [2,23,104,135,265,476,600], [2,23,104,135,274,464,600], [2,23,104,135,274,476,481,577], [2,23,104,135,274,476,581], [2,23,104,135,274,476,584], [2,23,104,135,274,476,592], [2,23,104,135,274,476,600], [2,23,104,138,274,476,600], [2,23,104,169,274,476,600], [2,23,104,196,274,476,600], [2,23,104,201,274,476,600], [2,23,104,274,378,476,600], [2,23,104,274,476,525,600], [2,23,135,274,476,511,600], [2,24,104,257,274,320,476,577], [2,24,104,274,320,476,577], [2,25,104,135,274,476,577], [2,25,104,196,274,476,577], [2,26,104,135,274,476,577], [2,27,32,104,135,274,476,577], [2,28,104,135,257,274,476,577], [2,28,104,135,274,476,577], [2,28,104,257,274,331,476,577], [2,28,104,274,331,476,577], [2,29,104,135,274,476,577], [2,30,104,135,274,476,577], [2,31,104,135,274,476,577], [2,32,63,104,135,274,476,577]]

def C8_7 : List (List ℕ) := Q8_7.map decK

def M8_7 : List (List ℕ) := [[36, 8], [36, 8], [36, 8], [36, 8], [4], [36], [36], [36], [36, 8], [36, 8], [36, 8], [36, 8], [8, 32], [36, 16], [20, 32], [4, 1], [68], [36, 12], [36, 20], [36, 20], [40, 36], [8, 64], [68, 2], [36, 1, 20, 34], [68, 2], [36, 1, 12, 34], [36, 8], [36, 20], [36, 8], [8, 64]]

def Q8_8 : List (List ℕ) := [[2,32,104,107,274,476,577], [2,32,104,122,135,274,476,577], [2,32,104,129,274,476,577], [2,32,104,135,154,274,476,577], [2,32,104,135,257,274,476,577], [2,32,104,135,257,338,476,577], [2,32,104,135,264,476,577], [2,32,104,135,274,327,476,577], [2,32,104,135,274,327,577], [2,32,104,135,274,365,476,577], [2,32,104,135,274,463,476,577], [2,32,104,135,274,476,488,577], [2,32,104,135,274,476,511,577], [2,32,104,135,274,476,577], [2,32,104,135,274,476,588], [2,32,104,135,274,476,600], [2,32,104,135,282,476,577], [2,32,104,135,318,476,577], [2,32,104,201,274,476,577], [2,32,104,230,274,476,577], [2,32,104,274,476,525,577], [2,32,135,274,476,600], [2,33,104,135,274,476,577], [2,33,104,274,320,476,577], [2,34,104,169,274,476,577], [2,35,104,135,274,476,577], [2,36,104,135,274,476,577], [2,37,104,135,274,476,577], [2,38,104,135,274,339,577], [2,38,104,135,274,476,577]]

def C8_8 : List (List ℕ) := Q8_8.map decK

def M8_8 : List (List ℕ) := [[36, 34], [20, 2], [36, 34], [68, 2], [68, 2], [5, 2], [36, 34], [12, 64, 32, 2], [36, 34], [68, 2], [68, 2], [32, 8], [8, 1, 32], [36, 34], [36, 1, 34], [36, 1, 8, 34], [36, 1, 34], [36, 1], [36, 1, 34], [36, 1, 34], [20, 18], [18, 3], [36, 10], [36, 18], [36, 34], [32, 8], [40, 36], [36, 8], [36, 10], [36, 10]]

def Q8_9 : List (List ℕ) := [[2,38,104,135,274,476,589], [2,38,104,135,274,476,600], [2,38,104,169,274,476,577], [2,38,104,196,274,476,577], [2,38,104,217,274,476,577], [2,38,104,274,378,476,577], [2,38,104,274,476,525,577], [2,38,135,274,476,600], [2,40,104,274,378,476,577], [2,41,104,274,374,476,577], [2,42,63,104,213,274,476,577], [2,42,63,104,274,378,476,577], [2,42,104,135,274,476,577], [2,42,104,213,274,476,577], [2,42,104,251,274,476,577], [2,42,104,257,274,378,476,577], [2,42,104,274,372,476,577], [2,42,104,274,378,476,511,577], [2,42,104,274,378,476,577], [2,42,104,274,378,476,591], [2,42,104,274,378,476,600], [2,42,104,274,476,525,577], [2,42,104,300,378,476,577], [2,43,104,135,274,476,577], [2,43,104,274,378,476,577], [2,43,104,274,476,525,577], [2,44,104,135,274,476,577], [2,45,104,135,274,476,577], [2,46,104,135,274,476,577], [2,47,63,135,184,274,476,600]]

def C8_9 : List (List ℕ) := Q8_9.map decK

def M8_9 : List (List ℕ) := [[33, 10], [33, 8], [36, 10], [36, 10], [34, 8], [36, 18], [36, 18], [18, 6], [17, 36], [36, 12], [72], [72], [36, 20], [36, 20], [36, 20], [68], [36, 12], [32, 16], [36, 12], [36, 12], [33, 36], [20, 12], [36, 1, 12], [20], [12], [36], [40, 36], [36, 8], [40, 36], [1, 8]]

def Q8_10 : List (List ℕ) := [[2,47,63,135,274,476,600], [2,47,104,114,274,476,577], [2,47,104,130,274,476,577], [2,47,104,130,274,476,592], [2,47,104,130,274,476,600], [2,47,104,135,219,274,577], [2,47,104,135,235,274,577], [2,47,104,135,257,338,476,577], [2,47,104,135,265,476,577], [2,47,104,135,265,476,600], [2,47,104,135,274,296,577], [2,47,104,135,274,303,577], [2,47,104,135,274,327,577], [2,47,104,135,274,339,577], [2,47,104,135,274,408,577], [2,47,104,135,274,441,577], [2,47,104,135,274,464,577], [2,47,104,135,274,464,600], [2,47,104,135,274,476,577], [2,47,104,135,274,476,581], [2,47,104,135,274,476,584], [2,47,104,135,274,476,585], [2,47,104,135,274,476,587], [2,47,104,135,274,476,590], [2,47,104,135,274,476,592], [2,47,104,135,274,476,595], [2,47,104,135,274,476,600], [2,47,104,135,274,476,614], [2,47,104,135,282,476,577], [2,47,104,135,299,476,577]]

def C8_10 : List (List ℕ) := Q8_10.map decK

def M8_10 : List (List ℕ) := [[9, 32], [40, 36], [40, 36], [40], [40], [24, 20], [24, 20], [4], [40, 36], [40], [40, 36], [40, 36], [40, 36], [40, 36], [40, 36], [40, 36], [40, 36], [40], [40, 36], [40, 36], [40, 36], [40, 36], [40, 36], [40, 36], [40], [40, 36], [40], [40, 36], [36, 1, 20], [40, 36]]

def Q8_11 : List (List ℕ) := [[2,47,104,135,312,476,577], [2,47,104,169,274,476,600], [2,47,104,196,274,476,577], [2,47,104,213,274,476,577], [2,47,104,225,274,476,577], [2,47,104,274,320,476,577], [2,47,104,274,331,476,577], [2,47,104,274,374,476,577], [2,47,104,274,378,476,577], [2,47,104,274,378,476,592], [2,47,104,274,378,476,600], [2,47,104,274,476,525,577], [2,47,104,274,476,525,592], [2,47,104,274,476,525,600], [2,47,135,223,274,476,577], [2,48,104,135,274,476,577], [2,49,104,135,274,476,577], [2,49,104,274,378,476,577], [2,50,104,135,274,476,577], [2,50,104,169,274,476,577], [2,51,104,135,274,476,577], [2,52,104,135,274,476,577], [2,53,104,135,274,476,577], [2,54,104,135,274,476,577], [2,54,104,135,274,476,593], [2,54,104,135,274,476,600], [2,54,104,169,274,476,577], [2,54,104,274,378,476,577], [2,54,104,274,476,525,577], [2,55,104,274,378,476,577]]

def C8_11 : List (List ℕ) := Q8_11.map decK

def M8_11 : List (List ℕ) := [[40, 36], [33, 8], [40, 36], [40, 36], [36, 8], [48, 36], [36, 16], [48, 36], [48, 36], [48], [48], [36, 16], [12, 32], [16, 32], [4], [40, 36], [40, 36], [48, 36], [40, 36], [40, 36], [20], [40, 36], [40, 36], [40, 36], [40], [40], [40, 36], [48, 36], [36, 16], [36, 34]]

def Q8_12 : List (List ℕ) := [[2,56,104,135,274,476,577], [2,56,104,147,274,476,577], [2,57,104,135,274,476,577], [2,58,104,135,274,476,577], [2,59,104,135,274,476,577], [2,60,104,135,274,441,577], [2,60,104,135,274,476,577], [2,60,104,135,274,476,594], [2,60,104,135,274,476,600], [2,60,104,138,274,476,577], [2,60,104,145,274,476,577], [2,60,104,169,274,476,577], [2,60,104,274,378,476,577], [2,60,104,274,476,525,577], [2,60,135,274,476,600], [2,61,104,135,274,476,577], [2,63,67,104,135,274,476,577], [2,63,67,104,225,274,476,577], [2,63,67,104,274,476,525,577], [2,63,81,135,230,274,476,577], [2,63,104,107,135,274,476,600], [2,63,104,122,135,230,274,577], [2,63,104,122,135,274,600], [2,63,104,126,135,274,476,577], [2,63,104,126,135,274,577], [2,63,104,129,135,274,476,600], [2,63,104,130,135,274,476,600], [2,63,104,130,274,476,600], [2,63,104,135,154,230,274,577], [2,63,104,135,154,274,600]]

def C8_12 : List (List ℕ) := Q8_12.map decK

def M8_12 : List (List ℕ) := [[36, 10], [36, 10], [32, 8], [36, 8], [40, 36], [36, 10], [36, 10], [33, 10], [33, 8], [36, 10], [34, 8], [36, 10], [36, 18], [36, 18], [18, 6], [36, 10], [8, 64], [8, 64], [9, 32], [1], [20], [1], [17, 5], [36, 5], [5, 16], [20], [20, 8], [9, 36], [4], [9, 5]]

def Q8_13 : List (List ℕ) := [[2,63,104,135,190,274,476,577], [2,63,104,135,219,230,274,577], [2,63,104,135,223,274,577], [2,63,104,135,225,274,476,600], [2,63,104,135,228,274,476,577], [2,63,104,135,230,257,274,577], [2,63,104,135,230,274,365,577], [2,63,104,135,230,274,463,577], [2,63,104,135,230,274,476,577], [2,63,104,135,230,274,476,595], [2,63,104,135,230,274,476,600], [2,63,104,135,230,274,511,577], [2,63,104,135,230,312,476,577], [2,63,104,135,257,274,600], [2,63,104,135,257,338,577], [2,63,104,135,265,476,600], [2,63,104,135,274,308,577], [2,63,104,135,274,338,476,600], [2,63,104,135,274,365,600], [2,63,104,135,274,463,600], [2,63,104,135,274,464,600], [2,63,104,135,274,476,481,577], [2,63,104,135,274,476,525,600], [2,63,104,135,274,476,549,577], [2,63,104,135,274,476,600], [2,63,104,135,274,481,577], [2,63,104,135,274,497,577], [2,63,104,135,274,511,525,577], [2,63,104,135,274,511,600], [2,63,104,135,282,476,577]]

def C8_13 : List (List ℕ) := Q8_13.map decK

def M8_13 : List (List ℕ) := [[4, 16], [16], [9, 4], [20, 8], [12], [4], [4], [4], [4], [4], [12], [8, 4], [4], [9, 5], [5], [9, 36], [9, 32], [12], [9, 5], [9, 5], [9, 36], [5, 20], [32], [32], [9, 36], [5], [9, 32, 4], [64, 4], [9], [36, 1]]

def Q8_14 : List (List ℕ) := [[2,63,104,135,312,476,600], [2,63,104,135,318,338,476,577], [2,63,104,141,230,274,476,577], [2,63,104,141,274,476,600], [2,63,104,169,245,274,476,577], [2,63,104,169,274,476,600], [2,63,104,213,230,274,476,577], [2,63,104,213,274,476,600], [2,63,104,225,230,274,476,577], [2,63,104,225,274,476,600], [2,63,104,230,274,338,476,577], [2,63,104,230,274,476,525,577], [2,63,104,274,378,415,476,577], [2,63,104,274,378,476,600], [2,63,104,274,476,525,549,577], [2,63,104,274,476,525,600], [2,63,104,274,511,525,577], [2,63,135,230,274,476,511,577], [2,63,135,274,308,577], [2,63,135,274,476,511,600], [2,63,184,274,308,395,600], [2,63,184,274,308,395,619], [2,64,104,135,274,476,577], [2,64,104,274,476,525,577], [2,65,104,135,274,463,476,577], [2,65,104,135,274,476,577], [2,65,104,274,463,476,518,577], [2,65,104,274,476,518,577], [2,66,104,135,274,476,577], [2,67,104,107,274,476,577]]

def C8_14 : List (List ℕ) := Q8_14.map decK

def M8_14 : List (List ℕ) := [[9, 5], [4, 16], [4], [9, 36], [4], [9, 36], [4], [9, 36], [4], [9, 36], [4], [4], [4], [17, 36], [16], [33, 36], [36], [1], [20, 17], [5], [33, 4], [33, 4], [36, 8], [36], [132, 64, 2, 20], [36, 20], [12, 2], [20, 48, 12], [36, 8], [36, 20, 34]]

def Q8_15 : List (List ℕ) := [[2,67,104,122,135,274,476,577], [2,67,104,122,135,274,577], [2,67,104,129,274,476,577], [2,67,104,135,154,274,476,577], [2,67,104,135,154,274,577], [2,67,104,135,257,274,476,577], [2,67,104,135,274,365,476,577], [2,67,104,135,274,365,577], [2,67,104,135,274,463,476,577], [2,67,104,135,274,476,481,577], [2,67,104,135,274,476,511,577], [2,67,104,135,274,476,577], [2,67,104,135,274,476,596], [2,67,104,135,274,476,600], [2,67,104,135,313,476,577], [2,67,104,169,274,476,577], [2,67,104,225,274,476,577], [2,67,104,230,274,476,577], [2,67,104,257,274,476,525,577], [2,67,104,260,274,476,577], [2,67,104,274,378,476,577], [2,67,104,274,463,476,525,577], [2,67,104,274,476,481,525,577], [2,67,104,274,476,511,525,577], [2,67,104,274,476,516,577], [2,67,104,274,476,525,577], [2,67,104,274,476,525,596], [2,67,104,274,476,525,600], [2,67,104,274,476,549,577], [2,67,104,313,476,525,577]]

def C8_15 : List (List ℕ) := Q8_15.map decK

def M8_15 : List (List ℕ) := [[36, 2], [20, 18], [36, 20, 34], [68, 36, 2], [12, 18], [68, 2], [68, 20, 2], [12, 34], [68, 2, 20], [20, 32, 5], [12, 1, 64], [36, 1, 20, 34], [36, 1, 20, 34], [36, 1, 8], [36, 1, 20, 34], [36, 1, 20, 34], [36, 1, 20, 34], [36], [36, 2], [36, 34], [36, 1, 12, 34], [12, 2], [5, 12], [96, 16], [20, 12, 18], [20, 12, 18], [20, 1, 12, 18], [20, 1, 32], [20], [20, 1, 12, 18]]

def Q8_16 : List (List ℕ) := [[2,67,135,274,476,511,525,577], [2,67,135,274,476,511,577], [2,67,135,274,476,600], [2,67,184,274,476,511,525,577], [2,67,274,395,476,511,525,577], [2,67,274,476,511,525,577], [2,67,274,476,525,600], [2,68,104,135,274,476,577], [2,68,104,274,378,476,577], [2,69,104,135,274,476,577], [2,69,104,274,374,476,577], [2,70,104,135,274,476,577], [2,71,104,135,274,476,577], [2,71,104,135,274,476,597], [2,71,104,135,274,476,600], [2,71,104,169,274,476,577], [2,71,104,213,274,476,577], [2,71,104,217,274,476,577], [2,71,104,274,378,476,577], [2,71,104,274,378,476,597], [2,71,104,274,378,476,600], [2,71,104,274,380,476,577], [2,71,104,274,476,525,577], [2,71,135,274,476,511,577], [2,71,135,274,476,600], [2,71,274,378,476,511,577], [2,71,274,378,476,600], [2,72,104,135,274,476,600], [2,73,104,135,274,476,577], [2,73,104,274,476,525,577]]

def C8_16 : List (List ℕ) := Q8_16.map decK

def M8_16 : List (List ℕ) := [[16], [16], [18, 3], [16], [16], [8, 32], [10, 3], [32, 8], [32, 16], [40, 36], [48, 36], [40, 36], [36, 10], [36, 10], [9, 32], [36, 10], [36, 10], [36], [36, 18], [36, 18], [17, 32], [36], [36, 18], [16, 1], [18, 6], [16, 1], [18, 10], [36, 8], [36, 34], [20, 18]]

def Q8_17 : List (List ℕ) := [[2,74,104,135,274,476,577], [2,74,104,274,378,476,577], [2,75,104,135,274,476,577], [2,75,104,169,274,476,577], [2,76,104,135,274,476,577], [2,76,104,165,274,476,577], [2,77,104,135,274,476,577], [2,78,104,135,274,476,577], [2,78,104,135,274,476,599], [2,78,104,135,274,476,600], [2,78,104,141,274,476,577], [2,78,104,145,274,476,577], [2,78,104,169,274,476,577], [2,78,104,169,274,476,599], [2,78,104,169,274,476,600], [2,78,104,171,274,476,577], [2,78,104,274,378,476,577], [2,78,104,274,476,525,577], [2,78,135,274,476,511,577], [2,78,135,274,476,600], [2,78,169,274,476,511,577], [2,78,169,274,476,600], [2,79,104,135,274,476,577], [2,79,104,169,274,476,577], [2,79,104,274,378,476,577], [2,80,104,135,274,476,577], [2,80,104,169,274,476,577], [2,81,104,114,274,476,577], [2,81,104,126,135,274,476,577], [2,81,104,130,274,476,577]]

def C8_17 : List (List ℕ) := Q8_17.map decK

def M8_17 : List (List ℕ) := [[36, 10], [36, 18], [32, 8], [32, 8], [40, 36], [40, 36], [40, 36], [36, 10], [36, 10], [9, 32], [36, 10], [36], [36, 10], [36, 10], [9, 32], [36], [36, 18], [36, 18], [16, 1], [18, 6], [16, 1], [18, 6], [36, 10], [36, 10], [36, 18], [36, 10], [36, 10], [32, 8], [36], [32, 8]]

def Q8_18 : List (List ℕ) := [[2,81,104,135,219,274,577], [2,81,104,135,235,274,577], [2,81,104,135,257,338,476,577], [2,81,104,135,265,476,577], [2,81,104,135,274,303,577], [2,81,104,135,274,327,577], [2,81,104,135,274,339,577], [2,81,104,135,274,408,577], [2,81,104,135,274,441,577], [2,81,104,135,274,464,577], [2,81,104,135,274,476,481,577], [2,81,104,135,274,476,577], [2,81,104,135,274,476,595], [2,81,104,135,281,476,577], [2,81,104,135,282,476,577], [2,81,104,135,311,476,577], [2,81,104,135,312,476,577], [2,81,104,137,274,476,577], [2,81,104,138,274,476,577], [2,81,104,140,274,476,577], [2,81,104,141,274,476,577], [2,81,104,147,274,476,577], [2,81,104,165,274,476,577], [2,81,104,169,274,476,577], [2,81,104,195,274,476,577], [2,81,104,196,274,476,577], [2,81,104,200,274,476,577], [2,81,104,201,274,476,577], [2,81,104,212,274,476,577], [2,81,104,213,274,476,577]]

def C8_18 : List (List ℕ) := Q8_18.map decK

def M8_18 : List (List ℕ) := [[16, 8], [16, 8], [4], [32, 8], [32, 8], [32, 8], [32, 8], [32, 8], [32, 8], [96, 8], [32, 20], [32, 8], [20], [36, 8], [36, 1, 20], [32, 8], [12, 1], [32, 8], [32, 8], [32, 8], [32, 8], [32, 8], [32, 8], [32, 8], [32, 8], [32, 8], [36, 8], [12, 1], [32, 8], [32, 8]]

def Q8_19 : List (List ℕ) := [[2,81,104,224,274,476,577], [2,81,104,225,274,476,577], [2,81,104,274,320,476,577], [2,81,104,274,331,476,577], [2,81,104,274,374,476,577], [2,81,104,274,378,476,577], [2,81,104,274,476,518,577], [2,81,104,274,476,525,577], [2,81,135,274,476,497,577], [2,82,104,135,274,476,577], [2,83,104,135,274,476,577], [2,84,104,135,274,476,577], [2,85,104,129,274,476,577], [2,85,104,135,274,476,577], [2,85,104,135,274,476,581], [2,85,104,135,274,476,600], [2,85,104,274,476,525,577], [2,86,104,135,274,476,577], [2,87,104,169,274,476,577], [2,88,104,135,274,476,577], [2,88,104,135,274,476,584], [2,88,104,135,274,476,600], [2,88,104,169,274,476,577], [2,88,104,274,378,476,577], [2,88,104,274,476,525,577], [2,89,104,135,274,476,577], [2,90,104,135,274,476,577], [2,90,104,135,274,476,614], [2,91,104,135,264,476,577], [2,91,104,135,274,476,577]]

def C8_19 : List (List ℕ) := Q8_19.map decK

def M8_19 : List (List ℕ) := [[32, 8], [12, 1], [32, 16], [20, 1], [32, 16], [32, 16], [16, 32], [36], [64], [36, 8], [36, 8], [40, 36], [32, 8], [40, 36], [40], [40], [20, 32], [40, 36], [40, 36], [40, 36], [40], [40], [40, 36], [36, 16], [36, 16], [36, 8], [36, 8], [32, 8], [32, 8], [36, 8]]

def Q8_20 : List (List ℕ) := [[2,91,104,135,274,476,587], [2,91,104,135,274,476,600], [2,91,104,169,274,476,577], [2,91,104,274,378,476,577], [2,91,104,274,476,525,577], [2,92,104,135,274,476,577], [2,93,104,135,274,476,577], [2,94,104,135,274,476,577], [2,95,104,274,378,476,577], [2,96,104,135,274,476,577], [2,96,104,135,274,476,592], [2,96,104,135,274,476,600], [2,96,104,169,274,476,577], [2,96,104,274,378,476,577], [2,96,104,274,476,525,577], [2,97,104,135,274,476,577], [2,98,104,135,274,476,577], [2,99,104,135,274,463,577], [2,99,104,135,274,476,577], [2,99,104,135,274,476,595], [2,99,104,135,274,476,600], [2,99,104,169,274,476,577], [2,99,104,274,378,476,577], [2,99,104,274,476,525,577], [2,100,104,135,274,476,577], [2,100,104,274,476,525,577], [2,101,104,135,274,476,577], [2,101,104,274,378,476,577], [2,102,104,135,274,476,577], [2,103,104,135,274,476,577]]

def C8_20 : List (List ℕ) := Q8_20.map decK

def M8_20 : List (List ℕ) := [[32, 8], [33, 8], [36, 8], [36, 16], [36], [36, 10], [36, 10], [40, 36], [48, 36], [40, 36], [40], [40], [36, 8], [48, 36], [36, 16], [40, 36], [36, 10], [72], [40, 36], [40], [9, 32], [40, 36], [48, 36], [36, 16], [36, 10], [20, 34], [36, 10], [36, 18], [40, 36], [36, 10]]

def Q8_21 : List (List ℕ) := [[2,103,104,169,274,476,577], [2,104,105,135,338,476,577], [2,104,106,135,274,476,511,577], [2,104,107,126,274,476,511,577], [2,104,107,126,274,476,577], [2,104,107,135,189,274,476,577], [2,104,107,135,223,274,476,577], [2,104,107,135,239,274,476,577], [2,104,107,135,274,308,476,577], [2,104,107,135,274,412,476,577], [2,104,107,135,274,476,497,577], [2,104,107,135,274,476,511,577], [2,104,107,135,274,476,511,600], [2,104,107,135,338,476,511,577], [2,104,107,274,338,476,511,577], [2,104,107,274,476,481,577], [2,104,107,274,476,511,525,577], [2,104,107,282,476,577], [2,104,108,135,338,476,577], [2,104,109,169,274,476,511,577], [2,104,111,135,338,476,511,577], [2,104,112,135,257,274,476,577], [2,104,112,135,274,308,476,577], [2,104,112,135,274,476,577], [2,104,113,274,476,577], [2,104,114,135,274,476,511,577], [2,104,114,274,303,577], [2,104,114,274,476,511,577], [2,104,114,274,476,577], [2,104,114,274,476,600]]

def C8_21 : List (List ℕ) := Q8_21.map decK

def M8_21 : List (List ℕ) := [[36, 10], [2], [18], [1, 32], [18, 3], [3, 16, 34], [34], [34], [18, 32], [18], [18], [18], [2], [2], [32], [10, 18], [16, 10], [18, 3], [2], [18], [2], [34], [64, 8], [18, 3, 34, 8], [18, 4], [18], [18, 4], [4, 10, 1], [18, 4], [18, 12, 3]]

def Q8_22 : List (List ℕ) := [[2,104,114,282,476,577], [2,104,117,135,274,476,577], [2,104,118,274,476,577], [2,104,122,135,274,481,577], [2,104,122,135,274,511,525,577], [2,104,122,135,282,476,577], [2,104,123,135,274,476,577], [2,104,124,135,274,476,497,577], [2,104,124,135,274,476,577], [2,104,125,135,274,476,577], [2,104,126,129,274,476,511,577], [2,104,126,129,274,476,577], [2,104,126,135,184,274,476,600], [2,104,126,135,223,274,476,577], [2,104,126,135,230,274,476,577], [2,104,126,135,239,274,476,577], [2,104,126,135,257,274,476,577], [2,104,126,135,259,274,476,577], [2,104,126,135,264,274,476,577], [2,104,126,135,274,318,476,577], [2,104,126,135,274,334,476,577], [2,104,126,135,274,338,476,577], [2,104,126,135,274,395,476,600], [2,104,126,135,274,412,476,577], [2,104,126,135,274,476,511,577], [2,104,126,135,274,476,511,600], [2,104,126,135,274,476,549,577], [2,104,126,135,274,476,555,577], [2,104,126,135,274,476,558,577], [2,104,126,135,274,476,577]]

def C8_22 : List (List ℕ) := Q8_22.map decK

def M8_22 : List (List ℕ) := [[18, 3], [10, 3, 18], [18, 4], [8], [8], [2], [8, 1], [18, 8], [18, 10], [8, 1], [1, 32], [18, 3], [0], [34, 8], [1, 34], [34], [34], [2], [34], [18, 32], [18, 1], [18], [0], [18], [32], [32], [0], [18], [18], [18, 8]]

def Q8_23 : List (List ℕ) := [[2,104,126,135,274,476,577,600], [2,104,126,135,274,476,577,616], [2,104,126,135,274,476,577,630], [2,104,126,135,274,476,600], [2,104,126,184,274,395,476,600], [2,104,126,230,274,476,511,577], [2,104,126,230,274,476,577], [2,104,126,274,476,511,525,577], [2,104,126,274,476,511,549,577], [2,104,126,274,476,525,577], [2,104,127,135,274,476,511,577], [2,104,128,135,274,476,511,577], [2,104,128,274,476,511,577], [2,104,128,274,476,577], [2,104,129,135,221,274,476,577], [2,104,129,135,223,274,476,577], [2,104,129,135,239,274,476,577], [2,104,129,135,274,308,476,577], [2,104,129,135,274,412,476,577], [2,104,129,135,274,476,497,577], [2,104,129,135,274,476,511,577], [2,104,129,135,274,476,511,600], [2,104,129,135,274,476,511,606], [2,104,129,135,274,476,511,616], [2,104,129,257,338,476,577], [2,104,129,274,338,476,511,577], [2,104,129,274,476,481,577], [2,104,129,274,476,511,525,577], [2,104,129,282,476,577], [2,104,130,135,274,476,511,577]]

def C8_23 : List (List ℕ) := Q8_23.map decK

def M8_23 : List (List ℕ) := [[18, 3], [18], [3, 18], [34, 8], [0], [32], [2], [16], [0], [16, 10], [18], [18], [20, 1, 10], [18, 4], [34, 48], [34], [34], [18, 32, 8], [18], [18], [18], [2], [0], [32], [2], [2], [10, 18], [16, 10], [18, 3], [18, 8]]

def Q8_24 : List (List ℕ) := [[2,104,130,135,274,476,511,600], [2,104,130,265,476,577], [2,104,130,265,476,600], [2,104,130,274,464,577], [2,104,130,274,464,600], [2,104,130,274,476,511,577], [2,104,130,274,476,511,600], [2,104,130,274,476,577], [2,104,130,274,476,581], [2,104,130,274,476,584], [2,104,130,274,476,592], [2,104,130,274,476,600], [2,104,130,274,476,616], [2,104,130,274,476,620], [2,104,131,135,274,476,511,577], [2,104,132,274,476,577], [2,104,132,274,476,600], [2,104,133,135,274,476,511,577], [2,104,134,135,274,476,511,577], [2,104,134,274,476,511,577], [2,104,134,274,476,577], [2,104,134,274,476,600], [2,104,135,139,274,476,577], [2,104,135,145,274,476,511,577], [2,104,135,150,274,476,511,577], [2,104,135,154,274,481,577], [2,104,135,154,274,511,525,577], [2,104,135,154,282,476,577], [2,104,135,155,274,476,577], [2,104,135,156,274,476,577]]

def C8_24 : List (List ℕ) := Q8_24.map decK

def M8_24 : List (List ℕ) := [[32], [18, 4], [6, 18], [18, 4], [18, 4], [20, 1, 10], [5, 16], [18, 4], [18, 4], [18, 4], [18, 4], [6, 18], [18, 4], [6, 18], [18], [18, 4], [18, 6], [18], [18], [20, 1, 10], [18, 4], [18, 6], [18, 4], [18], [18], [4, 1], [4], [34], [18, 4, 3], [18, 4]]

def Q8_25 : List (List ℕ) := [[2,104,135,157,274,476,577], [2,104,135,158,274,476,577], [2,104,135,159,230,274,476,577], [2,104,135,159,274,338,476,577], [2,104,135,159,274,395,476,600], [2,104,135,159,274,476,549,577], [2,104,135,159,274,476,577], [2,104,135,159,274,476,600], [2,104,135,169,239,274,476,577], [2,104,135,169,274,476,511,577], [2,104,135,171,274,476,511,577], [2,104,135,184,274,278,476,577], [2,104,135,184,274,298,476,577], [2,104,135,184,274,329,476,577], [2,104,135,184,274,370,476,600], [2,104,135,184,274,443,476,577], [2,104,135,184,274,476,481,600], [2,104,135,184,274,476,488,577], [2,104,135,184,274,476,493,600], [2,104,135,184,274,476,495,577], [2,104,135,184,282,476,511,577], [2,104,135,184,308,338,476,577], [2,104,135,185,274,476,511,577], [2,104,135,188,274,577], [2,104,135,189,274,476,577], [2,104,135,190,274,476,511,577], [2,104,135,191,274,577], [2,104,135,192,274,476,577], [2,104,135,197,274,577], [2,104,135,201,274,476,511,577]]

def C8_25 : List (List ℕ) := Q8_25.map decK

def M8_25 : List (List ℕ) := [[6, 18], [18, 4], [68, 2], [18], [64], [32], [18, 4], [5, 32], [34], [18], [18], [18, 4], [18], [18], [64], [18], [32, 4], [18], [32], [18], [18], [34, 16], [2, 1], [10, 4], [6, 1, 12, 18], [3, 12], [10, 4], [6, 1, 12, 18], [10, 4], [18]]

def Q8_26 : List (List ℕ) := [[2,104,135,204,274,577], [2,104,135,211,274,476,577], [2,104,135,217,274,476,511,577], [2,104,135,218,274,577], [2,104,135,219,223,230,274,577], [2,104,135,219,223,274,577], [2,104,135,219,230,274,511,577], [2,104,135,219,274,511,577], [2,104,135,219,274,577], [2,104,135,219,274,600], [2,104,135,220,274,476,577], [2,104,135,221,274,476,577], [2,104,135,222,274,476,577], [2,104,135,223,230,274,476,577], [2,104,135,223,274,338,476,577], [2,104,135,223,274,476,525,577], [2,104,135,223,274,476,577], [2,104,135,223,274,476,600], [2,104,135,225,274,476,511,577], [2,104,135,227,274,476,511,577], [2,104,135,228,274,476,511,577], [2,104,135,229,274,476,511,577], [2,104,135,230,239,274,476,577], [2,104,135,230,274,308,476,577], [2,104,135,230,274,370,476,577], [2,104,135,230,274,412,476,577], [2,104,135,230,274,476,481,577], [2,104,135,230,274,476,485,577], [2,104,135,230,274,476,493,577], [2,104,135,230,274,476,496,577]]

def C8_26 : List (List ℕ) := Q8_26.map decK

def M8_26 : List (List ℕ) := [[10, 4], [18, 4], [18], [10, 4], [2], [6, 1, 34], [6], [18, 4], [10, 4], [12, 3, 10], [6, 1], [6, 1, 18], [6, 1], [2, 4], [6], [18], [6, 1, 18], [5, 3], [18, 32], [18], [4, 2, 1], [18], [34, 4], [2, 4], [68, 2], [18, 4], [18, 1], [18, 1], [18, 1], [18]]

def Q8_27 : List (List ℕ) := [[2,104,135,230,274,476,497,577], [2,104,135,230,274,476,506,577], [2,104,135,230,274,476,511,577], [2,104,135,230,274,476,511,600], [2,104,135,231,274,476,577], [2,104,135,234,274,577], [2,104,135,235,239,274,577], [2,104,135,235,274,511,577], [2,104,135,235,274,577], [2,104,135,235,274,600], [2,104,135,236,274,476,577], [2,104,135,237,274,476,577], [2,104,135,238,274,476,577], [2,104,135,239,245,274,476,577], [2,104,135,239,274,338,476,577], [2,104,135,239,274,476,525,577], [2,104,135,239,274,476,577], [2,104,135,239,274,476,600], [2,104,135,250,338,476,577], [2,104,135,253,338,476,511,577], [2,104,135,256,338,476,577], [2,104,135,257,274,278,476,577], [2,104,135,257,274,476,481,577], [2,104,135,257,282,476,577], [2,104,135,257,308,338,476,577], [2,104,135,257,327,338,577], [2,104,135,257,338,476,511,577], [2,104,135,257,338,476,577], [2,104,135,257,338,476,600], [2,104,135,257,338,476,614]]

def C8_27 : List (List ℕ) := Q8_27.map decK

def M8_27 : List (List ℕ) := [[2, 4], [18, 1], [18, 4], [4, 2], [18, 4], [10, 4], [12, 1, 34], [18, 4], [10, 4], [10, 6], [6, 1], [6, 1, 18], [6, 1], [2, 4], [18], [33, 18], [36, 3, 18], [5, 3], [2], [2], [2], [2], [18], [34], [2, 16], [2], [2], [2], [2, 1], [2]]

def Q8_28 : List (List ℕ) := [[2,104,135,257,476,560,577], [2,104,135,258,274,476,481,577], [2,104,135,259,274,476,600], [2,104,135,259,338,476,511,577], [2,104,135,259,338,476,577], [2,104,135,260,274,476,511,577], [2,104,135,262,274,476,511,577], [2,104,135,264,274,476,481,577], [2,104,135,264,338,476,511,577], [2,104,135,265,464,577], [2,104,135,265,464,600], [2,104,135,265,476,511,577], [2,104,135,265,476,511,600], [2,104,135,265,476,577], [2,104,135,265,476,587], [2,104,135,265,476,600], [2,104,135,268,476,577], [2,104,135,268,476,600], [2,104,135,269,476,577], [2,104,135,269,476,600], [2,104,135,271,476,577], [2,104,135,271,476,600], [2,104,135,273,476,511,577], [2,104,135,273,476,577], [2,104,135,273,476,600], [2,104,135,274,276,577], [2,104,135,274,278,395,476,577], [2,104,135,274,278,476,577], [2,104,135,274,282,476,481,577], [2,104,135,274,282,476,511,577]]

def C8_28 : List (List ℕ) := Q8_28.map decK

def M8_28 : List (List ℕ) := [[2], [18], [6, 3], [2], [2], [34, 1], [2, 1], [18], [2], [18, 4], [18, 4], [20, 1, 10], [6, 1], [18, 4], [18, 4], [18, 6], [18, 4], [18, 6], [18, 4], [18, 6], [18, 4], [18, 6], [20, 1, 10], [18, 4], [18, 6], [18, 4], [10, 4], [6, 34, 10], [18, 10], [3]]

def Q8_29 : List (List ℕ) := [[2,104,135,274,283,577], [2,104,135,274,285,395,476,577], [2,104,135,274,285,476,577], [2,104,135,274,289,476,577], [2,104,135,274,293,577], [2,104,135,274,294,476,577], [2,104,135,274,296,577], [2,104,135,274,298,476,577], [2,104,135,274,302,577], [2,104,135,274,303,308,577], [2,104,135,274,303,577], [2,104,135,274,303,600], [2,104,135,274,303,618], [2,104,135,274,305,476,577], [2,104,135,274,306,476,577], [2,104,135,274,307,476,577], [2,104,135,274,308,331,476,577], [2,104,135,274,308,338,476,577], [2,104,135,274,308,358,476,577], [2,104,135,274,308,476,525,577], [2,104,135,274,308,476,577], [2,104,135,274,308,476,600], [2,104,135,274,308,476,614], [2,104,135,274,308,476,619], [2,104,135,274,318,476,481,577], [2,104,135,274,323,476,511,577], [2,104,135,274,327,338,356,577], [2,104,135,274,327,338,511,577], [2,104,135,274,327,356,577], [2,104,135,274,327,511,577]]

def C8_29 : List (List ℕ) := Q8_29.map decK

def M8_29 : List (List ℕ) := [[18, 4], [10], [6, 1, 10], [6, 3, 10], [18, 4], [6, 1, 20, 10], [18, 4], [6, 1, 10], [18, 4], [6, 1, 36], [18, 4], [18, 6], [18, 4], [5, 32], [6, 1, 20, 10], [6, 1], [66, 16, 4], [6, 16], [2, 4], [34, 16], [6, 1, 20, 10], [6, 1], [6, 1, 20, 10], [5, 3], [3, 16, 10], [10], [2], [2], [6, 1, 10], [10, 4]]

def Q8_30 : List (List ℕ) := [[2,104,135,274,327,577], [2,104,135,274,327,600], [2,104,135,274,329,338,476,577], [2,104,135,274,329,395,476,577], [2,104,135,274,329,476,511,577], [2,104,135,274,329,476,577], [2,104,135,274,331,476,511,577], [2,104,135,274,332,476,511,577], [2,104,135,274,334,476,511,577], [2,104,135,274,336,476,511,577], [2,104,135,274,338,356,476,577], [2,104,135,274,338,370,476,577], [2,104,135,274,338,412,476,577], [2,104,135,274,338,476,481,577], [2,104,135,274,338,476,485,577], [2,104,135,274,338,476,488,577], [2,104,135,274,338,476,493,577], [2,104,135,274,338,476,496,577], [2,104,135,274,338,476,497,577], [2,104,135,274,338,476,506,577], [2,104,135,274,338,476,511,577], [2,104,135,274,338,476,511,600], [2,104,135,274,339,361,577], [2,104,135,274,339,511,577], [2,104,135,274,339,577], [2,104,135,274,339,600], [2,104,135,274,341,395,476,577], [2,104,135,274,341,476,577], [2,104,135,274,355,577], [2,104,135,274,356,476,577]]

def C8_30 : List (List ℕ) := Q8_30.map decK

def M8_30 : List (List ℕ) := [[18, 4], [18, 6], [2], [10], [1, 4], [6, 34, 10], [10], [10], [10, 1], [10], [6], [10], [10], [10], [10], [10], [10], [10], [6], [10], [10], [6], [20, 1, 10], [10, 4], [18, 4], [18, 6], [10], [6, 1, 10], [18, 4], [6, 1, 10]]

def Q8_31 : List (List ℕ) := [[2,104,135,274,360,577], [2,104,135,274,361,476,577], [2,104,135,274,365,481,577], [2,104,135,274,365,511,525,577], [2,104,135,274,366,476,577], [2,104,135,274,367,476,577], [2,104,135,274,368,476,577], [2,104,135,274,369,476,577], [2,104,135,274,370,476,549,577], [2,104,135,274,370,476,577], [2,104,135,274,370,476,600], [2,104,135,274,378,412,476,577], [2,104,135,274,378,476,511,577], [2,104,135,274,380,476,511,577], [2,104,135,274,395,476,481,600], [2,104,135,274,395,476,485,600], [2,104,135,274,395,476,488,577], [2,104,135,274,395,476,489,577], [2,104,135,274,397,476,577], [2,104,135,274,400,577], [2,104,135,274,407,577], [2,104,135,274,408,412,577], [2,104,135,274,408,511,577], [2,104,135,274,408,577], [2,104,135,274,408,600], [2,104,135,274,409,476,577], [2,104,135,274,410,476,577], [2,104,135,274,411,476,577], [2,104,135,274,412,415,476,577], [2,104,135,274,412,476,525,577]]

def C8_31 : List (List ℕ) := Q8_31.map decK

def M8_31 : List (List ℕ) := [[18, 4], [6, 1, 10], [4, 1], [4], [10, 4, 3], [10, 4], [6, 10], [10, 4], [32], [10, 4], [5, 32], [10], [10], [10], [32, 4], [32], [10], [10], [10, 4], [18, 4], [18, 4], [20, 1, 10], [10, 4], [18, 4], [18, 6], [6, 1], [6, 1, 10], [6, 1], [2, 4], [33, 10]]

def Q8_32 : List (List ℕ) := [[2,104,135,274,412,476,577], [2,104,135,274,412,476,600], [2,104,135,274,426,476,577], [2,104,135,274,436,577], [2,104,135,274,437,476,577], [2,104,135,274,441,456,577], [2,104,135,274,441,511,577], [2,104,135,274,441,577], [2,104,135,274,441,600], [2,104,135,274,443,476,577], [2,104,135,274,455,577], [2,104,135,274,456,476,577], [2,104,135,274,459,577], [2,104,135,274,464,497,577], [2,104,135,274,464,497,600], [2,104,135,274,464,511,577], [2,104,135,274,464,511,600], [2,104,135,274,464,577], [2,104,135,274,464,595], [2,104,135,274,464,600], [2,104,135,274,467,577], [2,104,135,274,467,600], [2,104,135,274,468,577], [2,104,135,274,468,600], [2,104,135,274,470,577], [2,104,135,274,470,600], [2,104,135,274,471,577], [2,104,135,274,472,577], [2,104,135,274,474,577], [2,104,135,274,474,600]]

def C8_32 : List (List ℕ) := Q8_32.map decK

def M8_32 : List (List ℕ) := [[36, 3, 10], [5, 3], [10, 4], [18, 4], [36, 3, 10], [20, 1, 10], [10, 4], [18, 4], [18, 6], [6, 1, 10], [18, 4], [6, 1, 10], [18, 4], [6, 1, 10], [5, 16], [10, 4], [5, 16], [18, 4], [18, 4], [18, 4], [18, 4], [18, 6], [18, 4], [18, 6], [18, 4], [18, 6], [18, 4], [18, 4], [18, 4], [18, 6]]

def Q8_33 : List (List ℕ) := [[2,104,135,274,475,577], [2,104,135,274,476,477,577], [2,104,135,274,476,478,577], [2,104,135,274,476,480,577], [2,104,135,274,476,481,511,577], [2,104,135,274,476,481,555,577], [2,104,135,274,476,481,556,577], [2,104,135,274,476,481,577], [2,104,135,274,476,481,577,600], [2,104,135,274,476,481,577,616], [2,104,135,274,476,481,581], [2,104,135,274,476,481,600], [2,104,135,274,476,482,577], [2,104,135,274,476,483,577], [2,104,135,274,476,484,577], [2,104,135,274,476,485,577], [2,104,135,274,476,485,584], [2,104,135,274,476,485,600], [2,104,135,274,476,486,600], [2,104,135,274,476,488,577], [2,104,135,274,476,489,577], [2,104,135,274,476,490,577], [2,104,135,274,476,491,577], [2,104,135,274,476,492,577], [2,104,135,274,476,493,577], [2,104,135,274,476,493,592], [2,104,135,274,476,493,600], [2,104,135,274,476,494,577], [2,104,135,274,476,495,577], [2,104,135,274,476,496,549,577]]

def C8_33 : List (List ℕ) := Q8_33.map decK

def M8_33 : List (List ℕ) := [[18, 4], [10, 4, 3], [10, 18, 4], [10, 4, 3], [17, 2], [10], [10], [10, 18, 4], [10, 3], [10], [10, 18, 4], [18, 4, 17], [6, 1], [6, 10], [6, 1], [6, 10], [10, 4], [5, 16], [6, 3], [18, 4, 10], [6, 1, 10], [6, 1], [6, 10], [6, 1], [6, 10], [10, 4], [5, 16], [6, 10], [6, 1, 10], [0]]

def Q8_34 : List (List ℕ) := [[2,104,135,274,476,496,577], [2,104,135,274,476,497,518,577], [2,104,135,274,476,497,525,577], [2,104,135,274,476,497,547,577], [2,104,135,274,476,497,577], [2,104,135,274,476,497,600], [2,104,135,274,476,497,629], [2,104,135,274,476,498,577], [2,104,135,274,476,499,577], [2,104,135,274,476,500,577], [2,104,135,274,476,501,577], [2,104,135,274,476,502,577], [2,104,135,274,476,503,577], [2,104,135,274,476,504,577], [2,104,135,274,476,505,577], [2,104,135,274,476,506,577], [2,104,135,274,476,507,577], [2,104,135,274,476,508,577], [2,104,135,274,476,509,577], [2,104,135,274,476,510,577], [2,104,135,274,476,511,512,577], [2,104,135,274,476,511,516,577], [2,104,135,274,476,511,518,577], [2,104,135,274,476,511,523,577], [2,104,135,274,476,511,525,577], [2,104,135,274,476,511,525,600], [2,104,135,274,476,511,540,577], [2,104,135,274,476,511,545,577], [2,104,135,274,476,511,546,577], [2,104,135,274,476,511,548,577]]

def C8_34 : List (List ℕ) := Q8_34.map decK

def M8_34 : List (List ℕ) := [[6, 1], [10, 128], [10], [2, 4], [6, 1, 10], [5, 3], [18], [10, 4], [6, 10], [6, 1, 10], [6, 1, 10], [6, 1], [6, 1, 10], [6, 10], [6, 1, 10], [6, 1], [10, 4], [6, 10], [5, 16], [6, 10], [17, 68], [10, 1], [10], [17, 4], [16, 10], [16], [1, 16], [10], [10], [1, 16]]

def Q8_35 : List (List ℕ) := [[2,104,135,274,476,511,549,577], [2,104,135,274,476,511,549,600], [2,104,135,274,476,511,560,577], [2,104,135,274,476,511,577], [2,104,135,274,476,511,581], [2,104,135,274,476,511,584], [2,104,135,274,476,511,587], [2,104,135,274,476,511,592], [2,104,135,274,476,511,595], [2,104,135,274,476,511,614], [2,104,135,274,476,511,615], [2,104,135,274,476,577], [2,104,135,274,476,578], [2,104,135,274,476,579], [2,104,135,274,476,580], [2,104,135,274,476,581], [2,104,135,274,476,582], [2,104,135,274,476,584], [2,104,135,274,476,585], [2,104,135,274,476,586], [2,104,135,274,476,587], [2,104,135,274,476,588], [2,104,135,274,476,589], [2,104,135,274,476,590], [2,104,135,274,476,592], [2,104,135,274,476,593], [2,104,135,274,476,594], [2,104,135,274,476,595], [2,104,135,274,476,596], [2,104,135,274,476,597]]

def C8_35 : List (List ℕ) := Q8_35.map decK

def M8_35 : List (List ℕ) := [[16], [16], [18], [20, 1, 10], [6, 1, 10], [6, 1, 10], [5, 16], [6, 1, 10], [20, 1, 10], [20, 1, 10], [5, 16], [18, 4], [18, 4], [18, 4], [18, 4], [18, 4], [18, 4], [18, 4], [18, 4], [18, 4], [18, 4], [18, 6], [18, 6], [18, 4], [18, 4], [18, 4], [18, 6], [18, 6], [18, 6], [18, 6]]

def Q8_36 : List (List ℕ) := [[2,104,135,274,476,598], [2,104,135,274,476,599], [2,104,135,274,476,600], [2,104,135,274,476,601], [2,104,135,274,476,603], [2,104,135,274,476,612], [2,104,135,274,476,614], [2,104,135,274,476,615], [2,104,135,274,476,618], [2,104,135,274,476,619], [2,104,135,276,282,476,577], [2,104,135,276,282,577], [2,104,135,280,476,577], [2,104,135,281,476,577], [2,104,135,282,365,476,577], [2,104,135,282,395,476,511,577], [2,104,135,282,463,476,577], [2,104,135,282,476,481,577], [2,104,135,282,476,511,577], [2,104,135,282,476,577], [2,104,135,282,476,581], [2,104,135,282,476,600], [2,104,135,286,476,577], [2,104,135,299,476,577], [2,104,135,303,312,577], [2,104,135,303,338,476,577], [2,104,135,303,338,577], [2,104,135,308,338,395,476,577], [2,104,135,308,338,476,577], [2,104,135,308,476,555,577]]

def C8_36 : List (List ℕ) := Q8_36.map decK

def M8_36 : List (List ℕ) := [[18, 6], [18, 6], [18, 6], [18, 4], [18, 4], [18, 4], [18, 4], [18, 4], [18, 6], [18, 6], [34, 10], [10], [18, 6], [18, 4], [34], [10], [34], [10, 18], [10, 32, 18], [18, 3], [18, 3], [18, 3, 17], [18, 6], [18, 6], [10, 4], [10], [10, 3], [18, 8], [8, 3, 18], [4, 1]]

def Q8_37 : List (List ℕ) := [[2,104,135,311,476,577], [2,104,135,312,476,511,577], [2,104,135,312,476,577], [2,104,135,312,476,595], [2,104,135,312,476,600], [2,104,135,313,476,577], [2,104,135,318,338,476,511,577], [2,104,136,274,476,577], [2,104,137,274,476,577], [2,104,138,274,400,577], [2,104,138,274,476,511,577], [2,104,138,274,476,577], [2,104,138,274,476,587], [2,104,138,274,476,600], [2,104,140,274,476,577], [2,104,141,274,408,577], [2,104,141,274,476,511,577], [2,104,141,274,476,577], [2,104,141,274,476,595], [2,104,141,274,476,600], [2,104,141,312,476,577], [2,104,142,274,476,577], [2,104,145,274,370,476,577], [2,104,145,274,476,493,577], [2,104,146,274,476,577], [2,104,147,257,338,476,577], [2,104,147,274,308,476,577], [2,104,147,274,441,577], [2,104,147,274,476,511,577], [2,104,147,274,476,577]]

def C8_37 : List (List ℕ) := Q8_37.map decK

def M8_37 : List (List ℕ) := [[18, 4], [20, 1, 10], [18, 6], [6, 18], [6, 18], [18, 3], [2, 8], [18, 4], [18, 4], [18, 4], [20, 1, 10], [18, 4], [18, 4], [18, 6], [18, 4], [18, 4], [20, 1, 10], [18, 4], [18, 6], [18, 6], [18, 6], [18, 4], [2], [2], [18, 4], [2], [6, 1, 20, 10], [18, 4], [20, 1, 10], [18, 4]]

def Q8_38 : List (List ℕ) := [[2,104,147,274,476,600], [2,104,147,274,476,614], [2,104,148,274,476,511,577], [2,104,148,274,476,577], [2,104,151,274,303,577], [2,104,151,274,476,577], [2,104,155,169,274,476,511,577], [2,104,155,169,274,476,577], [2,104,155,184,274,395,476,600], [2,104,159,169,274,476,577], [2,104,159,217,274,476,577], [2,104,159,274,476,525,577], [2,104,161,274,476,577], [2,104,163,169,274,476,511,577], [2,104,164,274,476,577], [2,104,164,274,476,600], [2,104,165,274,476,497,577], [2,104,165,274,476,511,577], [2,104,165,274,476,577], [2,104,165,274,476,600], [2,104,166,274,464,577], [2,104,166,274,464,600], [2,104,166,274,476,577], [2,104,166,274,476,600], [2,104,167,274,476,577], [2,104,168,274,476,577], [2,104,168,274,476,600], [2,104,169,235,274,577], [2,104,169,239,274,476,577], [2,104,169,245,274,476,511,577]]

def C8_38 : List (List ℕ) := Q8_38.map decK

def M8_38 : List (List ℕ) := [[18, 6], [18, 4], [20, 1, 10], [18, 4], [18, 4], [18, 4], [32], [18, 8], [1], [18, 8], [2], [16, 32], [18, 4], [18], [18, 4], [6, 18], [6, 1, 10], [20, 1, 10], [18, 4], [18, 6], [18, 4], [18, 4], [18, 4], [18, 6], [18, 4], [18, 4], [18, 6], [10, 4], [6, 1, 18], [18, 4]]

def Q8_39 : List (List ℕ) := [[2,104,169,257,348,476,577], [2,104,169,265,476,577], [2,104,169,265,476,600], [2,104,169,274,303,577], [2,104,169,274,308,476,577], [2,104,169,274,339,577], [2,104,169,274,348,476,511,577], [2,104,169,274,412,476,577], [2,104,169,274,464,577], [2,104,169,274,464,600], [2,104,169,274,476,481,577], [2,104,169,274,476,485,577], [2,104,169,274,476,493,577], [2,104,169,274,476,496,577], [2,104,169,274,476,497,577], [2,104,169,274,476,506,577], [2,104,169,274,476,511,525,577], [2,104,169,274,476,511,549,577], [2,104,169,274,476,511,577], [2,104,169,274,476,511,600], [2,104,169,274,476,577], [2,104,169,274,476,583], [2,104,169,274,476,584], [2,104,169,274,476,587], [2,104,169,274,476,592], [2,104,169,274,476,595], [2,104,169,274,476,599], [2,104,169,274,476,600], [2,104,169,274,476,614], [2,104,169,287,476,577]]

def C8_39 : List (List ℕ) := Q8_39.map decK

def M8_39 : List (List ℕ) := [[2], [18, 4], [18, 6], [18, 4], [6, 1, 20, 10], [18, 4], [10], [36], [18, 4], [18, 4], [10, 18, 4], [6, 10], [6, 10], [6, 1], [6, 1, 10], [6, 1], [16, 10], [16], [20, 1, 10], [5, 16], [18, 4], [18, 4], [18, 4], [18, 4], [18, 4], [18, 6], [18, 6], [18, 6], [18, 4], [18, 3]]

def Q8_40 : List (List ℕ) := [[2,104,169,312,476,577], [2,104,170,274,476,577], [2,104,184,274,278,395,476,577], [2,104,184,274,329,395,476,577], [2,104,184,274,366,395,476,600], [2,104,184,274,395,476,481,600], [2,104,184,274,395,476,488,577], [2,104,184,282,395,476,511,577], [2,104,184,308,338,395,476,577], [2,104,194,274,476,577], [2,104,195,274,476,577], [2,104,196,204,274,577], [2,104,196,274,476,511,577], [2,104,196,274,476,577], [2,104,196,274,476,587], [2,104,196,274,476,600], [2,104,197,201,274,577], [2,104,199,274,476,577], [2,104,200,274,476,577], [2,104,201,264,476,577], [2,104,201,274,476,511,577], [2,104,201,274,476,577], [2,104,201,274,476,587], [2,104,201,274,476,600], [2,104,201,318,476,577], [2,104,207,274,476,577], [2,104,208,274,476,577], [2,104,212,274,476,577], [2,104,213,235,274,577], [2,104,213,274,476,511,577]]

def C8_40 : List (List ℕ) := Q8_40.map decK

def M8_40 : List (List ℕ) := [[18, 6], [18, 4], [2], [1], [1], [1], [1], [32], [1, 8], [18, 4], [18, 4], [10, 4], [20, 1, 10], [18, 4], [18, 4], [18, 6], [10, 4], [18, 6], [18, 4], [18, 6], [20, 1], [18, 6], [18, 6], [6, 18, 17], [18, 6], [18, 6], [18, 6], [18, 4], [10, 4], [20, 1, 10]]

def Q8_41 : List (List ℕ) := [[2,104,213,274,476,577], [2,104,213,274,476,595], [2,104,213,274,476,600], [2,104,213,312,476,577], [2,104,214,274,476,577], [2,104,217,274,476,485,577], [2,104,219,225,274,577], [2,104,223,274,476,525,577], [2,104,224,274,476,577], [2,104,225,274,476,511,577], [2,104,225,274,476,577], [2,104,225,274,476,595], [2,104,225,274,476,600], [2,104,225,312,476,577], [2,104,226,274,476,577], [2,104,230,257,338,476,577], [2,104,230,274,338,476,511,577], [2,104,230,274,476,481,577], [2,104,230,274,476,511,525,577], [2,104,230,282,476,577], [2,104,235,240,274,577], [2,104,239,274,378,476,577], [2,104,239,274,476,525,577], [2,104,240,274,476,577], [2,104,251,274,378,476,511,577], [2,104,257,320,338,476,577], [2,104,257,331,338,476,577], [2,104,257,338,476,525,577], [2,104,257,378,447,476,577], [2,104,257,476,525,560,577]]

def C8_41 : List (List ℕ) := Q8_41.map decK

def M8_41 : List (List ℕ) := [[18, 4], [18, 6], [18, 6], [18, 6], [18, 4], [2], [10, 4], [18, 32], [18, 4], [20, 1, 10], [18, 6], [6, 18], [6, 18, 17], [6, 18], [18, 6], [3], [2, 1], [2], [3, 64], [18, 3], [10, 4], [48], [18, 32], [18, 6], [10], [2], [2], [2], [2], [2]]

def Q8_42 : List (List ℕ) := [[2,104,260,274,476,511,525,577], [2,104,265,378,476,577], [2,104,265,378,476,600], [2,104,265,476,525,577], [2,104,265,476,525,600], [2,104,274,290,476,577], [2,104,274,303,353,577], [2,104,274,303,357,577], [2,104,274,303,378,577], [2,104,274,303,525,577], [2,104,274,308,320,476,577], [2,104,274,308,331,476,577], [2,104,274,308,378,476,577], [2,104,274,308,476,525,577], [2,104,274,309,476,577], [2,104,274,319,476,577], [2,104,274,320,339,577], [2,104,274,320,476,511,577], [2,104,274,320,476,577], [2,104,274,320,476,600], [2,104,274,320,476,614], [2,104,274,321,476,511,577], [2,104,274,321,476,577], [2,104,274,327,331,577], [2,104,274,330,476,577], [2,104,274,331,476,511,577], [2,104,274,331,476,577], [2,104,274,331,476,600], [2,104,274,331,476,614], [2,104,274,332,476,511,577]]

def C8_42 : List (List ℕ) := Q8_42.map decK

def M8_42 : List (List ℕ) := [[18], [18, 8], [18, 10], [18, 8], [18, 9, 3], [18, 8], [10, 16], [10, 16], [10, 16], [10, 16], [18, 1, 24, 6], [18, 1, 24], [18, 1, 24, 6], [34, 40], [18, 10], [18, 8], [18, 8], [24, 1, 6], [18, 8], [18, 10], [18, 8], [24, 1, 6], [18, 8], [18, 8], [18, 8], [24, 1, 6], [18, 10], [10, 18, 17], [18, 10], [24, 1]]

def Q8_43 : List (List ℕ) := [[2,104,274,332,476,577], [2,104,274,338,476,511,525,577], [2,104,274,338,476,511,549,577], [2,104,274,339,342,577], [2,104,274,342,476,577], [2,104,274,353,476,577], [2,104,274,357,476,577], [2,104,274,366,378,476,511,577], [2,104,274,366,378,476,577], [2,104,274,370,378,476,577], [2,104,274,370,476,525,577], [2,104,274,371,476,577], [2,104,274,372,378,476,511,577], [2,104,274,373,476,577], [2,104,274,373,476,600], [2,104,274,374,476,497,577], [2,104,274,374,476,511,577], [2,104,274,374,476,577], [2,104,274,374,476,600], [2,104,274,375,464,577], [2,104,274,375,464,600], [2,104,274,375,476,577], [2,104,274,375,476,600], [2,104,274,376,476,577], [2,104,274,377,476,577], [2,104,274,377,476,600], [2,104,274,378,408,577], [2,104,274,378,412,476,577], [2,104,274,378,415,476,511,577], [2,104,274,378,441,577]]

def C8_43 : List (List ℕ) := Q8_43.map decK

def M8_43 : List (List ℕ) := [[18, 10], [2, 1], [1, 2], [18, 8], [18, 10], [18, 8], [18, 10], [32], [6, 16], [18, 6], [16, 32], [18, 8], [6], [18, 8], [10, 18], [10, 1, 6], [24, 1, 6], [18, 8], [18, 10], [18, 8], [18, 8], [18, 8], [18, 10], [18, 8], [18, 8], [18, 10], [18, 8], [10, 1, 6], [6, 8], [18, 8]]

def Q8_44 : List (List ℕ) := [[2,104,274,378,447,476,511,577], [2,104,274,378,464,577], [2,104,274,378,464,600], [2,104,274,378,476,481,577], [2,104,274,378,476,485,577], [2,104,274,378,476,493,577], [2,104,274,378,476,496,577], [2,104,274,378,476,497,577], [2,104,274,378,476,506,577], [2,104,274,378,476,511,525,577], [2,104,274,378,476,511,549,577], [2,104,274,378,476,511,577], [2,104,274,378,476,511,600], [2,104,274,378,476,577], [2,104,274,378,476,584], [2,104,274,378,476,587], [2,104,274,378,476,591], [2,104,274,378,476,592], [2,104,274,378,476,595], [2,104,274,378,476,597], [2,104,274,378,476,600], [2,104,274,378,476,614], [2,104,274,379,476,577], [2,104,274,402,476,577], [2,104,274,403,476,577], [2,104,274,408,413,577], [2,104,274,412,476,525,577], [2,104,274,413,476,577], [2,104,274,427,476,577], [2,104,274,441,444,577]]

def C8_44 : List (List ℕ) := Q8_44.map decK

def M8_44 : List (List ℕ) := [[10], [18, 8], [18, 8], [6, 18, 8], [10, 6], [10, 6], [10, 1], [10, 1, 6], [10, 1], [16, 6], [16], [24, 1, 6], [9, 16], [18, 8], [18, 8], [18, 8], [18, 8], [18, 8], [18, 10], [18, 10], [18, 10], [18, 8], [18, 8], [18, 10], [18, 10], [18, 8], [18, 32], [18, 10], [18, 8], [18, 8]]

def Q8_45 : List (List ℕ) := [[2,104,274,444,476,577], [2,104,274,464,520,577], [2,104,274,464,520,600], [2,104,274,464,525,577], [2,104,274,464,525,600], [2,104,274,476,481,511,525,577], [2,104,274,476,481,525,577], [2,104,274,476,485,525,577], [2,104,274,476,493,525,577], [2,104,274,476,496,525,577], [2,104,274,476,497,518,577], [2,104,274,476,497,525,577], [2,104,274,476,506,525,577], [2,104,274,476,511,516,525,577], [2,104,274,476,511,518,577], [2,104,274,476,511,525,549,577], [2,104,274,476,511,525,560,577], [2,104,274,476,511,525,577], [2,104,274,476,511,525,600], [2,104,274,476,514,577], [2,104,274,476,517,577], [2,104,274,476,517,600], [2,104,274,476,518,577], [2,104,274,476,518,600], [2,104,274,476,519,577], [2,104,274,476,520,577], [2,104,274,476,520,600], [2,104,274,476,521,577], [2,104,274,476,522,577], [2,104,274,476,524,577]]

def C8_45 : List (List ℕ) := Q8_45.map decK

def M8_45 : List (List ℕ) := [[18, 10], [18, 8], [18, 9, 3], [18, 8], [18, 9, 3], [2], [34, 8, 6], [34, 6], [34, 6], [34], [34, 1, 6], [34, 6], [34], [6, 1], [40, 1, 6], [1, 2], [2], [34, 6], [33, 8], [10, 16], [10, 18], [18, 10, 9], [10, 16], [24, 3, 18], [10, 16], [18, 10], [18, 10, 9], [18, 10], [10, 16], [18, 8]]

def Q8_46 : List (List ℕ) := [[2,104,274,476,524,600], [2,104,274,476,525,577], [2,104,274,476,525,581], [2,104,274,476,525,584], [2,104,274,476,525,587], [2,104,274,476,525,592], [2,104,274,476,525,595], [2,104,274,476,525,596], [2,104,274,476,525,600], [2,104,274,476,525,614], [2,104,274,476,526,577], [2,104,274,476,541,577], [2,104,274,476,542,577], [2,104,282,476,525,577], [2,104,300,378,476,577], [2,104,312,378,476,577], [2,104,312,476,525,577], [2,104,313,476,525,577]]

def C8_46 : List (List ℕ) := Q8_46.map decK

def M8_46 : List (List ℕ) := [[18, 9, 3], [18, 8], [18, 10], [18, 10], [18, 8], [18, 10], [18, 8], [18, 10], [18, 9, 3], [18, 8], [18, 8], [18, 8], [18, 8], [10, 3], [18, 3], [18, 10], [18, 8], [10, 3]]

def W8 : List (List ℕ × List (List ℕ)) := [(decK [2,8,63,135,274,476,577,600], C8_0), (decK [2,8,104,135,219,274,577], C8_1), (decK [2,8,104,135,274,463,476,600], C8_2), (decK [2,8,104,230,274,476,511,577], C8_3), (decK [2,14,104,169,274,476,583], C8_4), (decK [2,19,104,135,274,476,577], C8_5), (decK [2,23,104,126,135,274,476,577], C8_6), (decK [2,32,63,104,135,274,476,577], C8_7), (decK [2,38,104,135,274,476,577], C8_8), (decK [2,47,63,135,184,274,476,600], C8_9), (decK [2,47,104,135,299,476,577], C8_10), (decK [2,55,104,274,378,476,577], C8_11), (decK [2,63,104,135,154,274,600], C8_12), (decK [2,63,104,135,282,476,577], C8_13), (decK [2,67,104,107,274,476,577], C8_14), (decK [2,67,104,313,476,525,577], C8_15), (decK [2,73,104,274,476,525,577], C8_16), (decK [2,81,104,130,274,476,577], C8_17), (decK [2,81,104,213,274,476,577], C8_18), (decK [2,91,104,135,274,476,577], C8_19), (decK [2,103,104,135,274,476,577], C8_20), (decK [2,104,114,274,476,600], C8_21), (decK [2,104,126,135,274,476,577], C8_22), (decK [2,104,130,135,274,476,511,577], C8_23), (decK [2,104,135,156,274,476,577], C8_24), (decK [2,104,135,201,274,476,511,577], C8_25), (decK [2,104,135,230,274,476,496,577], C8_26), (decK [2,104,135,257,338,476,614], C8_27), (decK [2,104,135,274,282,476,511,577], C8_28), (decK [2,104,135,274,327,511,577], C8_29), (decK [2,104,135,274,356,476,577], C8_30), (decK [2,104,135,274,412,476,525,577], C8_31), (decK [2,104,135,274,474,600], C8_32), (decK [2,104,135,274,476,496,549,577], C8_33), (decK [2,104,135,274,476,511,548,577], C8_34), (decK [2,104,135,274,476,597], C8_35), (decK [2,104,135,308,476,555,577], C8_36), (decK [2,104,147,274,476,577], C8_37), (decK [2,104,169,245,274,476,511,577], C8_38), (decK [2,104,169,287,476,577], C8_39), (decK [2,104,213,274,476,511,577], C8_40), (decK [2,104,257,476,525,560,577], C8_41), (decK [2,104,274,332,476,511,577], C8_42), (decK [2,104,274,378,441,577], C8_43), (decK [2,104,274,441,444,577], C8_44), (decK [2,104,274,476,524,577], C8_45), (decK [2,104,313,476,525,577], C8_46)]

def Q7_0 : List (List ℕ) := [[1,0,104,274,476,577], [1,0,104,274,476,600], [1,1,63,104,135,274,476,577], [1,1,104,135,274,476,511,577], [2,8,63,107,274,476,600], [2,8,63,122,135,274,600], [2,8,63,129,274,476,600], [2,8,63,130,274,476,600], [2,8,63,135,154,274,600], [2,8,63,135,257,274,600], [2,8,63,135,265,476,600], [2,8,63,135,274,365,600], [2,8,63,135,274,463,600], [2,8,63,135,274,464,600], [2,8,63,135,274,476,600], [2,8,63,135,274,481,600], [2,8,63,135,274,511,600], [2,8,63,135,282,476,600], [2,8,63,135,312,476,600], [2,8,63,225,274,476,600], [2,8,63,274,476,525,600], [2,14,63,141,274,476,600], [2,14,63,169,274,476,600], [2,23,126,135,274,476,600], [2,23,135,274,476,481,600], [2,27,32,135,274,476,600], [2,28,135,274,308,476,577], [2,28,274,308,331,476,577], [2,32,63,135,274,476,600], [2,32,135,274,308,476,577]]

def C7_0 : List (List ℕ) := Q7_0.map decK

def M7_0 : List (List ℕ) := [[20, 2, 5], [6, 17, 5, 20], [64], [4], [1], [9], [1], [1], [1], [0], [1], [1], [0], [1], [1], [0], [0], [1], [1], [1], [1], [1], [1], [0], [0], [32], [32, 16], [32, 16], [32], [32, 16]]

def Q7_1 : List (List ℕ) := [[2,32,135,274,327,356,577], [2,32,135,274,476,488,600], [2,32,135,274,476,497,577], [2,32,135,274,476,511,600], [2,42,63,213,274,476,600], [2,42,63,274,378,476,600], [2,63,67,135,274,476,600], [2,63,67,225,274,476,600], [2,63,67,274,476,525,600], [2,63,104,112,135,274,577], [2,63,104,126,135,274,600], [2,63,104,135,257,338,600], [2,63,104,135,274,278,577], [2,63,104,135,274,481,600], [2,63,104,135,282,476,600], [2,63,104,135,282,481,577], [2,63,104,135,282,511,577], [2,63,104,135,308,338,577], [2,63,104,230,257,338,577], [2,63,112,135,274,308,577], [2,63,126,135,274,476,600], [2,63,135,230,274,308,577], [2,63,135,274,308,358,577], [2,63,135,274,308,600], [2,63,135,274,308,619], [2,63,135,274,476,481,600], [2,63,135,308,338,577], [2,65,274,476,497,518,577], [2,67,135,223,274,476,577], [2,67,135,274,308,476,577]]

def C7_1 : List (List ℕ) := Q7_1.map decK

def M7_1 : List (List ℕ) := [[0], [16], [16], [16], [1], [1], [32], [32], [16], [1], [0], [1], [1], [0], [32], [0], [0], [0], [1], [32], [0], [1], [0], [5], [5], [0], [8], [32], [0], [32, 16]]

def Q7_2 : List (List ℕ) := [[2,67,135,274,476,481,600], [2,67,135,274,476,497,577], [2,67,135,274,476,511,600], [2,67,274,308,476,525,577], [2,67,274,476,481,525,600], [2,67,274,476,497,525,577], [2,67,274,476,511,525,577], [2,67,274,476,511,525,596], [2,67,274,476,511,525,600], [2,67,313,476,511,525,577], [2,73,274,476,511,525,577], [2,104,107,126,274,476,600], [2,104,107,274,278,476,577], [2,104,107,274,329,476,577], [2,104,107,274,476,481,600], [2,104,107,274,476,488,577], [2,104,107,282,476,511,577], [2,104,112,135,274,303,577], [2,104,112,135,274,476,600], [2,104,112,135,274,476,619], [2,104,114,282,476,511,577], [2,104,124,130,274,476,600], [2,104,124,135,274,464,600], [2,104,124,135,274,476,600], [2,104,126,129,274,476,600], [2,104,126,129,274,476,616], [2,104,126,130,274,476,600], [2,104,126,135,265,476,600], [2,104,126,135,274,464,600], [2,104,126,135,274,476,587]]

def C7_2 : List (List ℕ) := Q7_2.map decK

def M7_2 : List (List ℕ) := [[16], [16], [0], [32, 16], [0], [8], [0], [0], [0], [32], [0], [1], [32], [1], [1], [1], [16], [32], [32], [32], [16], [0], [0], [0], [1], [1], [1], [0], [0], [0]]

def Q7_3 : List (List ℕ) := [[2,104,126,135,274,476,600], [2,104,126,135,274,476,615], [2,104,129,274,278,476,577], [2,104,129,274,329,476,577], [2,104,129,274,476,481,600], [2,104,129,274,476,481,616], [2,104,129,274,476,488,577], [2,104,129,282,476,511,577], [2,104,129,308,338,476,577], [2,104,130,274,476,481,600], [2,104,135,155,274,476,600], [2,104,135,189,338,476,577], [2,104,135,192,338,476,577], [2,104,135,198,274,476,577], [2,104,135,203,274,476,577], [2,104,135,205,274,476,577], [2,104,135,223,282,476,577], [2,104,135,239,282,476,577], [2,104,135,264,329,476,577], [2,104,135,264,476,488,577], [2,104,135,265,476,481,600], [2,104,135,274,276,278,577], [2,104,135,274,277,476,577], [2,104,135,274,278,476,577], [2,104,135,274,278,476,581], [2,104,135,274,278,476,600], [2,104,135,274,278,476,614], [2,104,135,274,278,476,617], [2,104,135,274,279,476,577], [2,104,135,274,303,304,577]]

def C7_3 : List (List ℕ) := Q7_3.map decK

def M7_3 : List (List ℕ) := [[0], [0], [32], [1], [1], [1], [1], [16], [1, 8], [1], [1], [1, 8], [1, 8], [1], [1], [1], [2, 8], [2], [1], [1], [1], [16], [32], [2], [2], [33], [2], [2], [2], [16]]

def Q7_4 : List (List ℕ) := [[2,104,135,274,304,476,577], [2,104,135,274,324,476,577], [2,104,135,274,327,329,577], [2,104,135,274,328,476,577], [2,104,135,274,329,476,577], [2,104,135,274,329,476,600], [2,104,135,274,366,476,600], [2,104,135,274,401,476,577], [2,104,135,274,464,479,600], [2,104,135,274,464,481,600], [2,104,135,274,476,478,600], [2,104,135,274,476,479,600], [2,104,135,274,476,481,587], [2,104,135,274,476,481,600], [2,104,135,274,476,487,577], [2,104,135,274,476,488,577], [2,104,135,274,476,488,588], [2,104,135,274,476,488,600], [2,104,135,276,278,282,577], [2,104,135,276,282,308,577], [2,104,135,276,282,481,577], [2,104,135,276,282,511,577], [2,104,135,278,282,476,577], [2,104,135,278,338,476,577], [2,104,135,278,476,555,577], [2,104,135,279,282,476,577], [2,104,135,279,338,476,577], [2,104,135,282,308,476,577], [2,104,135,282,412,476,577], [2,104,135,282,476,481,600]]

def C7_4 : List (List ℕ) := Q7_4.map decK

def M7_4 : List (List ℕ) := [[2], [1], [1], [2], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [2], [1], [1], [1], [8], [8, 32], [8], [8], [2], [1], [0], [2], [1], [2, 16], [2], [16]]

def Q7_5 : List (List ℕ) := [[2,104,135,282,476,488,577], [2,104,135,282,476,497,577], [2,104,135,282,476,511,577], [2,104,135,282,476,511,581], [2,104,135,282,476,511,600], [2,104,135,285,338,476,577], [2,104,135,294,338,476,577], [2,104,135,298,338,476,577], [2,104,135,303,308,338,577], [2,104,135,305,338,476,577], [2,104,135,306,338,476,577], [2,104,135,307,338,476,577], [2,104,135,308,327,338,577], [2,104,135,308,338,476,577], [2,104,135,308,338,476,600], [2,104,135,308,338,476,614], [2,104,135,308,338,476,619], [2,104,135,308,476,560,577], [2,104,135,313,476,511,577], [2,104,135,318,329,476,577], [2,104,135,318,476,488,577], [2,104,147,274,278,476,577], [2,104,147,308,338,476,577], [2,104,155,169,274,476,600], [2,104,169,274,284,476,577], [2,104,169,274,340,476,577], [2,104,169,274,476,481,600], [2,104,169,274,476,488,577], [2,104,169,287,476,511,577], [2,104,169,308,348,476,577]]

def C7_5 : List (List ℕ) := Q7_5.map decK

def M7_5 : List (List ℕ) := [[16], [2, 32], [16], [16], [16], [1], [1, 8], [1], [8, 16], [0], [1, 8], [0], [1, 8], [1, 8], [1], [1, 8], [1], [0], [16], [1], [1], [2], [1, 8], [0], [2], [1], [1], [1], [16], [1, 8]]

def Q7_6 : List (List ℕ) := [[2,104,198,201,274,476,577], [2,104,201,274,476,488,577], [2,104,230,274,329,476,577], [2,104,230,274,476,488,577], [2,104,230,282,476,511,577], [2,104,230,308,338,476,577], [2,104,260,274,476,481,577], [2,104,274,278,320,476,577], [2,104,274,278,331,476,577], [2,104,274,278,476,525,577], [2,104,274,297,378,476,577], [2,104,274,304,476,525,577], [2,104,274,329,332,476,577], [2,104,274,329,476,525,577], [2,104,274,329,476,549,577], [2,104,274,366,378,476,600], [2,104,274,378,442,476,577], [2,104,274,378,476,481,600], [2,104,274,378,476,488,577], [2,104,274,476,481,525,600], [2,104,274,476,488,525,577], [2,104,274,476,488,542,577], [2,104,282,476,511,525,577], [2,104,282,476,511,549,577], [2,104,300,378,476,511,577], [2,104,308,320,338,476,577], [2,104,308,331,338,476,577], [2,104,308,338,358,476,577], [2,104,308,338,476,525,577], [2,104,308,378,447,476,577]]

def C7_6 : List (List ℕ) := Q7_6.map decK

def M7_6 : List (List ℕ) := [[1], [1], [0], [0], [16], [1], [16], [2], [2], [16], [2], [2], [1], [1], [0], [0], [1], [1], [1], [1], [1], [0], [32, 8], [0], [16], [1, 4], [1, 4], [1], [1, 4], [1, 4]]

def Q7_7 : List (List ℕ) := [[2,104,308,476,525,560,577], [2,104,313,476,511,525,577]]

def C7_7 : List (List ℕ) := Q7_7.map decK

def M7_7 : List (List ℕ) := [[1, 4], [32, 8]]

def W7 : List (List ℕ × List (List ℕ)) := [(decK [2,32,135,274,308,476,577], C7_0), (decK [2,67,135,274,308,476,577], C7_1), (decK [2,104,126,135,274,476,587], C7_2), (decK [2,104,135,274,303,304,577], C7_3), (decK [2,104,135,282,476,481,600], C7_4), (decK [2,104,169,308,348,476,577], C7_5), (decK [2,104,308,378,447,476,577], C7_6), (decK [2,104,313,476,511,525,577], C7_7)]

def Q6_0 : List (List ℕ) := [[2,63,112,135,274,600], [2,63,112,135,274,619], [2,63,135,274,278,600], [2,63,135,282,481,600], [2,63,135,282,511,600], [2,63,135,308,338,600], [2,63,135,308,338,619], [2,63,230,308,338,577], [2,63,308,338,358,577]]

def C6_0 : List (List ℕ) := Q6_0.map decK

def M6_0 : List (List ℕ) := [[0], [0], [0], [0], [0], [0], [0], [0], [0]]

def W6 : List (List ℕ × List (List ℕ)) := [(decK [2,63,308,338,358,577], C6_0)]

def W5 : List (List ℕ × List (List ℕ)) := []

theorem okF5 : ∀ key ∈ flatB W5, deadK 5 key := by
  unfold W5; exact dead_flat_nil

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv6_0 : chkLevB 5 C6_0 M6_0 W5 = true := by decide +kernel

theorem okF6 : ∀ key ∈ flatB W6, deadK 6 key := by
  unfold W6; exact dead_flat_cons (lev_soundB 5 _ _ _ lv6_0 okF5) (dead_flat_nil)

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

theorem okF7 : ∀ key ∈ flatB W7, deadK 7 key := by
  unfold W7; exact dead_flat_cons (lev_soundB 6 _ _ _ lv7_0 okF6) (dead_flat_cons (lev_soundB 6 _ _ _ lv7_1 okF6) (dead_flat_cons (lev_soundB 6 _ _ _ lv7_2 okF6) (dead_flat_cons (lev_soundB 6 _ _ _ lv7_3 okF6) (dead_flat_cons (lev_soundB 6 _ _ _ lv7_4 okF6) (dead_flat_cons (lev_soundB 6 _ _ _ lv7_5 okF6) (dead_flat_cons (lev_soundB 6 _ _ _ lv7_6 okF6) (dead_flat_cons (lev_soundB 6 _ _ _ lv7_7 okF6) (dead_flat_nil))))))))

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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_38 : chkLevB 7 C8_38 M8_38 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_39 : chkLevB 7 C8_39 M8_39 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_40 : chkLevB 7 C8_40 M8_40 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_41 : chkLevB 7 C8_41 M8_41 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_42 : chkLevB 7 C8_42 M8_42 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_43 : chkLevB 7 C8_43 M8_43 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_44 : chkLevB 7 C8_44 M8_44 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_45 : chkLevB 7 C8_45 M8_45 W7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv8_46 : chkLevB 7 C8_46 M8_46 W7 = true := by decide +kernel

theorem okF8 : ∀ key ∈ flatB W8, deadK 8 key := by
  unfold W8; exact dead_flat_cons (lev_soundB 7 _ _ _ lv8_0 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_1 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_2 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_3 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_4 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_5 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_6 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_7 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_8 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_9 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_10 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_11 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_12 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_13 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_14 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_15 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_16 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_17 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_18 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_19 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_20 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_21 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_22 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_23 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_24 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_25 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_26 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_27 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_28 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_29 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_30 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_31 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_32 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_33 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_34 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_35 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_36 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_37 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_38 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_39 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_40 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_41 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_42 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_43 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_44 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_45 okF7) (dead_flat_cons (lev_soundB 7 _ _ _ lv8_46 okF7) (dead_flat_nil)))))))))))))))))))))))))))))))))))))))))))))))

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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_37 : chkLevB 8 C9_37 M9_37 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_38 : chkLevB 8 C9_38 M9_38 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_39 : chkLevB 8 C9_39 M9_39 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_40 : chkLevB 8 C9_40 M9_40 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_41 : chkLevB 8 C9_41 M9_41 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_42 : chkLevB 8 C9_42 M9_42 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_43 : chkLevB 8 C9_43 M9_43 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_44 : chkLevB 8 C9_44 M9_44 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_45 : chkLevB 8 C9_45 M9_45 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_46 : chkLevB 8 C9_46 M9_46 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_47 : chkLevB 8 C9_47 M9_47 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_48 : chkLevB 8 C9_48 M9_48 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_49 : chkLevB 8 C9_49 M9_49 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_50 : chkLevB 8 C9_50 M9_50 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_51 : chkLevB 8 C9_51 M9_51 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_52 : chkLevB 8 C9_52 M9_52 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_53 : chkLevB 8 C9_53 M9_53 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_54 : chkLevB 8 C9_54 M9_54 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_55 : chkLevB 8 C9_55 M9_55 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_56 : chkLevB 8 C9_56 M9_56 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_57 : chkLevB 8 C9_57 M9_57 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_58 : chkLevB 8 C9_58 M9_58 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_59 : chkLevB 8 C9_59 M9_59 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_60 : chkLevB 8 C9_60 M9_60 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_61 : chkLevB 8 C9_61 M9_61 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_62 : chkLevB 8 C9_62 M9_62 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_63 : chkLevB 8 C9_63 M9_63 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_64 : chkLevB 8 C9_64 M9_64 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_65 : chkLevB 8 C9_65 M9_65 W8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv9_66 : chkLevB 8 C9_66 M9_66 W8 = true := by decide +kernel

theorem okF9 : ∀ key ∈ flatB W9, deadK 9 key := by
  unfold W9; exact dead_flat_cons (lev_soundB 8 _ _ _ lv9_0 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_1 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_2 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_3 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_4 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_5 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_6 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_7 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_8 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_9 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_10 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_11 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_12 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_13 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_14 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_15 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_16 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_17 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_18 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_19 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_20 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_21 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_22 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_23 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_24 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_25 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_26 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_27 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_28 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_29 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_30 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_31 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_32 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_33 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_34 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_35 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_36 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_37 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_38 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_39 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_40 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_41 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_42 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_43 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_44 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_45 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_46 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_47 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_48 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_49 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_50 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_51 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_52 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_53 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_54 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_55 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_56 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_57 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_58 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_59 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_60 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_61 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_62 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_63 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_64 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_65 okF8) (dead_flat_cons (lev_soundB 8 _ _ _ lv9_66 okF8) (dead_flat_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv10_13 : chkLevB 9 C10_13 M10_13 W9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv10_14 : chkLevB 9 C10_14 M10_14 W9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv10_15 : chkLevB 9 C10_15 M10_15 W9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv10_16 : chkLevB 9 C10_16 M10_16 W9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv10_17 : chkLevB 9 C10_17 M10_17 W9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv10_18 : chkLevB 9 C10_18 M10_18 W9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv10_19 : chkLevB 9 C10_19 M10_19 W9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv10_20 : chkLevB 9 C10_20 M10_20 W9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv10_21 : chkLevB 9 C10_21 M10_21 W9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv10_22 : chkLevB 9 C10_22 M10_22 W9 = true := by decide +kernel

theorem okF10 : ∀ key ∈ flatB W10, deadK 10 key := by
  unfold W10; exact dead_flat_cons (lev_soundB 9 _ _ _ lv10_0 okF9) (dead_flat_cons (lev_soundB 9 _ _ _ lv10_1 okF9) (dead_flat_cons (lev_soundB 9 _ _ _ lv10_2 okF9) (dead_flat_cons (lev_soundB 9 _ _ _ lv10_3 okF9) (dead_flat_cons (lev_soundB 9 _ _ _ lv10_4 okF9) (dead_flat_cons (lev_soundB 9 _ _ _ lv10_5 okF9) (dead_flat_cons (lev_soundB 9 _ _ _ lv10_6 okF9) (dead_flat_cons (lev_soundB 9 _ _ _ lv10_7 okF9) (dead_flat_cons (lev_soundB 9 _ _ _ lv10_8 okF9) (dead_flat_cons (lev_soundB 9 _ _ _ lv10_9 okF9) (dead_flat_cons (lev_soundB 9 _ _ _ lv10_10 okF9) (dead_flat_cons (lev_soundB 9 _ _ _ lv10_11 okF9) (dead_flat_cons (lev_soundB 9 _ _ _ lv10_12 okF9) (dead_flat_cons (lev_soundB 9 _ _ _ lv10_13 okF9) (dead_flat_cons (lev_soundB 9 _ _ _ lv10_14 okF9) (dead_flat_cons (lev_soundB 9 _ _ _ lv10_15 okF9) (dead_flat_cons (lev_soundB 9 _ _ _ lv10_16 okF9) (dead_flat_cons (lev_soundB 9 _ _ _ lv10_17 okF9) (dead_flat_cons (lev_soundB 9 _ _ _ lv10_18 okF9) (dead_flat_cons (lev_soundB 9 _ _ _ lv10_19 okF9) (dead_flat_cons (lev_soundB 9 _ _ _ lv10_20 okF9) (dead_flat_cons (lev_soundB 9 _ _ _ lv10_21 okF9) (dead_flat_cons (lev_soundB 9 _ _ _ lv10_22 okF9) (dead_flat_nil)))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv11_0 : chkLevB 10 C11_0 M11_0 W10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lv11_1 : chkLevB 10 C11_1 M11_1 W10 = true := by decide +kernel

theorem okF11 : ∀ key ∈ flatB W11, deadK 11 key := by
  unfold W11; exact dead_flat_cons (lev_soundB 10 _ _ _ lv11_0 okF10) (dead_flat_cons (lev_soundB 10 _ _ _ lv11_1 okF10) (dead_flat_nil))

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
  have hkeep : keepV [] [] 0 12 2 (mkL l) (tabs (mkL l)) = true :=
    keep_of_live (good_mkL hlt) (by rw [fst_mkL]; exact hl_nd) (by rw [setOf_mkL]; exact hlive')
  have hroot : (2 :: l) ∈ ROOTS := List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl_sub, hkeep⟩, rfl⟩
  exact roots_dead _ hroot 2 l rfl hl_nd hlive'

end Main
end PEqualNP.Outside.L_meta_135910

theorem PEqualNP.Outside.L_meta_135910 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 12 ∧ PEqualNP.NotBracket.notCount C ≤ 2 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (5787328863534448117 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, hfan, _, hsz, hnc, hev⟩
  exact PEqualNP.Outside.L_meta_135910.refute_core C (fun g hg => ⟨(hfan g hg).1, (hfan g hg).2⟩) (le_of_eq hsz) hnc hev
