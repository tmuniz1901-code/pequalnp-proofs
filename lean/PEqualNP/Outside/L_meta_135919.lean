import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135919

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def M : ℕ := 18446744073709551615

def XS : List ℕ := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]

def L0 : List ℕ := XS ++ [0]

def gtab : GateOp → List ℕ → ℕ
  | GateOp.and, [] => M
  | GateOp.and, [a] => a
  | GateOp.and, a :: b :: _ => a &&& b
  | GateOp.or, [] => 0
  | GateOp.or, [a] => a
  | GateOp.or, a :: b :: _ => a ||| b
  | GateOp.not, [] => M
  | GateOp.not, a :: _ => M ^^^ a
  | _, _ => 0

def Reach : ℕ → ℕ → Prop
  | 0, t => t ∈ L0
  | d + 1, t => Reach d t ∨ t = M ∨ (∃ a, Reach d a ∧ t = M ^^^ a) ∨
      ∃ a b, Reach d a ∧ Reach d b ∧ (t = a &&& b ∨ t = a ||| b)

theorem reach_succ (d t : ℕ) : Reach (d + 1) t ↔ (Reach d t ∨ t = M ∨ (∃ a, Reach d a ∧ t = M ^^^ a) ∨
    ∃ a b, Reach d a ∧ Reach d b ∧ (t = a &&& b ∨ t = a ||| b)) := Iff.rfl

theorem reach_mono {d e : ℕ} (h : d ≤ e) {t : ℕ} (ht : Reach d t) : Reach e t := by
  induction h with
  | refl => exact ht
  | step _ ih => exact (reach_succ _ _).2 (Or.inl ih)

theorem M_lt : M < 2 ^ 64 := by decide +kernel

theorem L0_lt : ∀ t ∈ L0, t < 2 ^ 64 := by decide +kernel

theorem reach_lt : ∀ (d t : ℕ), Reach d t → t < 2 ^ 64
  | 0, t, h => L0_lt t h
  | d + 1, t, h => by
      rcases (reach_succ d t).1 h with h | h | ⟨a, ha, h⟩ | ⟨a, b, ha, hb, h | h⟩
      · exact reach_lt d t h
      · subst h; exact M_lt
      · subst h; exact Nat.xor_lt_two_pow M_lt (reach_lt d a ha)
      · subst h; exact Nat.and_lt_two_pow _ (reach_lt d b hb)
      · subst h; exact Nat.or_lt_two_pow (reach_lt d a ha) (reach_lt d b hb)

theorem hMbit : ∀ i < 64, M.testBit i = true := by decide +kernel

theorem getD_snoc {α : Type} (l : List α) (v d : α) (i : ℕ) :
    (l ++ [v]).getD i d = if i < l.length then l.getD i d else if i = l.length then v else d := by
  by_cases h : i < l.length
  · rw [if_pos h, List.getD_append _ _ _ _ h]
  · rw [if_neg h, List.getD_append_right _ _ _ _ (Nat.le_of_not_lt h)]
    by_cases h2 : i = l.length
    · subst h2; simp
    · rw [if_neg h2]
      apply List.getD_eq_default
      show 1 ≤ i - l.length
      omega

def tabs (gs : List Gate) (tw : List ℕ) : List ℕ :=
  gs.foldl (fun w g => w ++ [gtab g.op (g.inputs.map fun i => w.getD i 0)]) tw

theorem tabs_length : ∀ (gs : List Gate) (tw : List ℕ), (tabs gs tw).length = tw.length + gs.length
  | [], tw => rfl
  | g :: gs, tw => by
      have h := tabs_length gs (tw ++ [gtab g.op (g.inputs.map fun i => tw.getD i 0)])
      have e : tabs (g :: gs) tw = tabs gs (tw ++ [gtab g.op (g.inputs.map fun i => tw.getD i 0)]) := rfl
      rw [e, h, List.length_append, List.length_cons, List.length_cons]
      simp only [List.length_nil]
      omega

theorem gate_bit (k : ℕ) (hk : k < 64) (w : List Bool) (tw : List ℕ) (op : GateOp) (ins : List ℕ)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (h : ∀ i, w.getD i false = (tw.getD i 0).testBit k) :
    op.eval (ins.map fun i => w.getD i false) = (gtab op (ins.map fun i => tw.getD i 0)).testBit k := by
  have hM : M.testBit k = true := hMbit k hk
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · rcases hop with rfl | rfl | rfl
    · simp only [List.map_nil, gtab]; rw [hM]; rfl
    · simp only [List.map_nil, gtab]; rw [Nat.zero_testBit]; rfl
    · simp only [List.map_nil, gtab]; rw [hM]; rfl
  · rcases hop with rfl | rfl | rfl
    · simp only [List.map_cons, List.map_nil, gtab]; rw [← h a]; simp [GateOp.eval]
    · simp only [List.map_cons, List.map_nil, gtab]; rw [← h a]; simp [GateOp.eval]
    · simp only [List.map_cons, List.map_nil, gtab]; rw [Nat.testBit_xor, hM, ← h a]; simp [GateOp.eval]
  · rcases hop with rfl | rfl | rfl
    · simp only [List.map_cons, List.map_nil, gtab]; rw [Nat.testBit_and, ← h a, ← h b]; simp [GateOp.eval]
    · simp only [List.map_cons, List.map_nil, gtab]; rw [Nat.testBit_or, ← h a, ← h b]; simp [GateOp.eval]
    · simp only [List.map_cons, List.map_nil, gtab]; rw [Nat.testBit_xor, hM, ← h a]; simp [GateOp.eval]
  · simp only [List.length_cons] at hlen
    omega

theorem bits_snoc (k : ℕ) (w : List Bool) (tw : List ℕ) (b : Bool) (x : ℕ) (hl : w.length = tw.length)
    (h : ∀ i, w.getD i false = (tw.getD i 0).testBit k) (hb : b = x.testBit k) :
    ∀ i, (w ++ [b]).getD i false = ((tw ++ [x]).getD i 0).testBit k := by
  intro i
  rw [getD_snoc, getD_snoc, hl]
  by_cases h1 : i < tw.length
  · rw [if_pos h1, if_pos h1]; exact h i
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : i = tw.length
    · rw [if_pos h2, if_pos h2]; exact hb
    · rw [if_neg h2, if_neg h2]; simp

theorem bits_fold (k : ℕ) (hk : k < 64) : ∀ (gs : List Gate) (w : List Bool) (tw : List ℕ),
    (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) →
    w.length = tw.length → (∀ i, w.getD i false = (tw.getD i 0).testBit k) →
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).getD i false =
      ((tabs gs tw).getD i 0).testBit k
  | [], _, _, _, _, h => h
  | g :: gs, w, tw, hg, hl, h => by
      have hg1 := hg g (by simp)
      exact bits_fold k hk gs _ _ (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
        (by simp [hl])
        (bits_snoc k w tw _ _ hl h (gate_bit k hk w tw g.op g.inputs hg1.1 hg1.2 h))

def Av (tw dw : List ℕ) (d t : ℕ) : Prop := ∃ w, tw.getD w 0 = t ∧ dw.getD w 0 ≤ d

def Dec (tw dw : List ℕ) (e t : ℕ) : Prop :=
  t = M ∨ (∃ u, Av tw dw e u ∧ (t = u ∨ t = M ^^^ u)) ∨
    ∃ u v, Av tw dw e u ∧ Av tw dw e v ∧ (t = u &&& v ∨ t = u ||| v)

def Clo (tw dw : List ℕ) : Prop :=
  6 ≤ tw.length ∧ dw.length = tw.length ∧
  ∀ w, tw.getD w 0 ∈ L0 ∨
    (tw.getD w 0 ∈ tw.drop 6 ∧ 1 ≤ dw.getD w 0 ∧ Dec tw dw (dw.getD w 0 - 1) (tw.getD w 0))

theorem av_mono {tw dw : List ℕ} {d e t : ℕ} (h : d ≤ e) (ha : Av tw dw d t) : Av tw dw e t := by
  obtain ⟨w, h1, h2⟩ := ha
  exact ⟨w, h1, le_trans h2 h⟩

theorem dec_mono {tw dw : List ℕ} {d e t : ℕ} (h : d ≤ e) (hd : Dec tw dw d t) : Dec tw dw e t := by
  rcases hd with h0 | ⟨u, hu, hx⟩ | ⟨u, v, hu, hv, hx⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨u, av_mono h hu, hx⟩)
  · exact Or.inr (Or.inr ⟨u, v, av_mono h hu, av_mono h hv, hx⟩)

theorem av_snoc {tw dw : List ℕ} (hl : dw.length = tw.length) (x e : ℕ) {d t : ℕ} (h : Av tw dw d t) :
    Av (tw ++ [x]) (dw ++ [e]) d t := by
  obtain ⟨w, h1, h2⟩ := h
  by_cases hw : w < tw.length
  · refine ⟨w, ?_, ?_⟩
    · rw [List.getD_append _ _ _ _ hw]; exact h1
    · rw [List.getD_append _ _ _ _ (by rw [hl]; exact hw)]; exact h2
  · have h0 : tw.getD w 0 = 0 := List.getD_eq_default _ _ (Nat.le_of_not_lt hw)
    refine ⟨tw.length + 1, ?_, ?_⟩
    · rw [List.getD_eq_default _ _ (by simp), ← h1, h0]
    · rw [List.getD_eq_default _ _ (by simp [hl])]; exact Nat.zero_le _

theorem dec_snoc {tw dw : List ℕ} (hl : dw.length = tw.length) (x e : ℕ) {d t : ℕ} (h : Dec tw dw d t) :
    Dec (tw ++ [x]) (dw ++ [e]) d t := by
  rcases h with h0 | ⟨u, hu, hx⟩ | ⟨u, v, hu, hv, hx⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨u, av_snoc hl x e hu, hx⟩)
  · exact Or.inr (Or.inr ⟨u, v, av_snoc hl x e hu, av_snoc hl x e hv, hx⟩)

theorem zero_L0 : (0 : ℕ) ∈ L0 := List.mem_append_right _ (List.mem_singleton_self 0)

theorem gate_dec (tw dw : List ℕ) (op : GateOp) (ins : List ℕ)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2) :
    gtab op (ins.map fun i => tw.getD i 0) = 0 ∨
    Dec tw dw ((ins.map fun i => dw.getD i 0).foldr max 0) (gtab op (ins.map fun i => tw.getD i 0)) := by
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · simp only [List.map_nil]
    rcases hop with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · simp only [List.map_cons, List.map_nil]
    have ha : Av tw dw (List.foldr max 0 [dw.getD a 0]) (tw.getD a 0) :=
      ⟨a, rfl, by show dw.getD a 0 ≤ max (dw.getD a 0) 0; exact le_max_left _ _⟩
    rcases hop with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨_, ha, Or.inl rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨_, ha, Or.inl rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨_, ha, Or.inr rfl⟩))
  · simp only [List.map_cons, List.map_nil]
    have ha : Av tw dw (List.foldr max 0 [dw.getD a 0, dw.getD b 0]) (tw.getD a 0) :=
      ⟨a, rfl, by show dw.getD a 0 ≤ max (dw.getD a 0) (max (dw.getD b 0) 0); exact le_max_left _ _⟩
    have hb : Av tw dw (List.foldr max 0 [dw.getD a 0, dw.getD b 0]) (tw.getD b 0) :=
      ⟨b, rfl, by
        show dw.getD b 0 ≤ max (dw.getD a 0) (max (dw.getD b 0) 0)
        exact le_trans (le_max_left _ _) (le_max_right _ _)⟩
    rcases hop with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr ⟨_, _, ha, hb, Or.inl rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_, _, ha, hb, Or.inr rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨_, ha, Or.inr rfl⟩))
  · simp only [List.length_cons] at hlen
    omega

theorem clo_snoc (tw dw : List ℕ) (op : GateOp) (ins : List ℕ)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2) (h : Clo tw dw) :
    Clo (tw ++ [gtab op (ins.map fun i => tw.getD i 0)])
      (dw ++ [(ins.map fun i => dw.getD i 0).foldr max 0 + 1]) := by
  obtain ⟨h6, hl, hw⟩ := h
  have hdrop : (tw ++ [gtab op (ins.map fun i => tw.getD i 0)]).drop 6 =
      tw.drop 6 ++ [gtab op (ins.map fun i => tw.getD i 0)] := List.drop_append_of_le_length h6
  refine ⟨by simp; omega, by simp [hl], fun w => ?_⟩
  by_cases hw1 : w < tw.length
  · rw [List.getD_append _ _ _ _ hw1, List.getD_append _ _ _ _ (by rw [hl]; exact hw1)]
    rcases hw w with h0 | ⟨hm, h1, hd⟩
    · exact Or.inl h0
    · refine Or.inr ⟨?_, h1, dec_snoc hl _ _ hd⟩
      rw [hdrop]; exact List.mem_append_left _ hm
  · by_cases hw2 : w = tw.length
    · subst hw2
      have e1 : (tw ++ [gtab op (ins.map fun i => tw.getD i 0)]).getD tw.length 0 =
          gtab op (ins.map fun i => tw.getD i 0) := by simp
      have e2 : (dw ++ [(ins.map fun i => dw.getD i 0).foldr max 0 + 1]).getD tw.length 0 =
          (ins.map fun i => dw.getD i 0).foldr max 0 + 1 := by rw [← hl]; simp
      rw [e1, e2]
      rcases gate_dec tw dw op ins hop hlen with h0 | hd
      · left; rw [h0]; exact zero_L0
      · right
        refine ⟨by rw [hdrop]; exact List.mem_append_right _ (List.mem_singleton_self _), by omega, ?_⟩
        rw [Nat.add_sub_cancel]
        exact dec_snoc hl _ _ hd
    · left
      have e : (tw ++ [gtab op (ins.map fun i => tw.getD i 0)]).getD w 0 = 0 :=
        List.getD_eq_default _ _ (by simp; omega)
      rw [e]; exact zero_L0

def deps (gs : List Gate) (dw : List ℕ) : List ℕ :=
  gs.foldl (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]) dw

theorem clo_fold : ∀ (gs : List Gate) (tw dw : List ℕ),
    (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) →
    Clo tw dw → Clo (tabs gs tw) (deps gs dw)
  | [], _, _, _, h => h
  | g :: gs, tw, dw, hg, h => by
      have hg1 := hg g (by simp)
      exact clo_fold gs _ _ (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
        (clo_snoc tw dw g.op g.inputs hg1.1 hg1.2 h)

theorem XS_L0 : ∀ i : Fin 6, XS.getD i 0 ∈ L0 := by decide +kernel

theorem clo0 : Clo XS (List.replicate 6 0) := by
  refine ⟨by decide, by simp [XS], fun w => Or.inl ?_⟩
  by_cases hw : w < 6
  · exact XS_L0 ⟨w, hw⟩
  · rw [List.getD_eq_default _ _ (by simp [XS]; omega)]; exact zero_L0

theorem av0 {tw dw : List ℕ} (hC : Clo tw dw) {t : ℕ} (h : Av tw dw 0 t) : t ∈ L0 := by
  obtain ⟨w, rfl, hw⟩ := h
  rcases hC.2.2 w with h0 | ⟨_, h1, _⟩
  · exact h0
  · omega

theorem av_gt {tw dw : List ℕ} (hC : Clo tw dw) {d t : ℕ} (h : Av tw dw d t) (hn : t ∉ L0) : t ∈ tw.drop 6 := by
  obtain ⟨w, rfl, _⟩ := h
  rcases hC.2.2 w with h0 | ⟨hm, _, _⟩
  · exact absurd h0 hn
  · exact hm

theorem av_expand {tw dw : List ℕ} (hC : Clo tw dw) {d t : ℕ} (h : Av tw dw (d + 1) t) (hn : t ∉ L0) :
    Dec tw dw d t := by
  obtain ⟨w, rfl, hw⟩ := h
  rcases hC.2.2 w with h0 | ⟨_, h1, hd⟩
  · exact absurd h0 hn
  · exact dec_mono (by omega) hd

theorem av_reach {tw dw : List ℕ} (hC : Clo tw dw) (d : ℕ) : ∀ t, Av tw dw d t → Reach d t := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rintro t ⟨w, rfl, hwd⟩
    rcases hC.2.2 w with h0 | ⟨_, h1, hd⟩
    · exact reach_mono (Nat.zero_le d) h0
    · have he : dw.getD w 0 - 1 < d := by omega
      have hr : Reach (dw.getD w 0 - 1 + 1) (tw.getD w 0) := by
        rw [reach_succ]
        rcases hd with hM | ⟨u, hu, hx | hx⟩ | ⟨u, v, hu, hv, hx | hx⟩
        · exact Or.inr (Or.inl hM)
        · rw [hx]; exact Or.inl (ih _ he u hu)
        · exact Or.inr (Or.inr (Or.inl ⟨u, ih _ he u hu, hx⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨u, v, ih _ he u hu, ih _ he v hv, Or.inl hx⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨u, v, ih _ he u hu, ih _ he v hv, Or.inr hx⟩))
      exact reach_mono (by omega) hr

def allR (L : List ℕ) (p : ℕ → Bool) : Bool := List.rec true (fun a _ ih => Bool.rec false ih (p a)) L

theorem allR_spec (L : List ℕ) (p : ℕ → Bool) (h : allR L p = true) : ∀ x ∈ L, p x = true := by
  induction L with
  | nil => intro x hx; cases hx
  | cons a l ih =>
    intro x hx
    have h' : (Bool.rec false (allR l p) (p a) : Bool) = true := h
    cases hp : p a with
    | false => rw [hp] at h'; exact absurd h' Bool.false_ne_true
    | true =>
      rw [hp] at h'
      rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]; exact hp
      · exact ih h' x hx

def anyR (L : List ℕ) (q : ℕ → Bool) : Bool := List.rec false (fun a _ ih => Bool.rec ih true (q a)) L

theorem anyR_spec (L : List ℕ) (q : ℕ → Bool) (h : anyR L q = true) : ∃ x ∈ L, q x = true := by
  induction L with
  | nil => exact absurd h Bool.false_ne_true
  | cons a l ih =>
    have h' : (Bool.rec (anyR l q) true (q a) : Bool) = true := h
    cases hq : q a with
    | true => exact ⟨a, by simp, hq⟩
    | false =>
      rw [hq] at h'
      obtain ⟨x, hx, hqx⟩ := ih h'
      exact ⟨x, List.mem_cons_of_mem _ hx, hqx⟩

def memB (L : List ℕ) (t : ℕ) : Bool := List.rec false (fun a _ ih => Bool.rec ih true (Nat.beq a t)) L

theorem memB_iff (L : List ℕ) (t : ℕ) : memB L t = true ↔ t ∈ L := by
  induction L with
  | nil => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by simp at h⟩
  | cons a l ih =>
    have e : memB (a :: l) t = Bool.rec (memB l t) true (Nat.beq a t) := rfl
    rw [e, List.mem_cons]
    cases h : Nat.beq a t with
    | true => exact ⟨fun _ => Or.inl (Nat.eq_of_beq_eq_true h).symm, fun _ => rfl⟩
    | false =>
      have hne : t ≠ a := fun e => Nat.ne_of_beq_eq_false h e.symm
      exact ⟨fun h' => Or.inr (ih.1 h'), fun h' => ih.2 (h'.resolve_left hne)⟩

def allLvl (L : List ℕ) (p : ℕ → Bool) : Bool :=
  allR L p && p M && allR L (fun a => p (M ^^^ a)) &&
  allR L (fun a => allR L fun b => Bool.rec false (p (a ||| b)) (p (a &&& b)))

theorem pair_spec (x y : Bool) (h : (Bool.rec false y x : Bool) = true) : x = true ∧ y = true := by
  cases x with
  | false => exact absurd h Bool.false_ne_true
  | true => exact ⟨rfl, h⟩

theorem allLvl_spec (L : List ℕ) (p : ℕ → Bool) (h : allLvl L p = true) (d : ℕ) (hL : ∀ t, Reach d t → t ∈ L) :
    ∀ t, Reach (d + 1) t → p t = true := by
  simp only [allLvl, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  intro t ht
  rcases (reach_succ d t).1 ht with ht | ht | ⟨a, ha, ht⟩ | ⟨a, b, ha, hb, ht | ht⟩
  · exact allR_spec L p h1 t (hL t ht)
  · subst ht; exact h2
  · subst ht; exact allR_spec L _ h3 a (hL a ha)
  · subst ht; exact (pair_spec _ _ (allR_spec L _ (allR_spec L _ h4 a (hL a ha)) b (hL b hb))).1
  · subst ht; exact (pair_spec _ _ (allR_spec L _ (allR_spec L _ h4 a (hL a ha)) b (hL b hb))).2

def pickB : List (List ℕ) → ℕ → List ℕ
  | [], _ => []
  | b :: _, 0 => b
  | _ :: l, i + 1 => pickB l i

def flatB (LB : List (List ℕ)) : List ℕ := List.rec [] (fun b _ ih => b ++ ih) LB

theorem pickB_flat : ∀ (LB : List (List ℕ)) (i : ℕ) (x : ℕ), x ∈ pickB LB i → x ∈ flatB LB
  | [], _, _, h => by simp [pickB] at h
  | b :: l, 0, x, h => List.mem_append_left _ h
  | b :: l, i + 1, x, h => List.mem_append_right _ (pickB_flat l i x h)

def memH (LB : List (List ℕ)) (t : ℕ) : Bool := memB (pickB LB (t % 61)) t

theorem memH_spec (LB : List (List ℕ)) (t : ℕ) (h : memH LB t = true) : t ∈ flatB LB :=
  pickB_flat LB _ t ((memB_iff _ _).1 h)

theorem and_abs (a b : ℕ) : a &&& (a &&& b) = a &&& b ∧ b &&& (a &&& b) = a &&& b := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;> simp only [Nat.testBit_and] <;>
    cases a.testBit i <;> cases b.testBit i <;> rfl

theorem or_abs (a b : ℕ) : a ||| (a ||| b) = a ||| b ∧ b ||| (a ||| b) = a ||| b := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;> simp only [Nat.testBit_or] <;>
    cases a.testBit i <;> cases b.testBit i <;> rfl

theorem and_cert {m m' a b f : ℕ} (h1 : m &&& a = m) (h2 : m' &&& b = m') (h3 : m &&& f = f) (h4 : m' &&& f = f)
    (h5 : f = a &&& b) : m &&& m' = f := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e1 := congrArg (fun t => Nat.testBit t i) h1
  have e2 := congrArg (fun t => Nat.testBit t i) h2
  have e3 := congrArg (fun t => Nat.testBit t i) h3
  have e4 := congrArg (fun t => Nat.testBit t i) h4
  have e5 := congrArg (fun t => Nat.testBit t i) h5
  simp only [Nat.testBit_and] at e1 e2 e3 e4 e5 ⊢
  revert e1 e2 e3 e4 e5
  cases m.testBit i <;> cases m'.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> cases f.testBit i <;> simp

theorem or_cert {m m' a b f : ℕ} (h1 : m ||| a = m) (h2 : m' ||| b = m') (h3 : m ||| f = f) (h4 : m' ||| f = f)
    (h5 : f = a ||| b) : m ||| m' = f := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e1 := congrArg (fun t => Nat.testBit t i) h1
  have e2 := congrArg (fun t => Nat.testBit t i) h2
  have e3 := congrArg (fun t => Nat.testBit t i) h3
  have e4 := congrArg (fun t => Nat.testBit t i) h4
  have e5 := congrArg (fun t => Nat.testBit t i) h5
  simp only [Nat.testBit_or] at e1 e2 e3 e4 e5 ⊢
  revert e1 e2 e3 e4 e5
  cases m.testBit i <;> cases m'.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> cases f.testBit i <;> simp

theorem cover_or {m a b f : ℕ} (h1 : m &&& (a ||| f) = m) (h2 : (a ||| b) &&& f = f) : m &&& (a ||| b) = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e1 := congrArg (fun t => Nat.testBit t i) h1
  have e2 := congrArg (fun t => Nat.testBit t i) h2
  simp only [Nat.testBit_and, Nat.testBit_or] at e1 e2 ⊢
  revert e1 e2
  cases m.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> cases f.testBit i <;> simp

theorem cover_and {m a b f : ℕ} (h1 : m ||| (a &&& f) = m) (h2 : (a &&& b) ||| f = f) : m ||| (a &&& b) = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e1 := congrArg (fun t => Nat.testBit t i) h1
  have e2 := congrArg (fun t => Nat.testBit t i) h2
  simp only [Nat.testBit_and, Nat.testBit_or] at e1 e2 ⊢
  revert e1 e2
  cases m.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> cases f.testBit i <;> simp

theorem and_sub {b c f : ℕ} (h : (b &&& c) &&& f = f) : b &&& f = f := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e := congrArg (fun t => Nat.testBit t i) h
  simp only [Nat.testBit_and] at e ⊢
  revert e
  cases b.testBit i <;> cases c.testBit i <;> cases f.testBit i <;> simp

theorem or_sub {b c f : ℕ} (h : (b ||| c) ||| f = f) : b ||| f = f := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e := congrArg (fun t => Nat.testBit t i) h
  simp only [Nat.testBit_or] at e ⊢
  revert e
  cases b.testBit i <;> cases c.testBit i <;> cases f.testBit i <;> simp

theorem or_sup {b c f : ℕ} (h : (b ||| c) = f) : b ||| f = f := by
  rw [← h, (or_abs b c).1]

theorem and_inf {b c f : ℕ} (h : (b &&& c) = f) : b &&& f = f := by
  rw [← h, (and_abs b c).1]

theorem xor_flip {u f : ℕ} (e : M ^^^ u = f) : u = M ^^^ f := by
  rw [← e, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem imp_spec {x y : ℕ} {c : Bool} (h : (!(Nat.beq x y) || c) = true) (e : x = y) : c = true := by
  subst e
  simpa [Nat.beq_refl] using h

theorem ne_spec {x y : ℕ} (h : (!(Nat.beq x y)) = true) : x ≠ y := by
  intro e
  subst e
  simp [Nat.beq_refl] at h

def filt (L : List ℕ) (p : ℕ → Bool) : List ℕ := List.rec [] (fun a _ ih => Bool.rec ih (a :: ih) (p a)) L

theorem filt_mem (L : List ℕ) (p : ℕ → Bool) {a : ℕ} (ha : a ∈ L) (hp : p a = true) : a ∈ filt L p := by
  induction L with
  | nil => simp at ha
  | cons b l ih =>
    have e : filt (b :: l) p = Bool.rec (filt l p) (b :: filt l p) (p b) := rfl
    rw [e]
    rcases List.mem_cons.1 ha with rfl | ha'
    · rw [hp]; exact List.mem_cons.2 (Or.inl rfl)
    · cases p b with
      | false => exact ih ha'
      | true => exact List.mem_cons_of_mem _ (ih ha')

def memO (opss : List (List ℕ)) (ops : List ℕ) : Bool :=
  List.rec false (fun o _ ih => Bool.rec ih true (decide (o = ops))) opss

theorem memO_spec (opss : List (List ℕ)) (ops : List ℕ) (h : memO opss ops = true) : ops ∈ opss := by
  induction opss with
  | nil => exact absurd h Bool.false_ne_true
  | cons o l ih =>
    have h' : (Bool.rec (memO l ops) true (decide (o = ops)) : Bool) = true := h
    cases hq : decide (o = ops) with
    | true => rw [← of_decide_eq_true hq]; exact List.mem_cons.2 (Or.inl rfl)
    | false => rw [hq] at h'; exact List.mem_cons_of_mem _ (ih h')

def chkE (L : List ℕ) (t : ℕ) (opss : List (List ℕ)) : Bool :=
  (!(Nat.beq t M) || memO opss []) &&
  allR L (fun u => (!(Nat.beq u t) || memO opss [u]) && (!(Nat.beq (M ^^^ u) t) || memO opss [u])) &&
  allR (filt L (fun u => Nat.beq (u &&& t) t)) (fun u =>
    allR (filt L (fun u => Nat.beq (u &&& t) t)) (fun v =>
      !(Nat.beq (u &&& v) t) || Nat.beq u v || memO opss [u, v] || memO opss [v, u])) &&
  allR (filt L (fun u => Nat.beq (u ||| t) t)) (fun u =>
    allR (filt L (fun u => Nat.beq (u ||| t) t)) (fun v =>
      !(Nat.beq (u ||| v) t) || Nat.beq u v || memO opss [u, v] || memO opss [v, u]))

theorem chkE_spec (tw dw : List ℕ) (e : ℕ) (L : List ℕ) (t : ℕ) (opss : List (List ℕ))
    (hL : ∀ u, Av tw dw e u → u ∈ L) (h : chkE L t opss = true) (hd : Dec tw dw e t) :
    ∃ ops ∈ opss, ∀ u ∈ ops, Av tw dw e u := by
  simp only [chkE, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have single : ∀ u, Av tw dw e u → (t = u ∨ t = M ^^^ u) → ∃ ops ∈ opss, ∀ x ∈ ops, Av tw dw e x := by
    intro u hu hx
    have hc := allR_spec L _ h2 u (hL u hu)
    simp only [Bool.and_eq_true] at hc
    refine ⟨[u], ?_, fun x hx' => by rw [List.mem_singleton.1 hx']; exact hu⟩
    rcases hx with hx | hx
    · exact memO_spec _ _ (imp_spec hc.1 hx.symm)
    · exact memO_spec _ _ (imp_spec hc.2 hx.symm)
  have pair : ∀ u v, Av tw dw e u → Av tw dw e v → memO opss [u, v] = true ∨ memO opss [v, u] = true →
      ∃ ops ∈ opss, ∀ x ∈ ops, Av tw dw e x := by
    intro u v hu hv hm
    rcases hm with hm | hm
    · refine ⟨[u, v], memO_spec _ _ hm, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hu
      · rw [List.mem_singleton.1 hx]; exact hv
    · refine ⟨[v, u], memO_spec _ _ hm, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hv
      · rw [List.mem_singleton.1 hx]; exact hu
  rcases hd with hM | ⟨u, hu, hx⟩ | ⟨u, v, hu, hv, hx | hx⟩
  · exact ⟨[], memO_spec _ _ (imp_spec h1 hM), fun x hx => by simp at hx⟩
  · exact single u hu hx
  · by_cases huv : u = v
    · subst huv
      exact single u hu (Or.inl (by rw [hx, Nat.and_self]))
    · have fu : u ∈ filt L (fun u => Nat.beq (u &&& t) t) :=
        filt_mem _ _ (hL u hu) (by show Nat.beq (u &&& t) t = true; rw [hx, (and_abs u v).1]; exact Nat.beq_refl _)
      have fv : v ∈ filt L (fun u => Nat.beq (u &&& t) t) :=
        filt_mem _ _ (hL v hv) (by show Nat.beq (v &&& t) t = true; rw [hx, (and_abs u v).2]; exact Nat.beq_refl _)
      have hc := allR_spec _ _ (allR_spec _ _ h3 u fu) v fv
      simp only [Bool.or_eq_true] at hc
      rcases hc with ((hc | hc) | hc) | hc
      · exact absurd hx.symm (ne_spec hc)
      · exact absurd (Nat.eq_of_beq_eq_true hc) huv
      · exact pair u v hu hv (Or.inl hc)
      · exact pair u v hu hv (Or.inr hc)
  · by_cases huv : u = v
    · subst huv
      exact single u hu (Or.inl (by rw [hx, Nat.or_self]))
    · have fu : u ∈ filt L (fun u => Nat.beq (u ||| t) t) :=
        filt_mem _ _ (hL u hu) (by show Nat.beq (u ||| t) t = true; rw [hx, (or_abs u v).1]; exact Nat.beq_refl _)
      have fv : v ∈ filt L (fun u => Nat.beq (u ||| t) t) :=
        filt_mem _ _ (hL v hv) (by show Nat.beq (v ||| t) t = true; rw [hx, (or_abs u v).2]; exact Nat.beq_refl _)
      have hc := allR_spec _ _ (allR_spec _ _ h4 u fu) v fv
      simp only [Bool.or_eq_true] at hc
      rcases hc with ((hc | hc) | hc) | hc
      · exact absurd hx.symm (ne_spec hc)
      · exact absurd (Nat.eq_of_beq_eq_true hc) huv
      · exact pair u v hu hv (Or.inl hc)
      · exact pair u v hu hv (Or.inr hc)

def covA (A B : List ℕ) (u : ℕ) : Bool := memB A u || anyR B (fun m => Nat.beq (m &&& u) m)

def covO (A2 B2 : List ℕ) (u : ℕ) : Bool := memB A2 u || anyR B2 (fun m => Nat.beq (m ||| u) m)

abbrev PT (T : ℕ) (A B A2 B2 : List ℕ) (u : ℕ) : Prop :=
  (u &&& T = T → u ∈ A ∨ ∃ m ∈ B, m &&& u = m) ∧ (u ||| T = T → u ∈ A2 ∨ ∃ m ∈ B2, m ||| u = m) ∧ M ^^^ u ≠ T

theorem covA_spec {A B : List ℕ} {u : ℕ} (h : covA A B u = true) : u ∈ A ∨ ∃ m ∈ B, m &&& u = m := by
  simp only [covA, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl ((memB_iff _ _).1 h)
  · obtain ⟨m, hm, e⟩ := anyR_spec _ _ h
    exact Or.inr ⟨m, hm, Nat.eq_of_beq_eq_true e⟩

theorem covO_spec {A2 B2 : List ℕ} {u : ℕ} (h : covO A2 B2 u = true) : u ∈ A2 ∨ ∃ m ∈ B2, m ||| u = m := by
  simp only [covO, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl ((memB_iff _ _).1 h)
  · obtain ⟨m, hm, e⟩ := anyR_spec _ _ h
    exact Or.inr ⟨m, hm, Nat.eq_of_beq_eq_true e⟩

def pt (T : ℕ) (A B A2 B2 : List ℕ) (u : ℕ) : Bool :=
  (!(Nat.beq (u &&& T) T) || covA A B u) && (!(Nat.beq (u ||| T) T) || covO A2 B2 u) && !(Nat.beq (M ^^^ u) T)

theorem pt_spec {T : ℕ} {A B A2 B2 : List ℕ} {u : ℕ} (h : pt T A B A2 B2 u = true) : PT T A B A2 B2 u := by
  simp only [pt, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨fun e => covA_spec (imp_spec h1 e), fun e => covO_spec (imp_spec h2 e), ne_spec h3⟩

def rowT (T : ℕ) (A B A2 B2 : List ℕ) (a : ℕ) (tl : List ℕ) : Bool :=
  (anyR B (fun m => Nat.beq (m &&& (a ||| T)) m) ||
    allR tl (fun b => !(Nat.beq ((a ||| b) &&& T) T) || covA A B (a ||| b))) &&
  (anyR B2 (fun m => Nat.beq (m ||| (a &&& T)) m) ||
    allR tl (fun b => !(Nat.beq ((a &&& b) ||| T) T) || covO A2 B2 (a &&& b))) &&
  (!(Nat.beq (a &&& T) T) || allR tl (fun b => !(Nat.beq ((a &&& b) &&& T) T) || covA A B (a &&& b))) &&
  (!(Nat.beq (a ||| T) T) || allR tl (fun b => !(Nat.beq ((a ||| b) ||| T) T) || covO A2 B2 (a ||| b))) &&
  (!(Nat.beq (a ||| (M ^^^ T)) (M ^^^ T)) || allR tl (fun b => !(Nat.beq (a ||| b) (M ^^^ T)))) &&
  (!(Nat.beq (a &&& (M ^^^ T)) (M ^^^ T)) || allR tl (fun b => !(Nat.beq (a &&& b) (M ^^^ T))))

theorem rowT_spec (T : ℕ) (A B A2 B2 : List ℕ) (a : ℕ) (tl : List ℕ) (h : rowT T A B A2 B2 a tl = true) :
    ∀ b ∈ tl, PT T A B A2 B2 (a ||| b) ∧ PT T A B A2 B2 (a &&& b) := by
  simp only [rowT, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  intro b hb
  have orA : (a ||| b) &&& T = T → a ||| b ∈ A ∨ ∃ m ∈ B, m &&& (a ||| b) = m := by
    intro e
    rcases h1 with h1 | h1
    · obtain ⟨m, hm, em⟩ := anyR_spec _ _ h1
      exact Or.inr ⟨m, hm, cover_or (Nat.eq_of_beq_eq_true em) e⟩
    · exact covA_spec (imp_spec (allR_spec _ _ h1 b hb) e)
  have andO : (a &&& b) ||| T = T → a &&& b ∈ A2 ∨ ∃ m ∈ B2, m ||| (a &&& b) = m := by
    intro e
    rcases h2 with h2 | h2
    · obtain ⟨m, hm, em⟩ := anyR_spec _ _ h2
      exact Or.inr ⟨m, hm, cover_and (Nat.eq_of_beq_eq_true em) e⟩
    · exact covO_spec (imp_spec (allR_spec _ _ h2 b hb) e)
  have andA : (a &&& b) &&& T = T → a &&& b ∈ A ∨ ∃ m ∈ B, m &&& (a &&& b) = m := by
    intro e
    rcases h3 with h3 | h3
    · exact absurd (and_sub e) (ne_spec h3)
    · exact covA_spec (imp_spec (allR_spec _ _ h3 b hb) e)
  have orO : (a ||| b) ||| T = T → a ||| b ∈ A2 ∨ ∃ m ∈ B2, m ||| (a ||| b) = m := by
    intro e
    rcases h4 with h4 | h4
    · exact absurd (or_sub e) (ne_spec h4)
    · exact covO_spec (imp_spec (allR_spec _ _ h4 b hb) e)
  have nO : M ^^^ (a ||| b) ≠ T := by
    intro e
    have eg : a ||| b = M ^^^ T := xor_flip e
    rcases h5 with h5 | h5
    · exact ne_spec h5 (or_sup eg)
    · exact ne_spec (allR_spec _ _ h5 b hb) eg
  have nA : M ^^^ (a &&& b) ≠ T := by
    intro e
    have eg : a &&& b = M ^^^ T := xor_flip e
    rcases h6 with h6 | h6
    · exact ne_spec h6 (and_inf eg)
    · exact ne_spec (allR_spec _ _ h6 b hb) eg
  exact ⟨⟨orA, orO, nO⟩, ⟨andA, andO, nA⟩⟩

def allT (L : List ℕ) (f : ℕ → List ℕ → Bool) : Bool :=
  List.rec true (fun a l ih => Bool.rec false ih (f a (a :: l))) L

theorem allT_spec (L : List ℕ) (f : ℕ → List ℕ → Bool) (h : allT L f = true) :
    ∀ a ∈ L, ∀ b ∈ L, (∃ tl, f a tl = true ∧ b ∈ tl) ∨ (∃ tl, f b tl = true ∧ a ∈ tl) := by
  induction L with
  | nil => intro a ha; cases ha
  | cons c l ih =>
    have h' : (Bool.rec false (allT l f) (f c (c :: l)) : Bool) = true := h
    cases hc : f c (c :: l) with
    | false => rw [hc] at h'; exact absurd h' Bool.false_ne_true
    | true =>
      rw [hc] at h'
      intro a ha b hb
      rcases List.mem_cons.1 ha with rfl | ha'
      · exact Or.inl ⟨_, hc, hb⟩
      · rcases List.mem_cons.1 hb with rfl | hb'
        · exact Or.inr ⟨_, hc, ha⟩
        · exact ih h' a ha' b hb'

def chkScan (L : List ℕ) (T : ℕ) (A B A2 B2 : List ℕ) : Bool :=
  allR L (pt T A B A2 B2) && pt T A B A2 B2 M && allR L (fun a => pt T A B A2 B2 (M ^^^ a)) &&
  allT L (rowT T A B A2 B2)

theorem scan_spec (L : List ℕ) (T : ℕ) (A B A2 B2 : List ℕ) (hL : ∀ t, Reach 2 t → t ∈ L)
    (h : chkScan L T A B A2 B2 = true) : ∀ u, Reach 3 u → PT T A B A2 B2 u := by
  simp only [chkScan, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  intro u hu
  rcases (reach_succ 2 u).1 hu with hu | hu | ⟨a, ha, hu⟩ | ⟨a, b, ha, hb, hu | hu⟩
  · exact pt_spec (allR_spec L _ h1 u (hL u hu))
  · subst hu; exact pt_spec h2
  · subst hu; exact pt_spec (allR_spec L _ h3 a (hL a ha))
  · subst hu
    rcases allT_spec L _ h4 a (hL a ha) b (hL b hb) with ⟨tl, ht, hbt⟩ | ⟨tl, ht, hat⟩
    · exact (rowT_spec T A B A2 B2 a tl ht b hbt).2
    · rw [Nat.land_comm]; exact (rowT_spec T A B A2 B2 b tl ht a hat).2
  · subst hu
    rcases allT_spec L _ h4 a (hL a ha) b (hL b hb) with ⟨tl, ht, hbt⟩ | ⟨tl, ht, hat⟩
    · exact (rowT_spec T A B A2 B2 a tl ht b hbt).1
    · rw [Nat.lor_comm]; exact (rowT_spec T A B A2 B2 b tl ht a hat).1

def chkTop (T : ℕ) (A B A2 B2 : List ℕ) (opss : List (List ℕ)) : Bool :=
  !(Nat.beq T M) &&
  allR A (fun a => Nat.beq (a &&& T) T && !(Nat.beq a T)) &&
  allR B (fun m => Nat.beq (m &&& T) T &&
    allR (A ++ B) (fun m' => !(Nat.beq (m &&& m') T) && !(Nat.beq (m' &&& m) T))) &&
  allR A (fun a => allR A (fun b => !(Nat.beq (a &&& b) T) || memO opss [a, b] || memO opss [b, a])) &&
  allR A2 (fun a => Nat.beq (a ||| T) T && !(Nat.beq a T)) &&
  allR B2 (fun m => Nat.beq (m ||| T) T &&
    allR (A2 ++ B2) (fun m' => !(Nat.beq (m ||| m') T) && !(Nat.beq (m' ||| m) T))) &&
  allR A2 (fun a => allR A2 (fun b => !(Nat.beq (a ||| b) T) || memO opss [a, b] || memO opss [b, a]))

theorem top_spec (tw dw : List ℕ) (T : ℕ) (A B A2 B2 : List ℕ) (opss : List (List ℕ))
    (hP : ∀ u, Av tw dw 3 u → PT T A B A2 B2 u) (h : chkTop T A B A2 B2 opss = true) (hd : Dec tw dw 3 T) :
    ∃ ops ∈ opss, ∀ u ∈ ops, Av tw dw 3 u := by
  simp only [chkTop, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, hA⟩, hB⟩, hAA⟩, hA2⟩, hB2⟩, hAA2⟩ := h
  have sA : ∀ a ∈ A, a &&& T = T ∧ a ≠ T := fun a ha => by
    have := allR_spec _ _ hA a ha
    simp only [Bool.and_eq_true] at this
    exact ⟨Nat.eq_of_beq_eq_true this.1, ne_spec this.2⟩
  have sB : ∀ m ∈ B, m &&& T = T ∧ ∀ m' ∈ A ++ B, m &&& m' ≠ T ∧ m' &&& m ≠ T := fun m hm => by
    have := allR_spec _ _ hB m hm
    simp only [Bool.and_eq_true] at this
    refine ⟨Nat.eq_of_beq_eq_true this.1, fun m' hm' => ?_⟩
    have h2 := allR_spec _ _ this.2 m' hm'
    simp only [Bool.and_eq_true] at h2
    exact ⟨ne_spec h2.1, ne_spec h2.2⟩
  have sA2 : ∀ a ∈ A2, a ||| T = T ∧ a ≠ T := fun a ha => by
    have := allR_spec _ _ hA2 a ha
    simp only [Bool.and_eq_true] at this
    exact ⟨Nat.eq_of_beq_eq_true this.1, ne_spec this.2⟩
  have sB2 : ∀ m ∈ B2, m ||| T = T ∧ ∀ m' ∈ A2 ++ B2, m ||| m' ≠ T ∧ m' ||| m ≠ T := fun m hm => by
    have := allR_spec _ _ hB2 m hm
    simp only [Bool.and_eq_true] at this
    refine ⟨Nat.eq_of_beq_eq_true this.1, fun m' hm' => ?_⟩
    have h2 := allR_spec _ _ this.2 m' hm'
    simp only [Bool.and_eq_true] at h2
    exact ⟨ne_spec h2.1, ne_spec h2.2⟩
  have pair : ∀ u v, Av tw dw 3 u → Av tw dw 3 v → memO opss [u, v] = true ∨ memO opss [v, u] = true →
      ∃ ops ∈ opss, ∀ x ∈ ops, Av tw dw 3 x := by
    intro u v hu hv hm
    rcases hm with hm | hm
    · refine ⟨[u, v], memO_spec _ _ hm, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hu
      · rw [List.mem_singleton.1 hx]; exact hv
    · refine ⟨[v, u], memO_spec _ _ hm, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hv
      · rw [List.mem_singleton.1 hx]; exact hu
  have notT : ∀ u, Av tw dw 3 u → u ≠ T := by
    intro u hu e
    rcases (hP u hu).1 (by rw [e, Nat.and_self]) with hm | ⟨m, hm, em⟩
    · exact (sA u hm).2 e
    · rw [e] at em
      have hmT : m = T := em.symm.trans (sB m hm).1
      exact ((sB m hm).2 m (List.mem_append_right _ hm)).1 (by rw [hmT, Nat.and_self])
  rcases hd with hM | ⟨u, hu, hx | hx⟩ | ⟨u, v, hu, hv, hx | hx⟩
  · exact absurd hM (ne_spec h0)
  · exact absurd hx.symm (notT u hu)
  · exact absurd hx.symm (hP u hu).2.2
  · have cu := (hP u hu).1 (by rw [hx]; exact (and_abs u v).1)
    have cv := (hP v hv).1 (by rw [hx]; exact (and_abs u v).2)
    have wv : ∃ m' ∈ A ++ B, m' &&& v = m' ∧ m' &&& T = T := by
      rcases cv with hv' | ⟨m', hm', e'⟩
      · exact ⟨v, List.mem_append_left _ hv', Nat.and_self v, (sA v hv').1⟩
      · exact ⟨m', List.mem_append_right _ hm', e', (sB m' hm').1⟩
    rcases cu with hu' | ⟨m, hm, e⟩
    · rcases cv with hv' | ⟨m', hm', e'⟩
      · have hc := allR_spec _ _ (allR_spec _ _ hAA u hu') v hv'
        simp only [Bool.or_eq_true] at hc
        rcases hc with (hc | hc) | hc
        · exact absurd hx.symm (ne_spec hc)
        · exact pair u v hu hv (Or.inl hc)
        · exact pair u v hu hv (Or.inr hc)
      · exact absurd (and_cert (Nat.and_self u) e' (sA u hu').1 (sB m' hm').1 hx)
          ((sB m' hm').2 u (List.mem_append_left _ hu')).2
    · obtain ⟨m', hm', e', f'⟩ := wv
      exact absurd (and_cert e e' (sB m hm).1 f' hx) ((sB m hm).2 m' hm').1
  · have cu := (hP u hu).2.1 (by rw [hx]; exact (or_abs u v).1)
    have cv := (hP v hv).2.1 (by rw [hx]; exact (or_abs u v).2)
    have wv : ∃ m' ∈ A2 ++ B2, m' ||| v = m' ∧ m' ||| T = T := by
      rcases cv with hv' | ⟨m', hm', e'⟩
      · exact ⟨v, List.mem_append_left _ hv', Nat.or_self v, (sA2 v hv').1⟩
      · exact ⟨m', List.mem_append_right _ hm', e', (sB2 m' hm').1⟩
    rcases cu with hu' | ⟨m, hm, e⟩
    · rcases cv with hv' | ⟨m', hm', e'⟩
      · have hc := allR_spec _ _ (allR_spec _ _ hAA2 u hu') v hv'
        simp only [Bool.or_eq_true] at hc
        rcases hc with (hc | hc) | hc
        · exact absurd hx.symm (ne_spec hc)
        · exact pair u v hu hv (Or.inl hc)
        · exact pair u v hu hv (Or.inr hc)
      · exact absurd (or_cert (Nat.or_self u) e' (sA2 u hu').1 (sB2 m' hm').1 hx)
          ((sB2 m' hm').2 u (List.mem_append_left _ hu')).2
    · obtain ⟨m', hm', e', f'⟩ := wv
      exact absurd (or_cert e e' (sB2 m hm).1 f' hx) ((sB2 m hm).2 m' hm').1

def allC (C : List (ℕ × ℕ × List (List ℕ))) (p : ℕ × ℕ × List (List ℕ) → Bool) : Bool :=
  List.rec true (fun a _ ih => Bool.rec false ih (p a)) C

theorem allC_spec (C : List (ℕ × ℕ × List (List ℕ))) (p : ℕ × ℕ × List (List ℕ) → Bool) (h : allC C p = true) :
    ∀ x ∈ C, p x = true := by
  induction C with
  | nil => intro x hx; cases hx
  | cons a l ih =>
    intro x hx
    have h' : (Bool.rec false (allC l p) (p a) : Bool) = true := h
    cases hp : p a with
    | false => rw [hp] at h'; exact absurd h' Bool.false_ne_true
    | true =>
      rw [hp] at h'
      rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]; exact hp
      · exact ih h' x hx

def certOK (L1 L2 : List ℕ) (T : ℕ) (A B A2 B2 : List ℕ) (C : List (ℕ × ℕ × List (List ℕ))) : Bool :=
  allC C (fun e => (Nat.beq e.2.1 1 && chkE L0 e.1 e.2.2) || (Nat.beq e.2.1 2 && chkE L1 e.1 e.2.2) ||
    (Nat.beq e.2.1 3 && chkE L2 e.1 e.2.2) || (Nat.beq e.2.1 4 && Nat.beq e.1 T && chkTop T A B A2 B2 e.2.2))

theorem certOK_spec (tw dw : List ℕ) (hC : Clo tw dw) (L1 L2 : List ℕ) (T : ℕ) (A B A2 B2 : List ℕ)
    (C : List (ℕ × ℕ × List (List ℕ)))
    (h1 : ∀ t, Reach 1 t → t ∈ L1) (h2 : ∀ t, Reach 2 t → t ∈ L2) (hP : ∀ u, Reach 3 u → PT T A B A2 B2 u)
    (h : certOK L1 L2 T A B A2 B2 C = true) :
    ∀ t e opss, (t, e + 1, opss) ∈ C → Dec tw dw e t → ∃ ops ∈ opss, ∀ u ∈ ops, Av tw dw e u := by
  intro t e opss hm hd
  have hx := allC_spec C _ h _ hm
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hx
  rcases hx with ((⟨he, hc⟩ | ⟨he, hc⟩) | ⟨he, hc⟩) | ⟨⟨he, hT⟩, hc⟩
  · have e0 : e = 0 := by have := Nat.eq_of_beq_eq_true he; omega
    subst e0
    exact chkE_spec tw dw 0 L0 t opss (fun u hu => av0 hC hu) hc hd
  · have e1 : e = 1 := by have := Nat.eq_of_beq_eq_true he; omega
    subst e1
    exact chkE_spec tw dw 1 L1 t opss (fun u hu => h1 u (av_reach hC 1 u hu)) hc hd
  · have e2 : e = 2 := by have := Nat.eq_of_beq_eq_true he; omega
    subst e2
    exact chkE_spec tw dw 2 L2 t opss (fun u hu => h2 u (av_reach hC 2 u hu)) hc hd
  · have e3 : e = 3 := by have := Nat.eq_of_beq_eq_true he; omega
    subst e3
    have tT : t = T := Nat.eq_of_beq_eq_true hT
    subst tT
    exact top_spec tw dw t A B A2 B2 opss (fun u hu => hP u (av_reach hC 3 u hu)) hc hd

def look (C : List (ℕ × ℕ × List (List ℕ))) (t d : ℕ) : Bool × List (List ℕ) :=
  List.rec (false, []) (fun e _ ih => Bool.rec ih (true, e.2.2) (Nat.beq e.1 t && Nat.beq e.2.1 d)) C

theorem look_spec (C : List (ℕ × ℕ × List (List ℕ))) (t d : ℕ) (h : (look C t d).1 = true) :
    (t, d, (look C t d).2) ∈ C := by
  induction C with
  | nil => exact absurd h Bool.false_ne_true
  | cons a l ih =>
    have e : look (a :: l) t d = Bool.rec (look l t d) (true, a.2.2) (Nat.beq a.1 t && Nat.beq a.2.1 d) := rfl
    rw [e] at h ⊢
    cases hq : (Nat.beq a.1 t && Nat.beq a.2.1 d) with
    | true =>
      simp only [Bool.and_eq_true] at hq
      have e1 := Nat.eq_of_beq_eq_true hq.1
      have e2 := Nat.eq_of_beq_eq_true hq.2
      refine List.mem_cons.2 (Or.inl ?_)
      obtain ⟨a1, a2, a3⟩ := a
      simp only at e1 e2
      subst e1 e2
      rfl
    | false =>
      rw [hq] at h
      exact List.mem_cons_of_mem _ (ih h)

def doneB (dn : List (ℕ × ℕ)) (t d : ℕ) : Bool :=
  List.rec false (fun e _ ih => Bool.rec ih true (Nat.beq e.1 t && Nat.ble e.2 d)) dn

def addT (hv : List ℕ) (t : ℕ) : List ℕ := Bool.rec (Bool.rec (t :: hv) hv (memB hv t)) hv (memB L0 t)

def addAll (hv : List ℕ) (ops : List ℕ) : List ℕ := List.rec hv (fun u _ ih => addT ih u) ops

def allO (L : List (List ℕ)) (p : List ℕ → Bool) : Bool := List.rec true (fun a _ ih => Bool.rec false ih (p a)) L

theorem allO_spec (L : List (List ℕ)) (p : List ℕ → Bool) (h : allO L p = true) : ∀ x ∈ L, p x = true := by
  induction L with
  | nil => intro x hx; cases hx
  | cons a l ih =>
    intro x hx
    have h' : (Bool.rec false (allO l p) (p a) : Bool) = true := h
    cases hp : p a with
    | false => rw [hp] at h'; exact absurd h' Bool.false_ne_true
    | true =>
      rw [hp] at h'
      rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]; exact hp
      · exact ih h' x hx

def stepS (K : ℕ) (C : List (ℕ × ℕ × List (List ℕ)))
    (ih : List (ℕ × ℕ) → List ℕ → List (ℕ × ℕ) → Bool) :
    List (ℕ × ℕ) → List ℕ → List (ℕ × ℕ) → Bool
  | [], _, _ => false
  | p :: rest, hv, dn =>
    Bool.rec
      (Bool.rec
        (Bool.rec
          ((look C p.1 p.2).1 &&
            allO (look C p.1 p.2).2 (fun ops =>
              Bool.rec (ih (ops.map (fun u => (u, p.2 - 1)) ++ rest) (addAll hv ops) ((p.1, p.2) :: dn))
                true (Nat.ble K (addAll hv ops).length)))
          true (Nat.beq p.2 0))
        (ih rest hv dn) (doneB dn p.1 p.2))
      (ih rest hv dn) (memB L0 p.1)

def srch (K : ℕ) (C : List (ℕ × ℕ × List (List ℕ))) (n : ℕ) : List (ℕ × ℕ) → List ℕ → List (ℕ × ℕ) → Bool :=
  Nat.rec (fun _ _ _ => false) (fun _ ih => stepS K C ih) n

theorem addT_spec {tw dw : List ℕ} (hC : Clo tw dw) (hv : List ℕ) (u e : ℕ) (hu : Av tw dw e u)
    (hnd : hv.Nodup) (hs : ∀ x ∈ hv, x ∈ tw.drop 6) :
    (addT hv u).Nodup ∧ ∀ x ∈ addT hv u, x ∈ tw.drop 6 := by
  have e0 : addT hv u = Bool.rec (Bool.rec (u :: hv) hv (memB hv u)) hv (memB L0 u) := rfl
  rw [e0]
  cases h0 : memB L0 u with
  | true => exact ⟨hnd, hs⟩
  | false =>
    cases h1 : memB hv u with
    | true => exact ⟨hnd, hs⟩
    | false =>
      have hn0 : u ∉ L0 := fun hm => by rw [(memB_iff _ _).2 hm] at h0; exact Bool.noConfusion h0
      have hn1 : u ∉ hv := fun hm => by rw [(memB_iff _ _).2 hm] at h1; exact Bool.noConfusion h1
      refine ⟨List.nodup_cons.2 ⟨hn1, hnd⟩, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact av_gt hC hu hn0
      · exact hs x hx

theorem addAll_spec {tw dw : List ℕ} (hC : Clo tw dw) (e : ℕ) : ∀ (ops hv : List ℕ), (∀ u ∈ ops, Av tw dw e u) →
    hv.Nodup → (∀ x ∈ hv, x ∈ tw.drop 6) →
    (addAll hv ops).Nodup ∧ ∀ x ∈ addAll hv ops, x ∈ tw.drop 6
  | [], hv, _, hnd, hs => ⟨hnd, hs⟩
  | u :: ops, hv, hu, hnd, hs => by
      have ih := addAll_spec hC e ops hv (fun x hx => hu x (List.mem_cons_of_mem _ hx)) hnd hs
      exact addT_spec hC (addAll hv ops) u e (hu u (by simp)) ih.1 ih.2

theorem nodup_le (hv G : List ℕ) (hnd : hv.Nodup) (hs : ∀ x ∈ hv, x ∈ G) : hv.length ≤ G.length :=
  (List.Nodup.subperm hnd (fun x hx => hs x hx)).length_le

theorem srch_sound (K : ℕ) (C : List (ℕ × ℕ × List (List ℕ))) (tw dw : List ℕ) (hC : Clo tw dw)
    (hcert : ∀ t e opss, (t, e + 1, opss) ∈ C → Dec tw dw e t → ∃ ops ∈ opss, ∀ u ∈ ops, Av tw dw e u) :
    ∀ n pend hv dn, srch K C n pend hv dn = true →
      (∀ p ∈ pend, Av tw dw p.2 p.1) → hv.Nodup → (∀ x ∈ hv, x ∈ tw.drop 6) → K ≤ (tw.drop 6).length := by
  intro n
  induction n with
  | zero => intro pend hv dn h; exact absurd h Bool.false_ne_true
  | succ n ih =>
    intro pend hv dn h hp hnd hs
    have h' : stepS K C (srch K C n) pend hv dn = true := h
    rcases pend with _ | ⟨p, rest⟩
    · exact absurd h' Bool.false_ne_true
    · have hrest : ∀ q ∈ rest, Av tw dw q.2 q.1 := fun q hq => hp q (List.mem_cons_of_mem _ hq)
      have hp1 : Av tw dw p.2 p.1 := hp p (by simp)
      have e0 : stepS K C (srch K C n) (p :: rest) hv dn =
        Bool.rec
          (Bool.rec
            (Bool.rec
              ((look C p.1 p.2).1 &&
                allO (look C p.1 p.2).2 (fun ops =>
                  Bool.rec (srch K C n (ops.map (fun u => (u, p.2 - 1)) ++ rest) (addAll hv ops) ((p.1, p.2) :: dn))
                    true (Nat.ble K (addAll hv ops).length)))
              true (Nat.beq p.2 0))
            (srch K C n rest hv dn) (doneB dn p.1 p.2))
          (srch K C n rest hv dn) (memB L0 p.1) := rfl
      rw [e0] at h'
      cases h0 : memB L0 p.1 with
      | true => rw [h0] at h'; exact ih rest hv dn h' hrest hnd hs
      | false =>
        rw [h0] at h'
        have hn0 : p.1 ∉ L0 := fun hm => by rw [(memB_iff _ _).2 hm] at h0; exact Bool.noConfusion h0
        cases h1 : doneB dn p.1 p.2 with
        | true => rw [h1] at h'; exact ih rest hv dn h' hrest hnd hs
        | false =>
          rw [h1] at h'
          cases h2 : Nat.beq p.2 0 with
          | true =>
            have hz : p.2 = 0 := Nat.eq_of_beq_eq_true h2
            rw [hz] at hp1
            exact absurd (av0 hC hp1) hn0
          | false =>
            rw [h2] at h'
            have hz : p.2 ≠ 0 := Nat.ne_of_beq_eq_false h2
            obtain ⟨e, he⟩ : ∃ e, p.2 = e + 1 := ⟨p.2 - 1, by omega⟩
            simp only [Bool.and_eq_true] at h'
            obtain ⟨hl, ha⟩ := h'
            have hmem := look_spec C p.1 p.2 hl
            have hmem' : (p.1, e + 1, (look C p.1 p.2).2) ∈ C := by rw [← he]; exact hmem
            have hp1' : Av tw dw (e + 1) p.1 := by rw [← he]; exact hp1
            have hdec := av_expand hC hp1' hn0
            obtain ⟨ops, hops, hav⟩ := hcert p.1 e _ hmem' hdec
            have hb := allO_spec _ _ ha ops hops
            beta_reduce at hb
            have hadd := addAll_spec hC e ops hv hav hnd hs
            cases h3 : Nat.ble K (addAll hv ops).length with
            | true =>
              exact le_trans (Nat.le_of_ble_eq_true h3) (nodup_le _ _ hadd.1 hadd.2)
            | false =>
              rw [h3] at hb
              refine ih _ _ _ hb ?_ hadd.1 hadd.2
              intro q hq
              rcases List.mem_append.1 hq with hq | hq
              · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
                show Av tw dw (p.2 - 1) u
                rw [he, Nat.add_sub_cancel]
                exact hav u hu
              · exact hrest q hq

theorem idx_lt : ∀ x : Fin 6 → Bool, tableIndex x < 64 := by decide +kernel

theorem idx_surj : ∀ i : Fin 64, tableIndex (fun j : Fin 6 => (i : ℕ).testBit j) = i := by decide +kernel

theorem base_bits : ∀ x : Fin 6 → Bool, ∀ i : Fin 6,
    (List.ofFn x).getD i false = (XS.getD i 0).testBit (tableIndex x) := by decide +kernel

theorem base_all (x : Fin 6 → Bool) : ∀ i, (List.ofFn x).getD i false = (XS.getD i 0).testBit (tableIndex x) := by
  intro i
  by_cases hi : i < 6
  · exact base_bits x ⟨i, hi⟩
  · have e1 : (List.ofFn x).getD i false = false := List.getD_eq_default _ _ (by simp; omega)
    have e2 : XS.getD i 0 = 0 := List.getD_eq_default _ _ (by simp [XS]; omega)
    rw [e1, e2]; simp

theorem main (N K T fuel : ℕ) (hK : K = N + 1) (hT : T < 2 ^ 64) (L1 : List ℕ) (LB : List (List ℕ))
    (A B A2 B2 : List ℕ) (C : List (ℕ × ℕ × List (List ℕ)))
    (c1 : allLvl L0 (memB L1) = true) (c2 : allLvl L1 (memH LB) = true)
    (c3 : chkScan (flatB LB) T A B A2 B2 = true) (c4 : certOK L1 (flatB LB) T A B A2 B2 C = true)
    (c5 : srch K C fuel [(T, 4)] [T] [] = true) (c6 : memB L0 T = false) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
      C.size = N ∧ C.depth 6 ≤ 4 ∧
      ∀ x : Fin 6 → Bool,
        C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (T : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  rintro ⟨Cc, hF, -, hN, hD, hE⟩
  have hg : ∀ g ∈ Cc.gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    have h := hF g hg
    exact ⟨by simpa using h.1, h.2⟩
  have hC : Clo (tabs Cc.gates XS) (Cc.depths 6) := clo_fold Cc.gates XS _ hg clo0
  have hbits : ∀ x : Fin 6 → Bool, ∀ i, (Cc.wires (List.ofFn x)).getD i false =
      ((tabs Cc.gates XS).getD i 0).testBit (tableIndex x) := fun x =>
    bits_fold _ (idx_lt x) Cc.gates _ _ hg (by simp [XS]) (base_all x)
  have hav : Av (tabs Cc.gates XS) (Cc.depths 6) (Cc.depth 6) ((tabs Cc.gates XS).getD Cc.output 0) :=
    ⟨Cc.output, rfl, le_refl _⟩
  have hlt := reach_lt _ _ (av_reach hC _ _ hav)
  have heq : (tabs Cc.gates XS).getD Cc.output 0 = T := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 64
    · have hx := idx_surj ⟨i, hi⟩
      have h1 := hbits (fun j : Fin 6 => i.testBit j) Cc.output
      have h2 := hE (fun j : Fin 6 => i.testBit j)
      simp only [hx] at h1 h2
      exact h1.symm.trans h2
    · have h64 : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt h64), Nat.testBit_lt_two_pow (lt_of_lt_of_le hT h64)]
  rw [heq] at hav
  have hav4 : Av (tabs Cc.gates XS) (Cc.depths 6) 4 T := av_mono hD hav
  have l0 : ∀ t, Reach 0 t → t ∈ L0 := fun t ht => ht
  have l1 : ∀ t, Reach 1 t → t ∈ L1 := fun t ht => (memB_iff _ _).1 (allLvl_spec L0 _ c1 0 l0 t ht)
  have l2 : ∀ t, Reach 2 t → t ∈ flatB LB := fun t ht => memH_spec LB t (allLvl_spec L1 _ c2 1 l1 t ht)
  have hP := scan_spec (flatB LB) T A B A2 B2 l2 c3
  have hcert := certOK_spec _ _ hC L1 (flatB LB) T A B A2 B2 C l1 l2 hP c4
  have hn0 : T ∉ L0 := fun hm => by rw [(memB_iff _ _).2 hm] at c6; exact Bool.noConfusion c6
  have hle := srch_sound K C _ _ hC hcert fuel [(T, 4)] [T] [] c5
    (fun q hq => by rw [List.mem_singleton.1 hq]; exact hav4)
    (List.nodup_singleton T)
    (fun x hx => by rw [List.mem_singleton.1 hx]; exact av_gt hC hav4 hn0)
  rw [List.length_drop, tabs_length] at hle
  simp only [Circuit.size] at hN
  simp only [XS, List.length_cons, List.length_nil] at hle
  omega

def L1 : List ℕ := [0, 4294967295, 281470681808895, 71777214294589695, 1085102592571150095, 3689348814741910323, 6148914691236517205, 9838263505978427528, 11574427654092267680, 12249977906276641280, 12297641735351828480, 12297829379609722880, 12297829382473034410, 13889313184910721216, 14699973487531969536, 14757170082422194176, 14757395255531667456, 14757395258967641292, 17216961135462248174, 17294086455919964160, 17361376567555522560, 17361641477096079360, 17361641481138401520, 18085043209519168250, 18229723555195321596, 18374686483949813760, 18374966855136706560, 18374966859414961920, 18422818335611355050, 18432388630850633676, 18442521884633399280, 18446462598732840960, 18446462603027742720, 18446650250148948650, 18446687779573189836, 18446727516610621680, 18446742978492890880, 18446744069414584320, 18446744072277895850, 18446744072850558156, 18446744073456906480, 18446744073692839680, 18446744073709486080, 18446744073709551615]

def LB : List (List ℕ) := [[0, 17221746283081887487, 18389322302273879859, 18440833009002938346, 18445899429735890892, 18446738554592361210, 18446744073709527200, 18446744073709551600], [3422604288, 45036683478958240, 1085086035472220160, 1229782938247303441, 12249977906276597760, 12321755120571230975, 13489331139763223347, 14468034567615334600, 17361376563513262080, 18422724877111787520, 18432388630837264128, 18442520853841248000, 18446744073658236144, 18446744073706209228, 18446744073709507925], [4222189076152335, 67555025202708480, 2459565876494606882, 6148914691230946560, 6872316419617283935, 12297828649465282560, 14699960293392433152, 17723342342633903445, 18229710309516177648, 18432332555757604044, 18446727516610625535, 18446744009285038320, 18446744073709538304], [2863267840, 4294954188, 150117696964744, 3689348814741910323, 9838394858963271679, 12249790986447749120, 13871298511519137920, 14757170082408824832, 15948897016257830229, 16927600444109941482, 18229670572478745804, 18369900232523579118, 18374910780043689984, 18446742974197923840, 18446743042917400335, 18446744009285041920, 18446744073709547760], [47850746051952640, 71776995251257548, 72057589759737855, 3689348813882916864, 4919131752989213764, 12297829382461893120, 17213020425657839328, 17216886076041068544, 18085042135777344000, 18157383382357244923, 18226291996584102912, 18229630835441313960, 18229723555245850623, 18442505391958978800, 18445899635843988732, 18446650248717314730, 18446744073709551360], [187647121162240, 1083695196212432650, 6148914691236517205, 9838113388281462784, 11574426966897500160, 14699898720741263360, 14757170083281240063, 14974415777481871311, 17294086455919902720, 17339123135361843200, 18082228416801733360, 18229723554386857164, 18413117198488340616, 18432387753821601792, 18446744000695107566, 18446744073709486335], [225176545394688, 281470681795788, 71776119077928960, 5764695485306654720, 12153149033967255552, 13889312360277000192, 16204198715729174752, 17207390839068731904, 18014398513676288000, 18082139425079339520, 18374966857988876800, 18446727581035131135, 18446740762239237372, 18446743562608443272, 18446744073420992204, 18446744073692839680, 18446744073709489935], [3233857728, 864704322795998208, 8608480567731124087, 11574427654092226560, 13835269161514696704, 14738254668489084040, 17072280788506026144, 17294086455114645504, 17348130476094714048, 18086450605877885695, 18442521884633333760, 18445899635893534704, 18446649518561733120, 18446725308997431022, 18446727512315658240, 18446744072362110895, 18446744073389534444, 18446744073709355004, 18446744073709547520], [71776119061217280, 1012762419733073422, 9838263505978427528, 13527462203023373107, 14757451549668081663, 16204198711956340736, 18158513701785698304, 18445336677350178800, 18446463693966213375, 18446650249896304800, 18446744072850571263, 18446744073709529770], [16711935, 281105609588650, 9838263505978392576, 12297829382304604320, 13835058058503389184, 17197820544983690922, 18229723550950883328, 18374403900837788924, 18374967954631622655, 18441958780061024204, 18446674532832952512, 18446744073698410325], [275951648832250, 38281180957114504, 1085102528146640640, 3472328296227680304, 12288259084372672512, 12297829382473034410, 14757170078986272768, 15987028079517979989, 17361640446303928320, 18085032171453214960, 18422762114489437320, 18427603483230994363, 18432388630853976063, 18444773718807347192, 18446462602168762368, 18446740762289765628], [2852170240, 3689348814741897216, 9836011671804479616, 13527612320720337851, 14757395259826634751, 16927600443402535104, 17216945682169913568, 17361376566208102400, 17940362863843014904, 18374386239965949678, 18374686483949813760, 18432388629994982604, 18446744073709550330], [10344644715844964239, 11529390970613309440, 12249977907719438335, 14738029784001413120, 14757395258967641292, 17347865768670265344, 17940362861956597896, 18446686902527511552, 18446744073703980970], [4244438268, 70369817935872250, 868068828377776128, 11574427654092267680, 12249977906108866560, 13889101250810609664, 15987178197214944733, 17197820544402115584, 17361376566747070464, 18158790774488039424, 18373840942327987964, 18422818700683575295, 18442521884633399280, 18446518893728183091], [1085102592571146240, 6124988953138320640, 9799832791439900672, 14757320196683202560, 14757394382794312704, 17072196900484849824, 17216961135462248174, 17361658038237331455, 18374401693258284284, 18445899584354713584, 18446650249289959560, 18446744073441177600, 18446744073541121525], [4042260480, 211930866303168, 57421771435671756, 1080863910820577280, 9838254675525664896, 14411738713266636800, 17293822569102704640, 18422537230001766400, 18432388626559008768, 18446744073709551615], [2694881440, 4293984240, 720586935663331840, 6148914326164296960, 11529390967928913920, 13889313184898138112, 14757395255531667456, 14920371757307121423, 17361376567555522560, 18062524867779689130, 18226345803113352192, 18374686483698155520, 18446727515178967200, 18446744072850558156], [2863311530, 57420895262343168, 3684563667122271010, 6148909172203540560, 12249977903424471040, 14699973486391101440, 14757395258954271744, 17678305661849826645, 18085043209603383295, 18432107374920597504, 18445336677266946810, 18446462603027742720, 18446743197536223027, 18446744073418763946, 18446744073692839935], [71777149870080240, 3746770586177582079, 17294086455919964160, 17723342345328784885, 18422818335600213760], [187647121205930, 14355442858917939, 6144129543616877892, 14700030657841659903, 16203951463051821056, 17294086456188338175, 17339123139398922400, 18229670572276580352, 18374686482523750400, 18442428082547632800, 18446462603011031040, 18446738554676572400, 18446744070273577779, 18446744073355848426, 18446744073659010252], [57421771422302208, 67553994426286080, 71777214291247308, 71777218572845055, 17294086454577766400, 17361641481122672640, 18070969245931993800, 18422537225712435200, 18446612720724707464, 18446744069414584320, 18446744073696182067], [65535, 280375465082880, 723390690314813440, 1085099281151364108, 3689348814691381296, 11574251042342174720, 12321568203594465535, 14699749187159851008, 17361588494379515904, 17361641481391046655, 18229723555178806272, 18374403900804102906, 18442240474082181120, 18442521884381737200, 18446687998616521983, 18446743803126611904, 18446744072837188608, 18446744073692708606, 18446744073709529600], [263882790727680, 578721382704613384, 6148914694099828735, 9259542121117908992, 11574427653553291392, 12249966911160360960, 14754017504271532032, 14757170082220081152, 17216979900174368767, 18085043205308416000, 18229723555195321596, 18378925165700386575, 18398892594660988245, 18442505391943188480, 18442521883774602432, 18446650250148904960, 18446743854662877132, 18446744073709223930], [71777214294589440, 2459565875921944576, 12659530243968536335, 13889382724726226943, 14757395258765525184, 18206079296368868520, 18432372086636605632, 18446462594437808126, 18446687779573137408, 18446738211079191210, 18446744072277852160, 18446744073457889535, 18446744073701752712, 18446744073709538508], [4042322160, 56294136361779, 1080880403494997760, 6124895494649937920, 6149102338357723135, 13907046379030561023, 17216698429492559872, 17294086451893370880, 18389098001901761331, 18422818335611355050, 18445336634401161200, 18446612718720419976, 18446655769181925295, 18446723101384240364, 18446738554676554410, 18446744060824649724], [4210752250, 16557098929935, 264913582817280, 71777214277877760, 11565420317396476032, 12297818341543772160, 13889101254044418048, 18014673387388928000, 18158790778715962368, 18445896337359437052, 18446650615221168895, 18446725308711104238, 18446743854666219264, 18446744073703980800, 18446744073709551564], [1085102592571150095, 6148820867675914240, 9838263507982745599, 17361641477096079360, 18413248038375557256, 18432388630850568192, 18432388849893965823, 18446743708637331370, 18446744073423202986, 18446744073507435507, 18446744073703325600], [2314885530818453536, 3688504376926679856, 6148914689804861440, 9838113385990848512, 12297641734779174912, 17149969068787297792, 18216212549936934912, 18229726866615107583, 18422818335611289600, 18422818335616925695, 18432294880304474760, 18446479156084412175, 18446738554676574970, 18446744072648442048, 18446744073655876812], [3435921408, 1095216660735, 3458817291183992832, 12249977906276641280, 13889313185971830783, 14699749183737298944, 17578450068786328371, 18374686483094175744, 18429010878532731072, 18432107379212156928, 18442521883202071200, 18446725016939654826], [281251638476748, 361700864190383365, 5787213825698693120, 11574532515718823935, 12295014589755599520, 16141147358858633216, 18084767253659648000, 18229445395933298688, 18373277983784500986, 18441958926089912302, 18442521949057908735, 18446744069431296255, 18446744073703959210], [2449995581255328256, 14757382009852526592, 14771750698403954943, 17216961135446650368, 17365599787423826175, 18085043209519104000, 18374686483966590975, 18446727515751628992, 18446744052234715130, 18446744072853900543, 18446744073705422784], [280375465148160, 71777214289019050, 9838263503687778304, 11574251045037015040, 12297829381900372104, 14771750701826559231, 17216961135462187008, 17293998494989721600, 17361588498421825728, 18085043209502784000, 18374399485645093626, 18429010879589711808, 18441940234392235758, 18442240478376099840, 18446727516357980400, 18446742978240245760, 18446744072266754560], [252645135, 67555025218437360, 1080880403243335680, 9871759539315902719, 12249940522881288192, 12297828652328593920, 17216698425483984896, 17289301308300324847, 18062513142518968320, 18374403900601986798, 18374966859414896640, 18422818331321958400, 18446674533894045888, 18446740556131335372], [281474976710655, 868082074056920076, 3689292519746568192, 4919056694140731392, 12297641735340687360, 13889313181676863488, 17361641480329937088, 18229723554993205488, 18374950366740541440, 18374967950353432575, 18398892597513158485, 18432388630598185152, 18433233068665864143, 18445899635891175372, 18446687779556477952, 18446742977061235200, 18446744073659022588], [264913582878960, 71777214294589695, 3689348595698578176, 9223512776490647552, 12297818344407081120, 13527612318429688627, 16915778314696714944, 17216961135748579327, 18014673391583296000, 18422724877122972330, 18441958925804695278, 18443929280992116725], [4294901760, 225176545447116, 6148914691152302160, 12153149036796881064, 13889242541288620160, 17197782431443897344, 17216961134889585868, 18085048728552144895, 18374686479671623680, 18446639210482933920, 18446744009284059120, 18446744073456844800, 18446744073620093610], [4008636142, 4557430888798830399, 14757451553104003071, 15987178194924295509, 17149969064794259456, 17578661996418773811, 17723165736273532245, 18446650250148948650, 18446744072109465760, 18446744073136889309, 18446744073708568560], [4278190080, 224300372118528, 47851476185251840, 5787213827046133840, 9259400836029612032, 12105860519143974912, 14753792382700879872, 17050888365133589664, 17216961135226446048, 18084767257870336000, 18446740762289762544, 18446743343565111125, 18446744072277895850, 18446744073625334000, 18446744073709550844], [2290649224, 281470681743360, 1085097073538173450, 3689573991287357439, 9799982322739576832, 11529215048752824320, 12249977905706207232, 12288259087233755784, 12614493563184459535, 14757170082422194176, 17294033679361818624, 17361553172568473600, 17361640450346250240, 18082228415443806720, 18229723553780508840, 18446462603027808255, 18446725308997413546, 18446742978492825600, 18446744073709547246], [1431655765, 6124988951712235520, 12288071586141437952, 12659530246663417775, 14757394379358339072, 17072280789786094828, 17216961131453612032, 18085043208171727530, 18445899635894321148, 18446726485818470400, 18446733035643598325, 18446742977633897472, 18446743708637331200, 18446744073708564720], [93823560602965, 3689292520605548544, 13889313184910721216, 14699973487330639872, 18216212550151634124, 18229723555195256832, 18302063728033398269, 18441958926087684044, 18446744072283466495, 18446744073708568320], [186916976765440, 11574392332281217152, 12294826985584066560, 14757320200119158920, 17216923604892647424, 17361641481138339840, 18442465603381939392, 18446518897164104499, 18446720893771049706, 18446744069414649855, 18446744073423211724, 18446744073706209024], [4291624908, 1085086035219578880, 14468034564246732800, 17207390840222969548, 17361641479790960800, 18085043208677017800, 18374966859414961920, 18428941610357145792, 18446479160126672655, 18446727516610560000, 18446744073625316010], [176609055252640, 281406257299440, 47851476196393130, 17216886076613765802, 17361376567539793920, 17578661999652631539, 18420003542893920160, 18432388629420092040, 18437173778470272989, 18446462598732840960, 18446650250148970495, 18446743708637309610], [4294963440, 868082073854803968, 1085102592520621068, 3689348814455579170, 12297641736783527935, 14757395258967588864, 18374950362462289920, 18379189048491114255, 18422817604040785920, 18442521884617670400, 18446669014861069243, 18446687779573202943, 18446736347063384312, 18446743854666206412, 18446744072277917695, 18446744073456906480], [4294967040, 71776849222369450, 3674993371882992384, 6147507294877799760, 13889313184910671872, 18084988019189401800, 18422801799987261600, 18424225731970072495, 18441395967546425324, 18445336677345591210, 18446463698244403455, 18446687778714209484, 18446744073625336570], [3617008641903833650, 4919131751843889152, 5787125522518507520, 6148914690950186052, 11601168184907899135, 12250072459981684735, 18085043209350738160, 18229722472863562752, 18422817605466914560, 18422818335359037600, 18446462601596108800, 18446726485550100480, 18446740710750158064, 18446743854666219468, 18446744073693822735], [4278255360, 281470681805040, 1085102592570167040, 2459528347070365696, 9259542123273814144, 12297923203170369535, 14754017507706719424, 18085043209519168250, 18216198479838769152, 18419899089289257120, 18446743708631760810, 18446744073709499187], [281470681808640, 66992066674950382, 6076574518398440532, 6196766167432910335, 12249790989299875840, 17940239237504338056, 18374910784321932288, 18446650245854003200, 18446725162968542924, 18446742978492890880, 18446744072850505728], [4294945450, 12297641732488560640, 12297829383904690175, 14757170081276887040, 18084954904823070720, 18374873396648345600, 18422818334185269930, 18446687775278235648], [54044020174749888, 1084258154755919628, 1085102596613472255, 3689348814738567936, 9838262921862875136, 12297923206033637375, 12948890938015724467, 14699973487531917312, 14738254665057566720, 17338858569413427200, 17348130472055537664, 17361641481138401520, 18374966859163299840, 18379189044464520975, 18422818334753475720, 18441958634032136106, 18443366322448629747, 18446742978476179200, 18446744073709535424], [262705969688302, 3674937296789962752, 12321755117719060735, 13835269164735971328, 14974203846615568143, 18229710308707663872, 18374966859431673855, 18441958926085455786, 18445336333753450410, 18446650250132236800, 18446687778141538440, 18446727516610621680, 18446744073708437486], [281470681787050, 23925738098196565, 3472275313511104512, 9838263505969514496, 12297641735351828480, 14699973488404332543, 15408456814510331349, 17207315197258934784, 17365863670214553855, 18374873400926579200, 18413248040372076424, 18445331179792694010, 18446687779573189836, 18446744069667229455, 18446744073709551530], [4289396650, 11574427655692353535, 12297791850185490432, 14757382013288497344, 17908837185407744136, 18398705680536393045, 18420003541300060320, 18442521884634382335, 18446725308997422284], [278159262022908, 217020518514230019, 3472328295419215872, 4629771061636907072, 11574427654081781760, 12297829379609722880, 14467813806296268800, 14757395257822316680, 17524617979477881651, 18446556423725077845, 18446686903399861248, 18446742969902956286, 18446744073709521032], [4026593280, 71777214293606640, 1085102592318504960, 6148820866244280320, 12297791853048793224, 14771526401454440703, 16927554084232937664, 17149707385019826176, 17294104043811045375, 18445336677350834170, 18446744073709486080], [4294967295, 1085102592486935050, 3689330050029789730, 9838263505843683456, 17216961134316923562, 18062524867600773120, 18084954904991541930, 18374966855136706560, 18446730828030407667, 18446743665687658400, 18446744073423220462, 18446744073456910335], [3435973836, 723401728212336640, 12297829382472990720, 12659353637608165135, 14699973484109365248, 17216960113260031488, 17293822573129236480, 17361376567808229375, 18085032170105733120, 18226345803934399728, 18374966858559310848, 18432388630850633676, 18442520853589524480, 18446556426588345685, 18446691090992975823, 18446727516593909760, 18446738511726902000, 18446740762289753292, 18446744072564227003, 18446744073591650552, 18446744073692774400], [70932776479359228, 723401728380766730, 1152657617789587455, 6148895926524396612, 11574427651397386240, 13889313183832768640, 14699973487531969536, 17365863666187960575, 18374403900871474942, 18442521880339415040, 18446462602775101440, 18446649520004508160, 18446744071705233544], [281470681808895, 3689345503322124336, 6148914691236495360, 9799982325021313024, 12295014586892943360, 12297641735183400960, 14974415774248013583, 17216923606038006988, 17361553176610775200, 18229445391688925184, 18230567993010552063, 18432387754677305088, 18446687779320545472, 18446742978492891135, 18446744070846240085, 18446744072901087183, 18446744073624681200], [858993459, 1085367506154029055, 3674993371027341312, 3689348818177884159, 4899991162510656512, 12152963597288865792, 17361658034195070975, 18389322298851275571, 18432332555744182272, 18446639212082995360, 18446706544285310429, 18446744009285042160, 18446744073659019504, 18446744073706196172]]

def A : List ℕ := [262706222329839, 262709392240366, 262710247878382, 262710247882734, 262710263611390, 280371119586556, 281474117729532, 281474656693484, 281474926181628, 281474976709884, 864953834626150126, 868350299059584252, 1013027333282266364, 1081126616790265582, 1081127716301893614, 1085349845247520750, 1085367506103495916, 1085367506103500028, 1085367506154028284, 14700029554035064060, 14700030657841655020, 14700030657841659132, 17050909663876410604, 17197838497365425404, 18226349166893792508, 18302909256736767228, 18370463251163053308, 18374403900821273852, 18374967954312850668, 18374967954581290236, 18442521948738088172, 18442521949007576316, 18446744072837201148, 18446744073374067948, 18446744073642507516, 18446744073658236156]

def B : List ℕ := [576723460621922028, 576723458474962668, 262708319022828, 280300504542956, 576741050660482796, 9223652335211835116, 280298357583596, 9800095497477221612, 576741052841520364, 576741052807965934]

def A2 : List ℕ := [201326592, 201328640, 201329664, 201378816, 13194340862976, 262705969687788]

def B2 : List ℕ := [262706036796620, 262697446862060, 262706036796644, 262706036796648, 121968548441324, 121960025615552]

def CT : List (ℕ × ℕ × List (List ℕ)) := [(4294967295, 1, [[18446744069414584320]]), (262705969687788, 3, [[262705969688302, 18374403900837788924], [262705969688302, 18446744073389534444], [262705969688302, 18446744073659022588], [262705969688302, 18446744073709550844]]), (14699973487531969536, 1, [[14757395258967641292, 18374966859414961920]]), (1085102592571150095, 1, [[17361641481138401520]]), (262705969688302, 2, [[281470681808895, 17216961135462248174]]), (18446744073456906480, 1, [[17361641481138401520, 18446744069414584320]]), (252645135, 2, [[18446744073456906480], [4294967295, 1085102592571150095]]), (864704322795998208, 2, [[1085102592571150095, 14699973487531969536]]), (281470681808895, 1, [[18446462603027742720]]), (3422604288, 2, [[4294967295, 14699973487531969536]]), (18229723555195321596, 1, [[14757395258967641292, 17361641481138401520]]), (18446744072850558156, 1, [[14757395258967641292, 18446744069414584320]]), (17216961135462248174, 1, [[12297829382473034410, 14757395258967641292]]), (262706222329839, 3, [[252645135, 262705969688302]]), (864953834626150126, 3, [[262705969688302, 864704322795998208]]), (18374686483949813760, 1, [[18374966859414961920, 18446462603027742720]]), (18446744073692839680, 1, [[18374966859414961920, 18446744069414584320]]), (18442521884633399280, 1, [[17361641481138401520, 18374966859414961920]]), (1081126616790265582, 3, [[262705969688302, 1080863910820577280]]), (18446462598732840960, 1, [[18446462603027742720, 18446744069414584320]]), (14757170082422194176, 1, [[14757395258967641292, 18446462603027742720]]), (281474976710655, 2, [[18446462598732840960], [4294967295, 281470681808895]]), (4244438268, 2, [[4294967295, 18229723555195321596]]), (4278190080, 2, [[4294967295, 18374686483949813760]]), (18374403900837788924, 2, [[12297829379609722880, 18229723555195321596]]), (281470681805040, 2, [[281470681808895, 18446744073456906480]]), (3435973836, 2, [[4294967295, 14757395258967641292], [4294967295, 18446744072850558156]]), (262709392240366, 3, [[3422604288, 262705969688302]]), (4278255360, 2, [[4294967295, 18374966859414961920], [4294967295, 18446744073692839680]]), (4293984240, 2, [[4294967295, 18442521884633399280]]), (12297829379609722880, 1, [[12297829382473034410, 18446744069414584320]]), (18446687779573189836, 1, [[14757395258967641292, 18446462603027742720]]), (868068828377776128, 2, [[1085102592571150095, 14757170082422194176]]), (1080863910820577280, 2, [[1085102592571150095, 18374686483949813760]]), (1080880403494997760, 2, [[1085102592571150095, 18374966859414961920], [1085102592571150095, 18442521884633399280]]), (1085102592570167040, 2, [[1085102592571150095, 18446744073692839680]]), (868082074056920076, 2, [[1085102592571150095, 14757395258967641292], [1085102592571150095, 18229723555195321596]]), (1085102592520621068, 2, [[1085102592571150095, 18446744072850558156]]), (262710247878382, 3, [[4278190080, 262705969688302]]), (280371119586556, 3, [[281474976710655, 18374403900837788924]]), (18446744073389534444, 2, [[11574427654092267680, 18446744072850558156]]), (18446744073659022588, 2, [[14757395258967641292, 18446744073456906480], [17361641481138401520, 18446744072850558156], [18229723555195321596, 18446744069414584320], [18229723555195321596, 18446744072850558156], [18229723555195321596, 18446744073456906480], [18446744072850558156, 18446744073456906480]]), (18446727516610621680, 1, [[17361641481138401520, 18446462603027742720]]), (3435921408, 2, [[4294967295, 14757170082422194176]]), (18446744073709551615, 1, [[], [0]]), (11574427654092267680, 1, [[12297829382473034410, 17361641481138401520]]), (281470681795788, 2, [[281470681808895, 18446744072850558156]]), (18446744073709486080, 1, [[18446462603027742720, 18446744069414584320]]), (18422818335611355050, 1, [[12297829382473034410, 18374966859414961920]]), (18432388630850633676, 1, [[14757395258967641292, 18374966859414961920]]), (18446742978492890880, 1, [[18374966859414961920, 18446462603027742720]]), (281474117729532, 3, [[3435973836, 281470681805040]]), (281474656693484, 3, [[281474976710655, 18446744073389534444]]), (281474926181628, 3, [[281474976710655, 18446744073659022588], [4244438268, 281470681743360], [4244438268, 281470681795788], [4244438268, 281470681805040]]), (281470681743360, 2, [[281470681808895, 18446744069414584320], [281470681808895, 18446744073709486080]]), (18446744073709550844, 2, [[18229723555195321596, 18446744073709486080], [18446687779573189836, 18446744073456906480], [18446727516610621680, 18446744072850558156]]), (4294954188, 2, [[4294967295, 18446687779573189836]]), (4294963440, 2, [[4294967295, 18446727516610621680]]), (14699749187159851008, 2, [[14699973487531969536, 14757170082422194176], [14699973487531969536, 18374686483949813760], [14699973487531969536, 18446462603027742720], [14757170082422194176, 18374686483949813760], [14757170082422194176, 18374966859414961920], [14757395258967641292, 18374686483949813760]]), (14699960293392433152, 2, [[14699973487531969536, 18446727516610621680]]), (14699973487531917312, 2, [[14699973487531969536, 18446744073709486080]]), (14753792382700879872, 2, [[14757170082422194176, 18442521884633399280]]), (14757170082408824832, 2, [[14757170082422194176, 18446744073692839680]]), (18158513701785698304, 2, [[18229723555195321596, 18374686483949813760]]), (18374686483094175744, 2, [[18374686483949813760, 18446744072850558156]]), (14699898720741263360, 2, [[14699973487531969536, 18446650250148948650]]), (18446650250148948650, 1, [[12297829382473034410, 18446462603027742720]]), (14699973487531969536, 2, [[14699973487531969536], [14699973487531969536, 14757395258967641292], [14699973487531969536, 17216961135462248174], [14699973487531969536, 18229723555195321596], [14699973487531969536, 18374966859414961920], [14699973487531969536, 18422818335611355050], [14699973487531969536, 18432388630850633676], [14699973487531969536, 18442521884633399280], [14699973487531969536, 18446687779573189836], [14699973487531969536, 18446742978492890880], [14699973487531969536, 18446744072850558156], [14699973487531969536, 18446744073692839680], [14699973487531969536, 18446744073709551615], [14757395258967641292, 18374966859414961920], [0, 14699973487531969536]]), (14754017507706719424, 2, [[14757395258967641292, 18442521884633399280], [13889313184910721216, 14699973487531969536]]), (13889313184910721216, 1, [[14757395258967641292, 17361641481138401520]]), (14757395258954271744, 2, [[14757395258967641292, 18446744073692839680], [14699973487531969536, 14757395255531667456]]), (14757395255531667456, 1, [[14757395258967641292, 18446744069414584320]]), (17050888365133589664, 2, [[11574427654092267680, 14699973487531969536]]), (17197820544402115584, 2, [[12297829379609722880, 14699973487531969536]]), (18158790778715962368, 2, [[18229723555195321596, 18374966859414961920], [14699973487531969536, 17294086455919964160]]), (17294086455919964160, 1, [[17361641481138401520, 18374966859414961920]]), (18226291996584102912, 2, [[14699973487531969536, 17361376567555522560]]), (17361376567555522560, 1, [[17361641481138401520, 18446462603027742720]]), (18226345803113352192, 2, [[14699973487531969536, 17361641477096079360]]), (18226345803934399728, 2, [[18229723555195321596, 18442521884633399280], [14699973487531969536, 17361641481138401520]]), (18229723555178806272, 2, [[18229723555195321596, 18446744073692839680]]), (18374966858559310848, 2, [[18374966859414961920, 18446744072850558156], [14699973487531969536, 18374966855136706560]]), (18374966855136706560, 1, [[18374966859414961920, 18446744069414584320]]), (18442521883774602432, 2, [[18442521884633399280, 18446744072850558156]]), (18446686902527511552, 2, [[14699973487531969536, 18446462598732840960]]), (18446744072837188608, 2, [[18446744072850558156, 18446744073692839680], [14699973487531969536, 18446744069414584320]]), (18446744073658236144, 2, [[14699973487531969536, 18446744073456906480]]), (262706171014380, 4, [[262706222329839, 14700029554035064060], [262706222329839, 14700030657841655020], [262706222329839, 14700030657841659132], [262706222329839, 17050909663876410604], [262706222329839, 17197838497365425404], [262706222329839, 18226349166893792508], [262706222329839, 18302909256736767228], [262706222329839, 18370463251163053308], [262706222329839, 18374403900821273852], [262706222329839, 18374967954312850668], [262706222329839, 18374967954581290236], [262706222329839, 18442521948738088172], [262706222329839, 18442521949007576316], [262706222329839, 18446744072837201148], [262706222329839, 18446744073374067948], [262706222329839, 18446744073642507516], [262706222329839, 18446744073658236156], [262709392240366, 868350299059584252], [262709392240366, 1013027333282266364], [262709392240366, 1085367506103495916], [262709392240366, 1085367506103500028], [262709392240366, 1085367506154028284], [262710247878382, 868350299059584252], [262710247878382, 1013027333282266364], [262710247878382, 1085367506103495916], [262710247878382, 1085367506103500028], [262710247882734, 1085367506103495916], [262710263611390, 1085367506103495916], [280371119586556, 864953834626150126], [280371119586556, 1081126616790265582], [280371119586556, 1081127716301893614], [280371119586556, 1085349845247520750], [281474117729532, 864953834626150126], [281474117729532, 1081126616790265582], [281474656693484, 864953834626150126], [281474656693484, 1081126616790265582], [281474926181628, 864953834626150126], [281474926181628, 1081126616790265582], [281474976709884, 864953834626150126], [201326592, 262705969687788], [201328640, 262705969687788], [201329664, 262705969687788], [201378816, 262705969687788], [13194340862976, 262705969687788]]), (14700029554035064060, 3, [[14700030657841659903, 18374403900837788924]]), (14700030657841655020, 3, [[14700030657841659903, 18446744073389534444]]), (14700030657841659132, 3, [[14700030657841659903, 18446744073659022588], [14700030657841659903, 18446744073709550844]]), (17050909663876410604, 3, [[281470681795788, 17050888365133589664]]), (17197838497365425404, 3, [[278159262022908, 17197820544402115584]]), (18226349166893792508, 3, [[281470681795788, 18226345803934399728]]), (18302909256736767228, 3, [[18374403900837788924, 18374967954631622655]]), (18370463251163053308, 3, [[18374403900837788924, 18442521949057908735]]), (18374403900821273852, 3, [[18374403900837788924, 18446744073692839935]]), (18374967954312850668, 3, [[18374967954631622655, 18446744073389534444]]), (18374967954581290236, 3, [[18374967954631622655, 18446744073659022588]]), (18442521948738088172, 3, [[18442521949057908735, 18446744073389534444]]), (18442521949007576316, 3, [[18442521949057908735, 18446744073659022588]]), (18446744072837201148, 3, [[278159262022908, 18446744072837188608]]), (18446744073374067948, 3, [[18446744073389534444, 18446744073692839935]]), (18446744073642507516, 3, [[18446744073659022588, 18446744073692839935]]), (18446744073658236156, 3, [[225176545447116, 18446744073658236144], [278159262022908, 18446744073658236144], [281470681795788, 18446744073658236144]]), (262710247882734, 3, [[4278255360, 262705969688302]]), (1085367506103495916, 3, [[1085367506154029055, 18446744073389534444]]), (262710263611390, 3, [[4293984240, 262705969688302]]), (1081127716301893614, 3, [[262705969688302, 1080880403494997760]]), (1085349845247520750, 3, [[262705969688302, 1085102592570167040]]), (281474976709884, 3, [[281474976710655, 18446744073709550844], [4294954188, 281470681805040], [4294963440, 281470681795788]]), (201326592, 3, [[252645135, 14699749187159851008], [252645135, 14699960293392433152], [252645135, 14699973487531917312], [252645135, 14753792382700879872], [252645135, 14757170082408824832], [252645135, 18158513701785698304], [252645135, 18374686483094175744], [3422604288, 868068828377776128], [3422604288, 1080863910820577280], [3422604288, 1085086035472220160], [3422604288, 1085102592571146240], [3435921408, 864704322795998208], [3435921408, 1080863910820577280], [3435921408, 1080880403494997760], [3435921408, 1085102592570167040], [3435973836, 1080863910820577280], [4244438268, 1080863910820577280], [4278190080, 864704322795998208], [4278190080, 868068828377776128], [4278190080, 868082074056920076], [4278190080, 1085102592520621068], [4278255360, 868068828377776128], [4293984240, 868068828377776128], [4294901760, 864704322795998208], [4294963440, 864704322795998208]]), (1085086035472220160, 2, [[1085102592571150095, 18446462603027742720], [1085102592571150095, 18446727516610621680]]), (1085102592571146240, 2, [[1085102592571150095, 18446744073709486080]]), (4294901760, 2, [[4294967295, 18446462603027742720], [4294967295, 18446744073709486080]]), (201328640, 3, [[252645135, 14699898720741263360], [3422604288, 1085097073538173450], [4294945450, 864704322795998208]]), (1085097073538173450, 2, [[1085102592571150095, 18446650250148948650]]), (4294945450, 2, [[4294967295, 18446650250148948650]]), (201329664, 3, [[252645135, 3422604288], [252645135, 864704322795998208], [252645135, 14699973487531969536], [252645135, 14754017507706719424], [252645135, 14757395258954271744], [252645135, 17050888365133589664], [252645135, 17197820544402115584], [252645135, 18158790778715962368], [252645135, 18226291996584102912], [252645135, 18226345803113352192], [252645135, 18226345803934399728], [252645135, 18229723555178806272], [252645135, 18374966858559310848], [252645135, 18442521883774602432], [252645135, 18446686902527511552], [252645135, 18446744072837188608], [252645135, 18446744073658236144], [3422604288, 864704322795998208], [3422604288, 868082074056920076], [3422604288, 1012762419733073422], [3422604288, 1080880403494997760], [3422604288, 1083695196212432650], [3422604288, 1084258154755919628], [3422604288, 1085099281151364108], [3422604288, 1085102528146640640], [3422604288, 1085102592520621068], [3422604288, 1085102592570167040], [3422604288, 1085102592571150095], [3422604288, 1152657617789587455], [3422604288, 4557430888798830399], [3422604288, 12659530243968536335], [3422604288, 14974415774248013583], [3422604288, 18379189044464520975], [3422604288, 18446479156084412175], [3422604288, 18446744069667229455], [3435973836, 864704322795998208], [3435973836, 1080880403494997760], [3435973836, 1085102592570167040], [4008636142, 864704322795998208], [4244438268, 864704322795998208], [4244438268, 1080880403494997760], [4244438268, 1085102592570167040], [4278255360, 864704322795998208], [4278255360, 868082074056920076], [4278255360, 1085102592520621068], [4289396650, 864704322795998208], [4291624908, 864704322795998208], [4293984240, 864704322795998208], [4293984240, 868082074056920076], [4293984240, 1085102592520621068], [4294954188, 864704322795998208], [4294967040, 864704322795998208], [4294967295, 864704322795998208], [71777218572845055, 864704322795998208], [864704322795998208, 3689348818177884159], [864704322795998208, 11574427655692353535], [864704322795998208, 13889313185971830783], [864704322795998208, 17294086456188338175], [864704322795998208, 17361376567808229375], [864704322795998208, 17361641481391046655]]), (17361641477096079360, 1, [[17361641481138401520, 18446744069414584320]]), (1012762419733073422, 2, [[1085102592571150095, 17216961135462248174]]), (1083695196212432650, 2, [[1085102592571150095, 18422818335611355050]]), (1084258154755919628, 2, [[1085102592571150095, 18432388630850633676]]), (1085099281151364108, 2, [[1085102592571150095, 18446687779573189836]]), (1085102528146640640, 2, [[1085102592571150095, 18446742978492890880]]), (1085102592571150095, 2, [[1085102592571150095], [17361641481138401520], [1085102592571150095, 18446744073709551615], [0, 1085102592571150095]]), (1152657617789587455, 2, [[17294086455919964160], [71777214294589695, 1085102592571150095]]), (4557430888798830399, 2, [[13889313184910721216], [1085102592571150095, 3689348814741910323]]), (12659530243968536335, 2, [[1085102592571150095, 12297829379609722880]]), (14974415774248013583, 2, [[1085102592571150095, 14757395255531667456]]), (18379189044464520975, 2, [[1085102592571150095, 18374966855136706560]]), (18446479156084412175, 2, [[1085102592571150095, 18446462598732840960]]), (18446744069667229455, 2, [[1085102592571150095, 17361641477096079360], [1085102592571150095, 18446744069414584320]]), (4008636142, 2, [[4294967295, 17216961135462248174]]), (4289396650, 2, [[4294967295, 18422818335611355050]]), (4291624908, 2, [[4294967295, 18432388630850633676]]), (4294967040, 2, [[4294967295, 18446742978492890880]]), (4294967295, 2, [[4294967295], [18446744069414584320], [4294967295, 18446744073709551615], [0, 4294967295]]), (71777218572845055, 2, [[18374966855136706560], [4294967295, 71777214294589695]]), (71777214294589695, 1, [[18374966859414961920]]), (3689348818177884159, 2, [[14757395255531667456], [4294967295, 3689348814741910323]]), (11574427655692353535, 2, [[4294967295, 11574427654092267680]]), (13889313185971830783, 2, [[4294967295, 13889313184910721216]]), (17294086456188338175, 2, [[4294967295, 17294086455919964160]]), (17361376567808229375, 2, [[4294967295, 17361376567555522560]]), (17361641481391046655, 2, [[4294967295, 17361641477096079360], [4294967295, 17361641481138401520]]), (201378816, 3, [[3422604288, 1085367506154029055]]), (1085367506154029055, 2, [[17361376567555522560], [281470681808895, 1085102592571150095]]), (13194340862976, 3, [[281474976710655, 864704322795998208]])]

set_option maxRecDepth 100000 in
theorem c1 : allLvl L0 (memB L1) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2 : allLvl L1 (memH LB) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3 : chkScan (flatB LB) 262706171014380 A B A2 B2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4 : certOK L1 (flatB LB) 262706171014380 A B A2 B2 CT = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5 : srch 9 CT 17 [(262706171014380, 4)] [262706171014380] [] = true := by decide +kernel

theorem c6 : memB L0 262706171014380 = false := by decide +kernel

end PEqualNP.Outside.L_meta_135919

theorem PEqualNP.Outside.L_meta_135919 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 8 ∧ C.depth 6 ≤ 4 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (262706171014380 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) :=
  PEqualNP.Outside.L_meta_135919.main 8 9 262706171014380 17 rfl (by decide +kernel)
    PEqualNP.Outside.L_meta_135919.L1 PEqualNP.Outside.L_meta_135919.LB PEqualNP.Outside.L_meta_135919.A PEqualNP.Outside.L_meta_135919.B
    PEqualNP.Outside.L_meta_135919.A2 PEqualNP.Outside.L_meta_135919.B2 PEqualNP.Outside.L_meta_135919.CT
    PEqualNP.Outside.L_meta_135919.c1 PEqualNP.Outside.L_meta_135919.c2 PEqualNP.Outside.L_meta_135919.c3
    PEqualNP.Outside.L_meta_135919.c4 PEqualNP.Outside.L_meta_135919.c5 PEqualNP.Outside.L_meta_135919.c6
