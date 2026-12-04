import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_303

open PEqualNP.CircuitLowerBounds

def cnt (cuts : List Nat) (k : Nat) : Nat := ((List.range k).filter (fun j => decide (j ∉ cuts))).length

def cntc (cuts : List Nat) (k : Nat) : Nat := ((List.range k).filter (fun j => decide (j ∈ cuts))).length

theorem cnt_succ (cuts : List Nat) (k : Nat) : cnt cuts (k + 1) = cnt cuts k + if k ∈ cuts then 0 else 1 := by
  unfold cnt
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : k ∈ cuts <;> simp [h]

theorem cntc_succ (cuts : List Nat) (k : Nat) : cntc cuts (k + 1) = cntc cuts k + if k ∈ cuts then 1 else 0 := by
  unfold cntc
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : k ∈ cuts <;> simp [h]

theorem cnt_zero (cuts : List Nat) : cnt cuts 0 = 0 := by
  simp [cnt]

theorem cnt_add (cuts : List Nat) : ∀ k : Nat, cnt cuts k + cntc cuts k = k := by
  intro k
  induction k with
  | zero => simp [cnt, cntc]
  | succ k ih =>
    rw [cnt_succ, cntc_succ]
    by_cases h : k ∈ cuts <;> simp [h] <;> omega

theorem cntc_eq (cuts : List Nat) (m : Nat) (hnd : cuts.Nodup) (hlt : ∀ j ∈ cuts, j < m) :
    cntc cuts m = cuts.length := by
  unfold cntc
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup (List.Nodup.filter _ List.nodup_range) hnd]
  intro a
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨hlt a h, h⟩

theorem cnt_mono (cuts : List Nat) {a b : Nat} (h : a ≤ b) : cnt cuts a ≤ cnt cuts b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact le_refl _
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h1 | h1
    · have := ih (by omega)
      rw [cnt_succ]
      omega
    · have : a = b + 1 := by omega
      subst this
      exact le_refl _

def rw' (n : Nat) (cuts : List Nat) (pattern : Nat → Bool) (i : Nat) : Nat :=
  if i < n then i else if i - n ∈ cuts then (if pattern (i - n) then n else n + 1) else n + 2 + cnt cuts (i - n)

theorem rw'_lt (n : Nat) (cuts : List Nat) (pattern : Nat → Bool) (k i : Nat) (hi : i < n + k) :
    rw' n cuts pattern i < n + 2 + cnt cuts k := by
  unfold rw'
  split_ifs with h1 h2 h3
  · omega
  · omega
  · omega
  · have e := cnt_succ cuts (i - n)
    simp only [h2, ↓reduceIte] at e
    have := cnt_mono cuts (show i - n + 1 ≤ k by omega)
    omega

def ng (n : Nat) (cuts : List Nat) (pattern : Nat → Bool) (k : Nat) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (fun j => if j < n + k then rw' n cuts pattern j else n + 1)⟩

def build (n : Nat) (cuts : List Nat) (pattern : Nat → Bool) : Nat → List Gate → List Gate
  | _, [] => []
  | k, g :: gs => (if k ∈ cuts then [] else [ng n cuts pattern k g]) ++ build n cuts pattern (k + 1) gs

theorem build_length (n : Nat) (cuts : List Nat) (pattern : Nat → Bool) :
    ∀ (gs : List Gate) (k : Nat), (build n cuts pattern k gs).length + cnt cuts k = cnt cuts (k + gs.length) := by
  intro gs
  induction gs with
  | nil => intro k; simp [build]
  | cons g gs ih =>
    intro k
    have h := ih (k + 1)
    have e := cnt_succ cuts k
    have e2 : k + (g :: gs).length = k + 1 + gs.length := by simp; omega
    rw [e2]
    simp only [build, List.length_append]
    by_cases hc : k ∈ cuts <;> simp [hc] at e ⊢ <;> omega

theorem build_mono (n : Nat) (cuts : List Nat) (pattern : Nat → Bool) :
    ∀ (gs : List Gate) (k : Nat), (∀ (j : Nat) (h : j < gs.length), (k + j ∈ cuts ↔ gs[j].op = GateOp.not)) →
      (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      ∀ g' ∈ build n cuts pattern k gs, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2 := by
  intro gs
  induction gs with
  | nil => intro k _ _ g' hg'; simp [build] at hg'
  | cons g gs ih =>
    intro k hcut hfan g' hg'
    simp only [build, List.mem_append] at hg'
    rcases hg' with h | h
    · by_cases hc : k ∈ cuts
      · simp [hc] at h
      · simp only [hc, ↓reduceIte, List.mem_singleton] at h
        subst h
        have hg := hfan g List.mem_cons_self
        have hnot : g.op ≠ GateOp.not := by
          intro e
          apply hc
          have := (hcut 0 (by simp)).mpr (by simpa using e)
          simpa using this
        refine ⟨?_, ?_⟩
        · have hop := hg.1
          simp only [ng]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
          rcases hop with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h hnot
        · simp only [ng, List.length_map]
          exact hg.2
    · refine ih (k + 1) ?_ (fun g hg => hfan g (List.mem_cons_of_mem _ hg)) g' h
      intro j hj
      have e : k + 1 + j = k + (j + 1) := by omega
      rw [e]
      have := hcut (j + 1) (by simp; omega)
      simpa using this

def stepc (n : Nat) (cuts : List Nat) (pattern : Nat → Bool) (w : List Bool) (g : Gate) : List Bool :=
  w ++ [if w.length - n ∈ cuts then pattern (w.length - n) else g.op.eval (g.inputs.map (fun j => w.getD j false))]

def stepd (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

theorem inv (n : Nat) (cuts : List Nat) (pattern : Nat → Bool) :
    ∀ (gs : List Gate) (k : Nat) (V W : List Bool),
      V.length = n + k → W.length = n + 2 + cnt cuts k → W.getD n false = true → W.getD (n + 1) false = false →
      (∀ i < n + k, W.getD (rw' n cuts pattern i) false = V.getD i false) →
      (gs.foldl (stepc n cuts pattern) V).length = n + k + gs.length ∧
      ((build n cuts pattern k gs).foldl stepd W).length = n + 2 + cnt cuts (k + gs.length) ∧
      ((build n cuts pattern k gs).foldl stepd W).getD n false = true ∧
      ((build n cuts pattern k gs).foldl stepd W).getD (n + 1) false = false ∧
      ∀ i < n + k + gs.length,
        ((build n cuts pattern k gs).foldl stepd W).getD (rw' n cuts pattern i) false = (gs.foldl (stepc n cuts pattern) V).getD i false := by
  intro gs
  induction gs with
  | nil =>
    intro k V W hV hW h1 h2 hinv
    simp only [build, List.foldl_nil, List.length_nil, Nat.add_zero]
    exact ⟨hV, hW, h1, h2, hinv⟩
  | cons g gs ih =>
    intro k V W hV hW h1 h2 hinv
    have hk : V.length - n = k := by omega
    have e2 : k + (g :: gs).length = k + 1 + gs.length := by simp; omega
    have e3 : n + k + (g :: gs).length = n + (k + 1) + gs.length := by simp; omega
    rw [e2, e3]
    simp only [build, List.foldl_append, List.foldl_cons]
    by_cases hc : k ∈ cuts
    · have eV : stepc n cuts pattern V g = V ++ [pattern k] := by
        unfold stepc
        simp only [hk, hc, ↓reduceIte]
      simp only [hc, ↓reduceIte, List.foldl_nil]
      rw [eV]
      apply ih (k + 1) (V ++ [pattern k]) W (by simp; omega) (by rw [cnt_succ]; simp [hc]; omega) h1 h2
      intro i hi
      by_cases hlt : i < n + k
      · rw [List.getD_append _ _ _ _ (by omega)]
        exact hinv i hlt
      · have hi' : i = n + k := by omega
        subst hi'
        have er : rw' n cuts pattern (n + k) = if pattern k then n else n + 1 := by
          unfold rw'
          simp [hc]
        rw [er, List.getD_append_right _ _ _ _ (by omega)]
        have e4 : n + k - V.length = 0 := by omega
        rw [e4]
        cases hp : pattern k
        · simpa using h2
        · simpa using h1
    · set val := g.op.eval (g.inputs.map (fun j => V.getD j false)) with hval
      have eV : stepc n cuts pattern V g = V ++ [val] := by
        unfold stepc
        simp only [hk, hc, ↓reduceIte, hval]
      have hmap : (ng n cuts pattern k g).inputs.map (fun i => W.getD i false) = g.inputs.map (fun j => V.getD j false) := by
        unfold ng
        rw [List.map_map]
        apply List.map_congr_left
        intro j _
        simp only [Function.comp]
        split_ifs with hj
        · exact hinv j hj
        · rw [h2]
          exact (List.getD_eq_default V false (by omega)).symm
      have eW : stepd W (ng n cuts pattern k g) = W ++ [val] := by
        unfold stepd
        rw [hmap]
        rfl
      simp only [hc, ↓reduceIte, List.foldl_cons, List.foldl_nil]
      rw [eV, eW]
      have hWl : W.length = n + 2 + cnt cuts k := hW
      apply ih (k + 1) (V ++ [val]) (W ++ [val]) (by simp; omega) (by rw [cnt_succ]; simp [hc]; omega)
        (by rw [List.getD_append _ _ _ _ (by omega)]; exact h1) (by rw [List.getD_append _ _ _ _ (by omega)]; exact h2)
      intro i hi
      by_cases hlt : i < n + k
      · rw [List.getD_append _ _ _ _ (by have := rw'_lt n cuts pattern k i hlt; omega), List.getD_append _ _ _ _ (by omega)]
        exact hinv i hlt
      · have hi' : i = n + k := by omega
        subst hi'
        have er : rw' n cuts pattern (n + k) = W.length := by
          unfold rw'
          simp [hc, hWl]
        rw [er, List.getD_append_right _ _ _ _ (le_refl _), List.getD_append_right _ _ _ _ (by omega)]
        have e4 : n + k - V.length = 0 := by omega
        rw [e4, Nat.sub_self]

end PEqualNP.Outside.L_clb_303

open PEqualNP.Outside.L_clb_303 PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_clb_303 :
    ∀ (n : Nat) (c : PEqualNP.CircuitLowerBounds.Circuit) (cuts : List Nat),
      PEqualNP.MetaComplexity.FanInTwo c →
      List.Pairwise (fun a b : Nat => a < b) cuts →
      (∀ i : Nat, i ∈ cuts ↔ ∃ g : PEqualNP.CircuitLowerBounds.Gate,
        c.gates[i]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) →
      ∀ pattern : Nat → Bool,
        ∃ d : PEqualNP.CircuitLowerBounds.Circuit, ∃ rewire : Nat → Nat,
          PEqualNP.MetaComplexity.Monotone2 d ∧ d.size + cuts.length = c.size + 2 ∧
          (∀ i < n, rewire i = i) ∧
          (∀ i < n + c.size, rewire i < n + d.size) ∧
          ∀ xs : List Bool, xs.length = n →
            let cutWires := c.gates.foldl (fun (w : List Bool) (g : PEqualNP.CircuitLowerBounds.Gate) =>
              w ++ [if w.length - n ∈ cuts then pattern (w.length - n)
                    else g.op.eval (g.inputs.map (fun j => w.getD j false))]) xs
            (d.wires xs).getD n false = true ∧ (d.wires xs).getD (n + 1) false = false ∧
            ∀ i < n + c.size, (d.wires xs).getD (rewire i) false = cutWires.getD i false := by
  intro n c cuts hfan hpw hiff pattern
  have hlt : ∀ j ∈ cuts, j < c.gates.length := by
    intro j hj
    obtain ⟨g, hg, _⟩ := (hiff j).mp hj
    exact (List.getElem?_eq_some_iff.mp hg).1
  have hnd : cuts.Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
  have hbl := build_length n cuts pattern c.gates 0
  rw [cnt_zero, Nat.zero_add] at hbl
  have hca := cnt_add cuts c.gates.length
  have hce := cntc_eq cuts c.gates.length hnd hlt
  refine ⟨⟨⟨GateOp.and, []⟩ :: ⟨GateOp.or, []⟩ :: build n cuts pattern 0 c.gates, 0⟩, rw' n cuts pattern, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | rfl | hg
    · simp
    · simp
    · refine build_mono n cuts pattern c.gates 0 ?_ (fun g hg => hfan g hg) g hg
      intro j hj
      rw [Nat.zero_add, hiff j]
      constructor
      · rintro ⟨g, hg, hop⟩
        rw [List.getElem?_eq_getElem hj] at hg
        cases hg
        exact hop
      · intro h
        exact ⟨_, List.getElem?_eq_getElem hj, h⟩
  · simp only [Circuit.size, List.length_cons]
    omega
  · intro i hi
    unfold rw'
    simp [hi]
  · intro i hi
    have := rw'_lt n cuts pattern c.gates.length i (by simpa [Circuit.size] using hi)
    simp only [Circuit.size, List.length_cons]
    omega
  · intro xs hxs
    have hw : Circuit.wires ⟨⟨GateOp.and, []⟩ :: ⟨GateOp.or, []⟩ :: build n cuts pattern 0 c.gates, 0⟩ xs
        = (build n cuts pattern 0 c.gates).foldl stepd (xs ++ [true] ++ [false]) := rfl
    obtain ⟨_, _, hn, hn1, hall⟩ := inv n cuts pattern c.gates 0 xs (xs ++ [true] ++ [false])
      (by omega) (by simp [cnt_zero]; omega)
      (by rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega)]; simp [hxs])
      (by rw [List.getD_append_right _ _ _ _ (by simp; omega)]; simp [hxs])
      (by
        intro i hi
        have er : rw' n cuts pattern i = i := by unfold rw'; simp [show i < n by omega]
        rw [er, List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by omega)])
    refine ⟨?_, ?_, ?_⟩
    · rw [hw]
      exact hn
    · rw [hw]
      exact hn1
    · intro i hi
      rw [hw]
      exact hall i (by simp only [Circuit.size] at hi; omega)
