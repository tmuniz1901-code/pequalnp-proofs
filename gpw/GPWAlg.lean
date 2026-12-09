import Mathlib

/-!
GPW-PIECES piece (2): the potential accounting of Algorithm 1 (Goos-Pitassi-Watson, rev. 2017, Sec 3.4),
stated over an abstract run. A run is a list of steps; a communication step may raise the density deficiency
delta(A) of Alice's set by at most 2 (one bit halves a set, then thickness costs one more bit), a query step lowers
it by at least L/20 (L = log m), and delta(A) is never negative. Then the number of queries is at most 40 k / L,
where k is the number of communication steps, and Bob's deficiency delta(B), which grows by at most 1 per step
of either kind, stays at most k + 40 k / L.
-/

namespace GPWAlg

inductive Step | comm | query
  deriving DecidableEq

def nComm (r : List Step) : ℕ := r.count Step.comm
def nQuery (r : List Step) : ℕ := r.count Step.query

/-- The potential `dA` along the run `r` (`dA.length = r.length + 1`) obeys the per-step rules of Sec 3.4. -/
def Accounted (L : ℝ) : List Step → List ℝ → Prop
  | [], [d] => 0 ≤ d
  | s :: r, d :: d' :: ds =>
      0 ≤ d ∧ (match s with
        | Step.comm => d' ≤ d + 2
        | Step.query => d' ≤ d - L / 20) ∧ Accounted L r (d' :: ds)
  | _, _ => False

/-- Core bound: final potential plus L/20 per query is at most the start plus 2 per communication step. -/
theorem accounted_bound (L : ℝ) :
    ∀ (r : List Step) (d : ℝ) (ds : List ℝ), Accounted L r (d :: ds) →
      ∃ dEnd, 0 ≤ dEnd ∧ dEnd + (nQuery r : ℝ) * (L / 20) ≤ d + 2 * (nComm r : ℝ)
  | [], d, ds, h => by
      cases ds with
      | nil => exact ⟨d, h, by simp [nQuery, nComm]⟩
      | cons _ _ => exact h.elim
  | s :: r, d, ds, h => by
      cases ds with
      | nil => exact h.elim
      | cons d' ds =>
        obtain ⟨_, hs, hr⟩ := h
        obtain ⟨dEnd, h0, hb⟩ := accounted_bound L r d' ds hr
        refine ⟨dEnd, h0, ?_⟩
        cases s with
        | comm =>
          have e1 : nQuery (Step.comm :: r) = nQuery r := by simp [nQuery, List.count_cons]
          have e2 : nComm (Step.comm :: r) = nComm r + 1 := by simp [nComm, List.count_cons]
          rw [e1, e2]; push_cast
          have hs' : d' ≤ d + 2 := hs
          linarith
        | query =>
          have e1 : nQuery (Step.query :: r) = nQuery r + 1 := by simp [nQuery, List.count_cons]
          have e2 : nComm (Step.query :: r) = nComm r := by simp [nComm, List.count_cons]
          rw [e1, e2]; push_cast
          have hs' : d' ≤ d - L / 20 := hs
          linarith

/-- Number of queries: a run that starts at delta(A) = 0 makes at most 40 k / L queries, k = communication steps. -/
theorem queries_le (L : ℝ) (hL : 0 < L) (r : List Step) (ds : List ℝ) (h : Accounted L r (0 :: ds)) :
    (nQuery r : ℝ) ≤ 40 * (nComm r : ℝ) / L := by
  obtain ⟨dEnd, h0, hb⟩ := accounted_bound L r 0 ds h
  rw [le_div_iff₀ hL]
  nlinarith

/-- Bob's side: if delta(B) starts at 0 and grows by at most 1 per step of either kind, it ends at most
k + 40 k / L, which the parameters keep below m^(2/20). -/
theorem bob_deficiency (L : ℝ) (hL : 0 < L) (r : List Step) (ds : List ℝ) (h : Accounted L r (0 :: ds))
    (dB : ℝ) (hB : dB ≤ (nComm r : ℝ) + (nQuery r : ℝ)) :
    dB ≤ (nComm r : ℝ) + 40 * (nComm r : ℝ) / L := by
  have := queries_le L hL r ds h
  linarith

end GPWAlg
