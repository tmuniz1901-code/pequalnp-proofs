import Mathlib
import PEqualNP.Defs.Base
import PEqualNP.Defs.CircuitLowerBounds

/-! WAM-BRIDGE-CLASS (c013aa0b98b9): WAM-BRIDGE-TOP (eee0ffb9912e) with Depth2Poly replaced by an arbitrary class K.
The bridge uses NO closure property of the class: K occurs only in the reduction hypothesis and in the conclusion.
Everything it needs is the class-free core below (the time-hierarchy arithmetic of eee0ffb9912e). -/

namespace WAMClass

/-- The `InNTIME` of eee0ffb9912e. -/
def InNTIME (t : ℕ → ℕ) (L : Language Bool) : Prop :=
  ∃ (R : Set (List Bool × List Bool)) (c : ℕ),
    PEqualNP.Library.DecidableInTime PEqualNP.Library.encodePair R (fun m => c * m + c) ∧
    (∀ x w : List Bool, (x, w) ∈ R → w.length ≤ t x.length) ∧
    ∀ x : List Bool, x ∈ L ↔ ∃ w : List Bool, w.length ≤ t x.length ∧ (x, w) ∈ R

/-- The witness bound of eee0ffb9912e, m = n + 10 * log2 n + C. -/
def wbound (C A B d : ℕ) (q : Polynomial ℕ) (n : ℕ) : ℕ :=
  A * (2 ^ (n + 10 * Nat.log 2 n + C) / (n + 10 * Nat.log 2 n + C) ^ 11) + A + B * n ^ d + B + q.eval n

/-- The clocked linear-time verifier with that witness bound (the conclusion of the reduction step). -/
def Red (L : Language Bool) : Prop :=
  ∃ (C A B d : ℕ) (q : Polynomial ℕ) (R : Set (List Bool × List Bool)) (K0 : ℕ),
    PEqualNP.Library.DecidableInTime PEqualNP.Library.encodePair R (fun m => K0 * m + K0) ∧
    (∀ x w : List Bool, (x, w) ∈ R → w.length ≤ wbound C A B d q x.length) ∧
    ∀ x : List Bool, x ∈ L ↔ ∃ w : List Bool, w.length ≤ wbound C A B d q x.length ∧ (x, w) ∈ R

/-- The separation hypothesis of eee0ffb9912e. -/
def Sep : Prop :=
  ∃ L0 : Language Bool, InNTIME (fun n => 2 ^ n) L0 ∧
    ∀ c : ℕ, ¬ InNTIME (fun n => c * (2 ^ n / (n + 1)) + c) L0

/-- The class-free core: the separation forbids the reduction for every NEXP language. -/
def Core : Prop := Sep → ¬ ∀ L : Language Bool, InNTIME (fun n => 2 ^ n) L → Red L

/-- WAM-BRIDGE-CLASS from the core, for EVERY class K (no closure property used). -/
theorem bridge_class (core : Core) (K : Language Bool → Prop) :
    Sep → ((∀ L, InNTIME (fun n => 2 ^ n) L → K L) → ∀ L, InNTIME (fun n => 2 ^ n) L → Red L) →
    ∃ L, InNTIME (fun n => 2 ^ n) L ∧ ¬ K L := by
  intro hs hr
  by_contra h
  push Not at h
  exact core hs (hr h)

/-- Depth2Poly of eee0ffb9912e is one instance; ACC0 (or AC0, Defs/CircuitLowerBounds) is another. -/
def Depth2Poly (L : Language Bool) : Prop :=
  ∃ p : Polynomial ℕ, L ∈ PEqualNP.CircuitLowerBounds.SizeDepth
    ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) (fun n => p.eval n) 2

example (core : Core) := bridge_class core Depth2Poly
example (core : Core) := bridge_class core (fun L => L ∈ PEqualNP.CircuitLowerBounds.AC0)

end WAMClass
