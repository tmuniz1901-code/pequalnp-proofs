import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153001_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 7]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_153001_aux

open PEqualNP.Outside.L_meta_153001_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153001 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446519770116210687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
