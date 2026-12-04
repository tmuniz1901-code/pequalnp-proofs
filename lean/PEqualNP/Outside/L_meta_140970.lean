import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140970_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 0]⟩], 9⟩

end PEqualNP.Outside.L_meta_140970_aux

open PEqualNP.Outside.L_meta_140970_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140970 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961135747465198 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
