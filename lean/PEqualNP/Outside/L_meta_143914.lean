import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143914_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [9, 4]⟩], 10⟩

end PEqualNP.Outside.L_meta_143914_aux

open PEqualNP.Outside.L_meta_143914_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143914 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446499986423087104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
