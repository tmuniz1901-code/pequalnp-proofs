import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148852_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [9, 5]⟩], 10⟩

end PEqualNP.Outside.L_meta_148852_aux

open PEqualNP.Outside.L_meta_148852_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148852 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13473286818136850432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
