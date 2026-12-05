import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147596_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [9, 6]⟩], 10⟩

end PEqualNP.Outside.L_meta_147596_aux

open PEqualNP.Outside.L_meta_147596_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147596 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043209519168170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
