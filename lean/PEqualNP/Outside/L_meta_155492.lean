import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155492_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [0]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_155492_aux

open PEqualNP.Outside.L_meta_155492_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155492 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948803192697227264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
