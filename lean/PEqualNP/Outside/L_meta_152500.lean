import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152500_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [12, 11]⟩], 13⟩

end PEqualNP.Outside.L_meta_152500_aux

open PEqualNP.Outside.L_meta_152500_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152500 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229445393979539456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
