import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148174_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 6]⟩], 11⟩

end PEqualNP.Outside.L_meta_148174_aux

open PEqualNP.Outside.L_meta_148174_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148174 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17678306391994267135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
