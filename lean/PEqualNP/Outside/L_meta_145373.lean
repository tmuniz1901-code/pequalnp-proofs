import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145373_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 0]⟩], 11⟩

end PEqualNP.Outside.L_meta_145373_aux

open PEqualNP.Outside.L_meta_145373_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145373 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297827140500105376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
