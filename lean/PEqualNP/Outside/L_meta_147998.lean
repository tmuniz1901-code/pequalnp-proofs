import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147998_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_147998_aux

open PEqualNP.Outside.L_meta_147998_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147998 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073507438591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
