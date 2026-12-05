import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153031_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_153031_aux

open PEqualNP.Outside.L_meta_153031_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153031 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441935819165854442 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
