import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149032_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [6, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_149032_aux

open PEqualNP.Outside.L_meta_149032_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149032 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966858559311052 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
