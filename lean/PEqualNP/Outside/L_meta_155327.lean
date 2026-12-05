import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155327_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [12, 1]⟩], 13⟩

end PEqualNP.Outside.L_meta_155327_aux

open PEqualNP.Outside.L_meta_155327_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155327 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258955009036 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
