import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153153_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [5]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [9, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_153153_aux

open PEqualNP.Outside.L_meta_153153_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153153 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (576469550678181888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
