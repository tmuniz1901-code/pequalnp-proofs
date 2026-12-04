import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140306_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_140306_aux

open PEqualNP.Outside.L_meta_140306_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140306 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13546827677989601279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
