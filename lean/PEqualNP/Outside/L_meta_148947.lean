import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148947_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_148947_aux

open PEqualNP.Outside.L_meta_148947_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148947 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71795910270517247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
