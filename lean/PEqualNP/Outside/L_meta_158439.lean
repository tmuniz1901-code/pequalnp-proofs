import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158439_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 2]⟩, ⟨.and, [12, 7]⟩], 13⟩

end PEqualNP.Outside.L_meta_158439_aux

open PEqualNP.Outside.L_meta_158439_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158439 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17348129650655625216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
