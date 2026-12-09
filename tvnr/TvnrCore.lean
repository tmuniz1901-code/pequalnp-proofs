import PEqualNP.Defs.UniformTemplate

namespace TvnrCore
open PEqualNP.UniformTemplate

/-- parity core, width 3, ordered. digits 1=x, 2=y, 3=z; vertex 0 is the apex, charge(v) = E(v,0);
    Par(x) = charge(x) xor Par(x-1) by PREV sweep along the order; accepts iff the charge count is even. -/
def parityList : List Rule := [
  .E 1 2, .lt 2 1, .lt 1 2, .eq 1 2, .lt 2 3,
  .lt 3 1, .ex 1 3, .not 7, .and 1 8, .ex 2 9,
  .and 5 6, .ex 3 11, .not 12, .and 2 13, .prev 24,
  .and 4 15, .ex 1 16, .and 14 17, .ex 2 18, .not 19,
  .not 10, .and 10 20, .and 21 19, .or 22 23, .ex 2 3,
  .not 25, .and 26 24, .ex 1 27, .not 28]

example : parityList.length = 29 := by rfl
example : WellFormed 3 true parityList = true := by decide +kernel
example : WellFormed 3 false parityList = false := by decide +kernel
-- K4 on vertices 1..4, apex 0 joined to vertex 1 (odd charge): rejected
example : answer 5 3 949 parityList = false := by decide +kernel
-- apex joined to vertices 1 and 2 (even charge): accepted
example : answer 5 3 951 parityList = true := by decide +kernel

end TvnrCore
