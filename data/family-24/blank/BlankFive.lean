import Endpoint
-- INSERT IMPORTS

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight

set_option maxRecDepth 200000
set_option maxHeartbeats 0

-- Check all 1,679 boundaries and the actual starting grid.
#join_quick allFive fivePart 1680 1984

namespace AtlasBlankFive

theorem entered : Second.Entry choice base (orbit (word 3) 8817704198) :=
  from_chain allFive

theorem least : Highway (fun i => orbit (word 3) (8817704198+i)) 332 (2,-2) :=
  Second.from_blank 8817704198 entered

#print axioms entered
#print axioms least
end AtlasBlankFive
