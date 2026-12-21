import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRRLLLRRRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-205,1239,11,9⟩,0x7f0ff9ff3fe7fcffc1bc03802,⟨[.left,.left,.right,.left,.right,.right,.right,.left,.left,.left,.right,.right,.right,.left,.right,.left],by decide⟩,(2,2)⟩
def clock : Nat := 2122721503
def period : Nat := 196

def a0 : Packed := ⟨(-204,1239),.east,0x2020202020200000000000205040406030000000000010305040608060000000001030607060c010c0000000000050600090f020b0000000000000000080f040000000000000000000900⟩
def a64 : Packed := ⟨(-196,1243),.east,0x202000000000202020304050200000000030604050b080100000000020406060a0c08000000000103080a070c020d00000000000607000911050c00000000000000000a12050000000000000000000a00⟩
def a128 : Packed := ⟨(-200,1243),.east,0x202010100000202000000020503030606060300000002060705090f0c0400000002040507070d110b000000000103080a080e030d00000000000607000911050c00000000000000000a12050000000000000000000a00⟩
def a192 : Packed := ⟨(-202,1243),.west,0x2020202020200000000000205040406030002020000010305040608060603000001030607060c110c0400000205050608090f110b000002020204080a080e030d00000000000607000911050c00000000000000000a12050000000000000000000a00⟩
def a196 : Packed := ⟨(-202,1241),.east,0x2020202020200000000000205040406030002020000010305040608060603000001030607060c110c0400000205050608090f120b000002020204080a080f040d00000000000607000912050c00000000000000000a12050000000000000000000a00⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a196 4 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a196 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a196 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRRRLLLRRRLRL
#print axioms TurmiteLean.Highways.Frontier.LLRLRRRLLLRRRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRRLLLRRRLRL.blank_if_entry
