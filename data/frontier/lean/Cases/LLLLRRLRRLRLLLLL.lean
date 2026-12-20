import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRLRRLRLLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨163,-219,8,9⟩,0x70f1f3f7ffefcf8f0,⟨[.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.right,.left,.left,.left,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 131366545
def period : Nat := 228

def a0 : Packed := ⟨(163,-212),.east,0x2080700000000020604020000000205020009000002040d0a05090000020a030f06020000020a0b050200000002020202000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(167,-216),.west,0x30a080000000002080704000000020603010a000002050e0a05090002040b040f06020002090f0c050200000209090402000000020202020000000000000000000000⟩
def a128 : Packed := ⟨(167,-214),.east,0x30a0800000000030a0804000000020807040b0000020512100a0b0002040d09150a0300020a130f07030000020a0b0502000000020202020000000000000000000000⟩
def a192 : Packed := ⟨(165,-214),.west,0x30a0800000000030a0804000000020807040b0000020613100a0b0002050e0a160a0302040b1410080300020a110d06020000020a0b05020000000202020200000000⟩
def a228 : Packed := ⟨(165,-214),.east,0x30a0800000000030a0804000000020807040b0000020614120b0b0002051210190b0302040d1a15090300020a130f06020000020a0b05020000000202020200000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a228 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a228 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a228 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRRLRRLRLLLLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRRLRRLRLLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRLRRLRLLLLL.blank_if_entry
