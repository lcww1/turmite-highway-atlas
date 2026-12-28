import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRRRLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨277,-159,12,10⟩,0x1803c07e0ff1fe7fcff8ff0fe0fc0,⟨[.left,.left,.left,.left,.right,.right,.right,.right,.left,.right,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 141071014
def period : Nat := 268

def a0 : Packed := ⟨(277,-153),.south,0x70400000000000000000006030b0900000000000000050109000b060000000000040b090807070a020000000409050a070b07030000000209030304020601000000000209000a070503000000000002020404010100000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(285,-157),.south,0x80500000000000000000008050c0a0000000000000007040a000c070000000000060e0a0807070b03000000050b060a070b0703000001030a04030402060100000001060d020b070503000000000106060606020100000000000101010101010000000000000000000000000000000000⟩
def a128 : Packed := ⟨(283,-157),.south,0x80500000000000000000008050c0a0000000000000007040a000c070000000000060f0b0807070b03000000050c080b070b0703000002040b07050402060100000002091007100805030000000002090b0b0b050100000000000202030303030000000000000000000000000000000000⟩
def a192 : Packed := ⟨(285,-159),.south,0x80500000000000000000008050c0a0000000000000007040a000c070000000000060f0b0807070b03000000050c080b070b0703000002040b070504020601000002040911081008050300000002090f0e0e0c05010000000002090a080604030000000000020202020101000000000000⟩
def a256 : Packed := ⟨(279,-153),.south,0x80500000000000000000008050c0a0000000000000007040a010d070000000000060f0b08090a0c03000000050d090c090f0b04000002040b0908070609020000020409110a130b070300000002090f0f100e06010000000002090c0a0705030000000000020204040101000000000000⟩
def a268 : Packed := ⟨(279,-155),.south,0x80500000000000000000008050c0a0000000000000007040a010d070000000000060f0b090b0b0c03000000050d090c0b120c04000002040b090807070a020000020409110a130b070300000002090f0f100e06010000000002090c0a0705030000000000020204040101000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a268 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a268 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a268 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRRRRLRLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRRLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRRLRLL.blank_if_entry
