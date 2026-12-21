import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLLLLLRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-494,482,10,8⟩,0xfc7f1fcff3f9f8fc0c0,⟨[.left,.left,.right,.right,.left,.right,.left,.left,.left,.left,.left,.right,.left,.left,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 1134426238
def period : Nat := 212

def a0 : Packed := ⟨(-485,483),.north,0x10202010100000000030607070501000000000a0e0c0905010000000c02030f06020000000d0305050b03000000000000070e000000000000⟩
def a64 : Packed := ⟨(-489,487),.north,0x101020201010000000002050707050100000003060a0b0905010000000b0f0f0c05020100000d03041208020000000e0405050b03000000000000070e000000000000⟩
def a128 : Packed := ⟨(-491,487),.south,0x1010203030200000000030607080702000000040b0f0f0c05010000000d13141208020100000e0404140b030000000e0506060d04000000000000080f000000000000⟩
def a192 : Packed := ⟨(-489,487),.north,0x101020201010000000103060707050100000004090d0c0905010000040c12120e06020100000d1314130a030100000e0404140c040000000e0506060d04000000000000080f000000000000⟩
def a212 : Packed := ⟨(-487,485),.north,0x1010202010100000001030607070501000000040a0e0c0905010000040c12130f06020100000d1315150b030100000e0506170e040000000e0506080f04000000000000080f000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a212 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a212 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a212 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLLLLLRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLLLLRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLLLLRLLLR.blank_if_entry
