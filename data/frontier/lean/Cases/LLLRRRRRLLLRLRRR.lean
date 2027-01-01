import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRRRRLLLRLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1790,1621,11,11⟩,0xffffffff7feffdffffffffffbde018,⟨[.left,.left,.left,.right,.right,.right,.right,.right,.left,.left,.left,.right,.left,.right,.right,.right],by decide⟩,(-1,1)⟩
def clock : Nat := 34232640932
def period : Nat := 198

def a0 : Packed := ⟨(-1780,1622),.north,0x202020202020202000103060807070707070200000a0c0b0c0b0a0a06020000010e0d0d0b0a0604020000010e0e0b0a060503000004010f0d0c07060501000003010f000b0807030100000300010d0b0a050200000002030e0b000803000000000000000000000100000000⟩
def a64 : Packed := ⟨(-1788,1630),.north,0x101010101010101000002030505050505050101030609090909090a0501000a0d0c0c0b0a0a06030100020f0d0d0b0a0604020000020f0e0b0a06050300000402100d0c070605010000030210000b0807030100000301030e0b0a050200000003040f0c000803000000000000000000000100000000⟩
def a128 : Packed := ⟨(-1788,1624),.south,0x20202020202020200000306080707070707020103090c0b0c0b0a0a0602000a0f0e0d0d0b0a06040200020f0e0e0b0a0605030000020f0e0b0a06060501000402100d0c070606030100030210000b0807030100000301030e0b0a050200000003040f0c000803000000000000000000000100000000⟩
def a192 : Packed := ⟨(-1780,1624),.south,0x202020202020202010103060807070707070202050a0c0b0c0b0a0a0602000c110e0d0d0b0a0604020004110e0e0b0a060503000004110f0d0c07060501000503110f100b0807030100030210010d0b0a050200000301030e0b0c080300000003040f0c000905010000000000000000000201000000⟩
def a198 : Packed := ⟨(-1781,1623),.north,0x202020202020202010103060807070707070202050a0c0b0c0b0a0a0602000c110e0d0d0b0a0604020004110e0e0b0a060503000004110f0d0c07060501000503110f100b0807030100040310010d0b0a050200000402030e0b0c080300000004050f0c000905010000000000000000000201000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a198 6 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a198 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a198 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRRRRLLLRLRRR
#print axioms TurmiteLean.Highways.Frontier.LLLRRRRRLLLRLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRRRRLLLRLRRR.blank_if_entry
