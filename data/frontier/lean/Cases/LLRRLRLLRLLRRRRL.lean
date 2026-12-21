import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLLRLLRRRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨233,-1036,11,8⟩,0x301fc3fbfeff9ff3fe7f8,⟨[.left,.left,.right,.right,.left,.right,.left,.left,.right,.left,.left,.right,.right,.right,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 3925374176
def period : Nat := 228

def a0 : Packed := ⟨(234,-1030),.south,0x9000000000000000003070d01010e0f00000000060c0f0f0d0e0a00000104080c0e0c0c09000000010406090908070000000001010203030201000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(240,-1034),.south,0x9000000000000000003070d01010f1000000000060c0f0f0d0f0b00000104080c0e0c0d0a0000000206090c0c0c090000000002040809080703000000000002030302010100000000000000000000000000⟩
def a128 : Packed := ⟨(238,-1036),.south,0xb020000000000000003081004020f1000000000070e11110f100b000102050b0f0f0d0f0b00000104080c0e0c0d0a0000000104060909090803000000010102030404020100000000000000000101000000⟩
def a192 : Packed := ⟨(240,-1034),.north,0xb020000000000000003081004020f1000000000070e11110f100b000102050b0f0f0d0f0b00010204080c0e0c0d0a0000010407090c0c0c0903000001040609090807030100000101020303020101000000⟩
def a228 : Packed := ⟨(236,-1032),.south,0xb020000000000000004091004020f1000000000091012120f100b000103070d11110e0f0b000102060c0f0f0d0e0a00000104080c0e0c0c0903000001040609090807030100000101020303020101000000⟩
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
end TurmiteLean.Highways.Frontier.LLRRLRLLRLLRRRRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLRLLRRRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLRLLRRRRL.blank_if_entry
