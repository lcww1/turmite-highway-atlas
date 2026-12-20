import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLRLLRRLLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨275,-182,10,7⟩,0xe07c3feffbffffffe,⟨[.left,.left,.left,.right,.right,.left,.right,.left,.left,.right,.right,.left,.left,.right,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 150057758
def period : Nat := 268

def a0 : Packed := ⟨(279,-177),.south,0x1040d0000000000000001080e0f00000000000002070a0c0b0c0d0000000204080605060500000000030302020101010000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(279,-181),.south,0x2060e00000000000000020a101000000000000002070c0f0f100e0000000204090a0b0d0900000000030304050505020000000000000101010100000000000000000000⟩
def a128 : Packed := ⟨(281,-179),.south,0x2060e00000000000001040b1010000000000001080d0e100f100e000002070a0c0b0c0d0900000204080605060505020000030302020101010100000000000000000000⟩
def a192 : Packed := ⟨(283,-179),.north,0x2060e00000000000001040b1010000000000001080d0e100f100e000002070c0f0f100e0900000305090a0b0d0905020001050404050505020100010101010101010100⟩
def a256 : Packed := ⟨(283,-181),.north,0x2060e00000000000002060e12100000000001040c1110100f100e0001070d0f100f100e090001060a0c0b0c0d0905020102070605060505020100020202020101010100⟩
def a268 : Packed := ⟨(281,-179),.south,0x2060e00000000000002060e12100000000001040d1210100f100e0001080e0f100f100e090002070a0c0b0c0d0905020204080605060505020100030302020101010100⟩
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
end TurmiteLean.Highways.Frontier.LLLRRLRLLRRLLRLL
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLLRRLLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLLRRLLRLL.blank_if_entry
