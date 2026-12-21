import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRRRRLRRLRLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨729,206,11,12⟩,0xff1ff3fe7feffdff9ff8fb1fc0f80700c,⟨[.left,.right,.left,.right,.right,.right,.right,.left,.right,.right,.left,.right,.left,.left,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 1016950365
def period : Nat := 244

def a0 : Packed := ⟨(731,206),.east,0x1010000010000000000010707010002030000000103060c0a0402030000000103050b020d05030000000103080d0c0f0e060300000002040a0b0e000d080000000002060d010d0f00000000000005090c0c0f0000000000000000080f030000000000000000060a0000⟩
def a64 : Packed := ⟨(737,216),.east,0x2010000010100000000000304010002030000000000020909040203040000000103060e0d0503040000000103050b020d08060000000103080d0c0f100a0500000002040a0b0e000f0a0000000002060d010e1000000000000005090c0d1000000000000000000911040000000000000000070c0000⟩
def a128 : Packed := ⟨(733,212),.west,0x1010000000000000000010404010000010100000103030505010002030000010201040c0a0402030400000002070a0f0d0503040000000106090d020d080600000001040c100c0f100a0500000004070b0b0e000f0a0000000103060d010e1000000000000005090c0d1000000000000000000911040000000000000000070c0000⟩
def a192 : Packed := ⟨(737,216),.east,0x1010000010100000000010607010002030100000103050a0904020304000001030409110d05030404000001050a0b0f0e0603040000000106090e040d080600000001040c110d0f100a0500000004070b0b0e000f0a0000000103060d010e1000000000000005090c0d1000000000000000000911040000000000000000070c0000⟩
def a244 : Packed := ⟨(733,208),.east,0x1010000010100000000010707010002030100000103060c0a0402030400000103050b120d05030404000103080d0c0f0e060304000102040a0b0e040d080600000002060d110d0f100a0500000005090c0c0f000f0a0000000105080f030e10000000000000060a0d0d1000000000000000000911040000000000000000070c0000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a244 52 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a244 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a244 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRRRRLRRLRLLRR
#print axioms TurmiteLean.Highways.Frontier.LRLRRRRLRRLRLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRRRRLRRLRLLRR.blank_if_entry
