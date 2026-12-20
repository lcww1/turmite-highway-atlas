import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLLRRLLRRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨369,372,9,10⟩,0x3f1fcff7fbf9feffffdf478,⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.left,.left,.right],by decide⟩,(2,2)⟩
def clock : Nat := 776966607
def period : Nat := 520

def a0 : Packed := ⟨(370,373),.east,0x20202020101000000020e0e09080300000006030f080000000000060300050b06000000020e0a02080006000002040f0e090d0f000000020908000900000000010802000000⟩
def a64 : Packed := ⟨(374,379),.west,0x101010100000000000109080302010100000109150f090803000001080611080000000001080401070d07000001030e0a040a0107000002040f0e090e10000000020908000a00000000010802000000⟩
def a128 : Packed := ⟨(376,377),.east,0x20202020000000000020c0c080601010000020c1b170e09030000020b0b150901000000010a0601070d07000001030e0a040a0107000002040f0e090e10000000020908000a00000000010802000000⟩
def a192 : Packed := ⟨(374,373),.west,0x20202020000000000020e0e08060101000006131e170e0903000006100d150901000000010a0702070d07000001040f0b050a010700000309140f090e10000001070f09000a00000001020903000000⟩
def a256 : Packed := ⟨(376,373),.east,0x20202020000000000020e0e08060101000006131e170e0903000006110e160a01000000020c0b07090d07000002081611070a01070000070f1811090e1000000209120b000a00000001020a04000000⟩
def a320 : Packed := ⟨(376,379),.east,0x3030202010100000003110f0a090201000006152119100a030000061311170b02000000020e0d090b0d07000002091813080a0107000108121b11090e100001030c140b000a00000002030a04000000⟩
def a384 : Packed := ⟨(374,379),.west,0x10101010000000000010a0b070501010000010a18130e0a020100010816211a110a030001081411170b02000001030e0d090b0d07000002091813080a0107000108121b11090e100001030c140b000a00000002030a04000000⟩
def a448 : Packed := ⟨(376,379),.west,0x20202020000000000020e0e08060101000006121e170f0a020100060f1c251a110a0300010a1611170b02000001030e0d090b0d07000002091813080a0107000108121b11090e100001030c140b000a00000002030a04000000⟩
def a512 : Packed := ⟨(370,375),.west,0x20202020101000000020e0e09080302000006131f18100c040200061320251b160f0400020e1a12181006000002040f0e090c0e07000002091813080b0107000108121b11090e100001030c140b000a00000002030a04000000⟩
def a520 : Packed := ⟨(372,375),.east,0x20202020101000000020e0e09080302000006131f18100c040200061320251b160f0400020e1a12181006000002040f0e090d0f07000002091813090d0207000108121b110a0f100001030c140b000a00000002030a04000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a448 64 := Zone.leg (by decide +kernel)
theorem part448 : band.Leg a448 a512 64 := Zone.leg (by decide +kernel)
theorem part512 : band.Leg a512 a520 8 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a520 period :=
  (Zone.Leg.append (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192)) (Zone.Leg.append (Zone.Leg.append part256 part320) (Zone.Leg.append part384 (Zone.Leg.append part448 part512))))
theorem closes : band.checked a0 a520 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLLRRLLRRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRRLLRRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRRLLRRLLLR.blank_if_entry
