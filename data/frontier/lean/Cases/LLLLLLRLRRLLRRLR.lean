import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLLRLRRLLRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨469,-432,9,12⟩,0x30d8f8ffffffbf9ffffffbf9f8,⟨[.left,.left,.left,.left,.left,.left,.right,.left,.right,.right,.left,.left,.right,.right,.left,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 728604498
def period : Nat := 380

def a0 : Packed := ⟨(471,-421),.south,0xd0e000000000507000f0000000002080d0d0000000000020a0e0f0300000000040a0f030f0d020000040b010f0c01000000050d0b0900000000000505040b03010a00000000050d0b0704000000000505020200000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(473,-427),.south,0xe0f00000000050700100100000002080d0e0100000000020a0e100402020000040a0f031010040000040c020f0d02000000060e0c0b01000000000607060d04010a00000002080f0c0704000000020909040200000000020202020000000000000000000000⟩
def a128 : Packed := ⟨(475,-427),.north,0xe0f00000000050700100100000002080d0e0100000000020a0e100402020000040a0f031010040000040c020f0d02000000060e0d0c01000000020909081006020b000202040b13110a05000000050d0c080400000000050503030000000000000000000000⟩
def a192 : Packed := ⟨(471,-425),.north,0xe0f00000000050700100100000002080d0e0100000002040b0f100402020002090d100410100400040a0f03100e020000040b110f0c01000000050d0b091006020b000505040b13110a05000000050d0c080400000000050503030000000000000000000000⟩
def a256 : Packed := ⟨(473,-429),.south,0xe0f00000000050700100100000002080d0e0100000002040b0f100402020002090d100412120400040a0f031010040000040c120f0d02000000060e0d0c1106020b000607060d14120b05000002080f0e0a0500000002090906040000000002020202000000⟩
def a320 : Packed := ⟨(477,-429),.north,0xe0f00000000050700100100000002080d0e0100000002040b0f100402020002090d100412120400040a0f031010040002060c120f0d0200000209100e0c1106020b020a0b091016120b050303040b13110a05000000050d0b07040000000005050202000000⟩
def a380 : Packed := ⟨(473,-423),.south,0xe0f00000000060800100100000003090d0e0100000005070b0f1004020202080d0d1004121204020a0e0f0310100400040a0f130f0d020000040b110f0c1106020b050d0b091016120b050505040b13110a05000000050d0b07040000000005050202000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a380 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a380 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a380 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLLRLRRLLRRLR
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRLRRLLRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRLRRLLRRLR.blank_if_entry
