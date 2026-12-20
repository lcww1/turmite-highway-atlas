import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLRRLRRLLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-493,126,12,11⟩,0x3f07f0ff1ff3ff3ffffeffcff0fc0cc0,⟨[.left,.left,.right,.right,.right,.left,.right,.right,.left,.right,.right,.left,.left,.left,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 356286311
def period : Nat := 244

def a0 : Packed := ⟨(-484,131),.west,0x1010101000000000001010102040401000000000001040506080602000000000102060a0805050200000002050800010804020000000506080e04000a06010000000a0c03040d090603000000000e0006020b060000000000000a0700000603000000000000⟩
def a64 : Packed := ⟨(-488,131),.east,0x20303020000000000010102040606020000000000010406080a0702000000000202060a0b0b070200000003060800010b080401000005070a0f04010b06020100000a0c05060e0a0603000000000e0006030d070000000000000a0700000704000000000000⟩
def a128 : Packed := ⟨(-490,133),.west,0x1010101010100000000000001040505040100000000010102060a070301000000000104070e100803010000000202060c110e090501000003060800020c080503010005070a0f04010b06020100000a0c05060e0a0603000000000e0006030d070000000000000a0700000704000000000000⟩
def a192 : Packed := ⟨(-482,129),.east,0x1010101000000000001010102040401000000000001040506080602000000010102060a080505020000000104080f100804020000000505070d120f0a06010000050a0b01020c090603010005090b0f04010b06020100000a0c05060e0a0603000000000e0006030d070000000000000a0700000704000000000000⟩
def a244 : Packed := ⟨(-486,133),.west,0x1010101000000000001010102040401000000000001040506080602000000020102060a0805050200000002050810110804020000000506080e14100a06010001060a0c03040d0906030100070d0e1006020b06020100000b110a070e0a0603000000000f0308030d070000000000000b0800000704000000000000⟩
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
end TurmiteLean.Highways.Frontier.LLRRRLRRLRRLLLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLRRLLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLRRLLLRL.blank_if_entry
