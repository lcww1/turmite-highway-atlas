import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLRRLRLLLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-174,814,10,10⟩,0x1fdffffdff7fdff3f8fc3e030,⟨[.left,.left,.right,.right,.left,.left,.right,.right,.left,.right,.left,.left,.left,.left,.right,.left],by decide⟩,(-3,3)⟩
def clock : Nat := 2234787258
def period : Nat := 366

def a0 : Packed := ⟨(-165,821),.north,0x302020201010000000005070707050100000000090b0b0d0600000000000000030d0400000000000009030702000000000000070902000000000000000000010000000000⟩
def a64 : Packed := ⟨(-169,817),.south,0x1010101020200000000000403030504020000000005070709080200000000090b0e1209010000000000010811050100000000000b070902000000000000080b04010000000000000000020100000000⟩
def a128 : Packed := ⟨(-167,821),.north,0x10102030302010100000005050608070501000000070b0a0b0d06000000000a0f11130d040000000000010913070200000000000b070902000000000000080b04010000000000000000020100000000⟩
def a192 : Packed := ⟨(-169,819),.north,0x10101010202000000010204040405040200000005050608090802000000070b0a0d1109010000000a0f121811050100000000010b17090200000000000b080b04010000000000080b04020100000000000000020100000000⟩
def a256 : Packed := ⟨(-171,821),.south,0x101010100000001010102040402010001020505060807050100000506090b0b0d06000000070b0c10130d040000000a0f121913070200000000010b17090200000000000b080b04010000000000080b04020100000000000000020100000000⟩
def a320 : Packed := ⟨(-169,821),.south,0x202020200000001010204050504020001020506070809080200000506090c0f1209010000070b0c111912050100000a0f121b17090200000000010b180b0401000000000b080b04020100000000080b04020100000000000000020100000000⟩
def a366 : Packed := ⟨(-168,824),.north,0x10302020201010001010205070707050101020506090b0b0d0600000506090d10130d040000070b0c111913070200000a0f121b17090200000000010b180b0401000000000b080b04020100000000080b04020100000000000000020100000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a366 46 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a366 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a366 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLRRLRLLLLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRRLRLLLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRRLRLLLLRL.blank_if_entry
