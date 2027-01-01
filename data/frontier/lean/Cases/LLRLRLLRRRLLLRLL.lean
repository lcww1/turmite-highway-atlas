import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLLRRRLLLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1168,2782,12,9⟩,0xff0ffcffcffcffcffcffc1fe0c3,⟨[.left,.left,.right,.left,.right,.left,.left,.right,.right,.right,.left,.left,.left,.right,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 54401685424
def period : Nat := 272

def a0 : Packed := ⟨(1168,2782),.north,0x20202020000000000020200020606020000000000020504040a0c07060000000000040909070a020f0000000000040a0a0708030400000000000505070b0b0b010800000000000006000000000b07⟩
def a64 : Packed := ⟨(1174,2786),.north,0x2020000020200000000000002050404050200000000020200050a09040000000000020505060d0f08060000000000040a0a080d05100000000000040a0a0709060600000000000505070b0b0b020900000000000006000000000c08⟩
def a128 : Packed := ⟨(1174,2782),.south,0x202000002020000000000000207070606020000000002020007120f05010000000002050507131409070000000000040a0a091008110000000000040a0a080d0a0700000000000505080c0d0d020900000000000006000000000c08⟩
def a192 : Packed := ⟨(1174,2790),.north,0x2020000000000000000000002050300000202000000020202070a07060602000000020606050a120f05010000000206070608131409070000000202040a0b0a1008110000000000040a0b090d0a0700000000000506090c0d0d020900000000000107000000000c08⟩
def a256 : Packed := ⟨(1176,2784),.south,0x20202020000000000020200020606020002020000020504040a0c07060602000000040909070a120f0501000000040a0a0708131409070000020505070b0b0a1008110000020200040a0b090d0a0700000000000506090c0d0d020900000000000107000000000c08⟩
def a272 : Packed := ⟨(1170,2784),.north,0x20202020000000000020200020606020002020000020504040a0c07060602000000040909070a120f0501000000040a0a0708131409070000020505070b0b0b1108110000020200060c0c0a0e0b07000000000006080a0c0d0e030900000000000107000000000c08⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a272 16 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a272 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a272 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLLRRRLLLRLL
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRRRLLLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRRRLLLRLL.blank_if_entry
