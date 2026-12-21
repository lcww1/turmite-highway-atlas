import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLLRRLRLLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-540,-513,8,11⟩,0x41effff7f7fffffffff3f,⟨[.left,.left,.left,.left,.right,.left,.left,.right,.right,.left,.right,.left,.left,.right,.right,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 1031321967
def period : Nat := 280

def a0 : Packed := ⟨(-538,-503),.west,0x200000000000b080200000b0a0304040000000f09020000000000000c06030000000000000b05010000000c0b0b07010000000606060803000000000202030300000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-538,-507),.east,0x300000000000c0b0501000c0c07080b070100100b060304070300000c06030002030000000b05010000000c0b0b07010000000606060803000000000202030300000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-536,-511),.west,0x300000000000c0b0501000c0c07080b070100100c070406080300000d09070203030000000d08020000000c0b0b09060300000606060b09030000000203050803000000000101030300000000000000000000⟩
def a192 : Packed := ⟨(-538,-513),.east,0x300000000000c0b0501000c0c07080b070100100c070406080300000d09070203030000000d08020000000d0c0c0a06030000070a0a0d0b050100030808080b07010003030303040602000000000000010200⟩
def a256 : Packed := ⟨(-538,-505),.east,0x300000000000c0b0602000c0c07080c080200100c080708080300000d0b0a0303030000010f09020000000d0d0f0c06030000070a0d100b050100040a0c0b0b07010004050606060803000000000202030300⟩
def a280 : Packed := ⟨(-540,-505),.west,0x300000000000c0b0703000c0c07080c0b0702100c0807080b0802000d0b0a0304040000010f09020000000d0d0f0c06030000070a0d100b050100040a0c0b0b07010004050606060803000000000202030300⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a280 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a280 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a280 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLLRRLRLLRRL
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLRRLRLLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLRRLRLLRRL.blank_if_entry
