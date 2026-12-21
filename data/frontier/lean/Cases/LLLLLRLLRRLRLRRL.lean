import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLRLLRRLRLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-634,-5,9,9⟩,0xffffffffeffffff8f878,⟨[.left,.left,.left,.left,.left,.right,.left,.left,.right,.right,.left,.right,.left,.right,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 1205779326
def period : Nat := 300

def a0 : Packed := ⟨(-629,-5),.north,0x305050101030300000b0b08060809030000000c080e0f07020000000c0e010b060200000f00010b090500000000000c09080300000000000a080603000000⟩
def a64 : Packed := ⟨(-629,1),.south,0x30304040000000000070b0a0401030300000c100c06080903000000100c0e0f07020000010f10010b060200001001020c090500000000000d0a080300000000000b090603000000⟩
def a128 : Packed := ⟨(-633,-1),.south,0x30305050101030300070b0b0806080903000c100c080e0f07020000100c0e110a040100010f10010b070300001001020c090500000000000d0a080300000000000b090603000000⟩
def a192 : Packed := ⟨(-629,3),.north,0x30301010000000003070a070201030300070c0e0a06080903000c100e0a0e0f08030000100d0f110b070300010f10020c090500001001020d0a0803000000000d0b090603000000000b090704000000⟩
def a256 : Packed := ⟨(-631,3),.north,0x30305050000000003070b0b0805060500070c100c080d0e05000c10100c0e110b040000110f10110b080400011011020c090500001001020d0a0803000000000d0b090603000000000b090704000000⟩
def a300 : Packed := ⟨(-631,-3),.north,0x30305050101030303070b0b0806080903070c100c080e0f07020c10100c0e110b060200110f10110b090500011011020c090803001001020d0a0806030000000d0b090704000000000b090704000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a300 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a300 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a300 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLRLLRRLRLRRL
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLLRRLRLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLLRRLRLRRL.blank_if_entry
