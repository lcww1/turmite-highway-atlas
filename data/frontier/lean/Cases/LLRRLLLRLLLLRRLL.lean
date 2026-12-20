import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLLRLLLLRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-249,-535,9,10⟩,0x303e3f7ffffff7f9fcfe3f,⟨[.left,.left,.right,.right,.left,.left,.left,.right,.left,.left,.left,.left,.right,.right,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 626273296
def period : Nat := 320

def a0 : Packed := ⟨(-246,-526),.south,0x3000000000000000c0501000000000007000a03010000040707020f080100000b0000000f0801000003080c0c0803010000000206060201000000000001010100000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-246,-532),.south,0x4010000000000000d0601000000000008020b0301000004070b0710080201000b010304110c06010003090d0e0b08060100000207080301010100000001010100000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-246,-532),.south,0x4010000000000000d0601000000000008020b0301000004070b0711090201000b010306140e07010003090d10120e0701000002070c0c07020100000002060602010000000001010101000000000000000000000000⟩
def a192 : Packed := ⟨(-244,-530),.north,0x4010000000000000d0702000000000008020d0501000005090d09120a0301000d04070b160f080100040b111515100801000003090e0e09030100000002070702010000000001010101000000000000000000000000⟩
def a256 : Packed := ⟨(-244,-534),.north,0x4010000000000000d0702000000000008020d0501000005090d09120a0301000d05090d170f080201040d141716100c060100040b100f0a080601000003080905020101000001010304010000000000010101010000⟩
def a320 : Packed := ⟨(-248,-528),.south,0x4010000000000000d0702010100000008020d0703000005090d09120c0501000d05090d17100a0301040d141717120f080100040b1010100f0801000003080c0c080301000001020606020100000000010101010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a320 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a320 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLLRLLLLRRLL
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLRLLLLRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLRLLLLRRLL.blank_if_entry
