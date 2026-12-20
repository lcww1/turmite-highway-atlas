import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLRLRRRLRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-380,-128,9,8⟩,0x7fbfdffff7fbfc7e3f,⟨[.left,.left,.left,.left,.right,.left,.right,.left,.right,.right,.right,.left,.right,.right,.left,.right],by decide⟩,(-2,0)⟩
def clock : Nat := 192969104
def period : Nat := 212

def a0 : Packed := ⟨(-372,-124),.north,0x303020200000000000a08070200000000000e0c090300000000010f0c0a060200000000000d0c09040200000001010e0c070200000000000b0907020000000000030302020000⟩
def a64 : Packed := ⟨(-378,-124),.north,0x404020200000000000c0b0802000000000012110b04000000000212100c08040000000002100e0a070500000003030f0d090400000000000c0b08020000000000040402020000⟩
def a128 : Packed := ⟨(-376,-126),.north,0x404020200000000000c0b0802000000000012110b04000000000212100c08040202000002100e0a08080402000303100e0c0c07020000000d0d0b090702000000040403030202⟩
def a192 : Packed := ⟨(-376,-122),.north,0x404030300000000000c0c0a07040000000012120e0c080200000212110f0c090502000002110f0c0b09040200030310100e0c07020000000d0d0b090702000000040403030202⟩
def a212 : Packed := ⟨(-374,-124),.north,0x404030302020000000c0c0a08070200000012120e0c090300000212110f0c0a060200000212100d0c09040200030311110e0c07020000000d0d0b090702000000040403030202⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a212 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a212 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a212 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLRLRRRLRRLR
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLRRRLRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLRRRLRRLR.blank_if_entry
