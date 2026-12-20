import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLLRLLLRRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨425,-536,12,8⟩,0x601f07f8ffefffffffffffc,⟨[.left,.left,.right,.right,.right,.left,.left,.right,.left,.left,.left,.right,.right,.right,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 946898866
def period : Nat := 216

def a0 : Packed := ⟨(425,-533),.south,0x90e000000000000000002070c0b0900000000000001040808070709000000000001040404050708070700000001010102040404050301000000000001010101010100000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(425,-535),.south,0x90e000000000000000003080d0c0900000000000001060b0a0807090000000000020708060507090908000000020303040606080a0602000000000002030304040301000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(435,-533),.north,0xa0f000000000000000003090e0d0a00000000000102070c0a08080a00000000010408080606090a0908000001050504050708090a0602000202020305050506050401000000000202020201010101000000000000000000000000⟩
def a192 : Packed := ⟨(435,-533),.south,0xa0f000000000000000003090e0d0a00000000000103080d0c09080a0000000102060b0b0907090a0908000103070807060708090a0602010404040506060606050401010101020404040402010101000000010101010101000000⟩
def a216 : Packed := ⟨(427,-535),.south,0xa0f0000000000000000030a0f0d0a00000000000103090e0d0a080a0000000102070c0b09080a0a0908000104080807070909090a0602010404040507080707060401010101020404040503010101000000010101010101000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a216 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a216 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a216 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLLRLLLRRRLL
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLRLLLRRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLRLLLRRRLL.blank_if_entry
