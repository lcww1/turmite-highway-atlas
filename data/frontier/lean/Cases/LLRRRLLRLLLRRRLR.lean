import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLLRLLLRRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨163,-316,12,8⟩,0x601f07f8ffefffffffffffc,⟨[.left,.left,.right,.right,.right,.left,.left,.right,.left,.left,.left,.right,.right,.right,.left,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 123890458
def period : Nat := 216

def a0 : Packed := ⟨(163,-313),.south,0x90e000000000000000002070c0a0800000000000001040808060609000000000001040404050708070700000001010102040404050301000000000001010101010100000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(165,-313),.south,0x90e000000000000000003080d0c0900000000000001060b0b090709000000000002070807060709090800000002030304060607080502000000000002030303030200000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(169,-315),.south,0xa0f000000000000000003090e0d0a00000000000102070c0b09080a00000000010408080707090a0908000001040404050708090a0602000101010205050506050401000000000101020201010101000000000000000000000000⟩
def a192 : Packed := ⟨(173,-313),.south,0xa0f000000000000000003090e0d0a00000000000103080d0c09080a0000000102060b0a0807090a0908000103070806050708090a0602010404040506060606050401010101020404040402010101000000010101010101000000⟩
def a216 : Packed := ⟨(165,-315),.south,0xa0f0000000000000000030a0f0d0a00000000000103090e0d0a080a0000000102070c0a08080a0a0908000104080806060909090a0602010404040507080707060401010101020404040503010101000000010101010101000000⟩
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
end TurmiteLean.Highways.Frontier.LLRRRLLRLLLRRRLR
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLRLLLRRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLRLLLRRRLR.blank_if_entry
