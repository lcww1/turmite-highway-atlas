import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLRLRLRLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1087,-661,7,8⟩,0x39ffffffdfbe7c,⟨[.left,.left,.right,.right,.left,.right,.left,.right,.left,.right,.left,.right,.left,.right,.left,.right],by decide⟩,(1,-1)⟩
def clock : Nat := 6891532454
def period : Nat := 98

def a0 : Packed := ⟨(1087,-655),.south,0x2070a000000010407070b0100010406090c0d000102050a0c0800000104080700000001040402000000010101000000000000000000⟩
def a64 : Packed := ⟨(1093,-655),.north,0x2070a000000010407070c02010305060a0d0d010406090c0c080102050a0c0800000104080703000001040402000000010101010000⟩
def a98 : Packed := ⟨(1088,-656),.south,0x3090b00000102070a091004010407070b1110010406090c0d090102050a0c0800000104080703000001040402000000010101010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a98 34 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a98 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a98 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLRLRLRLRLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLRLRLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLRLRLRLR.blank_if_entry
