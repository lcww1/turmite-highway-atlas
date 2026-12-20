import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRRRLLLLRLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-356,-224,10,9⟩,0x180f03e6ffdff3fc7f1fc3f,⟨[.left,.left,.right,.right,.right,.right,.right,.left,.left,.left,.left,.right,.left,.right,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 220445134
def period : Nat := 208

def a0 : Packed := ⟨(-347,-217),.south,0x80e000000000000000d000301000000000000060901050e00000100000305090d010007010000000204070e000701000000000204060604010000000000010101010100000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-355,-223),.south,0x80e000000000000000e010301000000000000070b03060e000001000004070c0f010008020000000306090f020a04020000000305070808060200000000010102040502000000000000010101010000000000000000000000⟩
def a128 : Packed := ⟨(-353,-221),.south,0x80e000000000000000e010301000000000000070b03060e000002010004070c0f010009040201000306090f020c07040100000305090a0a090401000000020406070704010000000102040303040100000000010101010101⟩
def a192 : Packed := ⟨(-349,-219),.south,0x80e000000000000000e010301000000000000070b04070e000002010004070c100301090503010003060911050e09050100000305090d111007010000000204070e1007010000000102040606040100000000010101010101⟩
def a208 : Packed := ⟨(-349,-219),.south,0x90f0000000000000010030402000000000000090d05080e000002010004080d100301090503010003060911050e09050100000305090d111007010000000204070e1007010000000102040606040100000000010101010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a208 16 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a208 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a208 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRRRLLLLRLRLL
#print axioms TurmiteLean.Highways.Frontier.LLRRRRRLLLLRLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRRRLLLLRLRLL.blank_if_entry
