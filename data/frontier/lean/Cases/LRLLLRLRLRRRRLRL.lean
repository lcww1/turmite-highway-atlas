import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLLRLRLRRRRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-463,70,9,10⟩,0x181ffffbfcfe7f3fbfdfe3f,⟨[.left,.right,.left,.left,.left,.right,.left,.right,.left,.right,.right,.right,.right,.left,.right,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 286855865
def period : Nat := 240

def a0 : Packed := ⟨(-455,78),.west,0xc0c000000000000000201080605010000090e000a0905010000000a0e0d0b05010000000008060603010000000005010201000000000005020000000000000001010000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-461,72),.east,0xd0d0000000000000204020908060100000b10010c0c08020000000b0f0f0f08020000000008080905020000000005030404030000000005030202020100000001010000000100000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-459,74),.west,0xd0d0000000000000204020908070302010b10010c0c09070501000b0f101008060501000008090b08060301000005040607060301000005040302030301000001010000010100000000000000000000000000000000000000⟩
def a192 : Packed := ⟨(-459,70),.east,0xd0d0000000000000204020908070302010b10010c0c09070501000b0f1010080605010000080b0e0a090501000005080c0b0b0501000005080704050301000103050300010100000102020201000000000000000001000000⟩
def a240 : Packed := ⟨(-457,76),.west,0xd0d0000000000000205030908070302010b12030c0c09070501000c101211080605010000090e100a0905010000070a0e0d0b05010000070a0806060301000104080501020100000102040502000000000000000101000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a240 48 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a240 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a240 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLLLRLRLRRRRLRL
#print axioms TurmiteLean.Highways.Frontier.LRLLLRLRLRRRRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLLRLRLRRRRLRL.blank_if_entry
