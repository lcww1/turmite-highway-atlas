import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLLRLRLRRLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨358,-288,11,8⟩,0x781f9ff3feffdffffffff,⟨[.left,.right,.left,.left,.left,.right,.left,.right,.left,.right,.right,.left,.left,.right,.right,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 143494113
def period : Nat := 212

def a0 : Packed := ⟨(359,-282),.east,0x40b0b0b00000000000003060a0d0f0a0000000002050606090b060000000103050505050503000000010303030302020300000000010101010000010100000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(363,-284),.west,0x50c0d0d00000000000005080c13130b00000000040908080d0e070000000105080707060805000000010304040403040500000000010101010000010100000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(363,-284),.west,0x50c0d0d00000000000005080c13130b00000000040b0b0b0f0e0700000001060a0c0f0a0805000001030505080b06040500000102020203040200010100000000000001010000000000000000000000000000⟩
def a192 : Packed := ⟨(359,-284),.west,0x50c0d0d00000000000005080c13130b00000101040b0b0b0f0f0800000203060a0d0f0a0a06000002050606090b06050600010305050505050301020101030303030202030200000001010101000001010000⟩
def a212 : Packed := ⟨(361,-284),.east,0x50c0d0d00000000000005080c13130b00000101040b0b0b0f0f0800000203060a0d0f0a0b07000002050606090b06070800010305050505050303050201030303030202030303020001010101000001010101⟩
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
end TurmiteLean.Highways.Frontier.LRLLLRLRLRRLLRRR
#print axioms TurmiteLean.Highways.Frontier.LRLLLRLRLRRLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLLRLRLRRLLRRR.blank_if_entry
