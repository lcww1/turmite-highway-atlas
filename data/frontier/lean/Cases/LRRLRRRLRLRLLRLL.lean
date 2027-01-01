import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRRRLRLRLLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-3358,407,10,13⟩,0x3f1fcff3fcff3fcff3ffffffcd830040,⟨[.left,.right,.right,.left,.right,.right,.right,.left,.right,.left,.right,.left,.left,.right,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 77467903099
def period : Nat := 204

def a0 : Packed := ⟨(-3352,407),.east,0x10101010000000003040202030100000000090703030201000000000c0906030201000000000d0b07030201000000000b070503020100000e0d0a050205040000000b090905030604000000000003060003030000000000030600000000000000000003000000000000⟩
def a64 : Packed := ⟨(-3354,415),.east,0x102020101010000000004070504050200000000090807070502000000000c0a08050301000000000d0c09040201000000000b080805020100000f0f0c060306040000000c0b0b06030604000000000004070003030000000000040700000000000000000004000000000000⟩
def a128 : Packed := ⟨(-3356,413),.east,0x101010100000001030402020301000000040a09050503010000000a0d0b080503010000000e0d0a060302010000000e0d0a050202020000000b090905030402000f0f0c060306050201000c0b0b06030604000000000004070003030000000000040700000000000000000004000000000000⟩
def a192 : Packed := ⟨(-3356,413),.east,0x101010100000001030402020301000001040907030302010000040a0c090603020100000a0e0d0b0703020100000e0e0b070503020100000e0d0a050204040000000b090905030503000f0f0c060306050201000c0b0b06030604000000000004070003030000000000040700000000000000000004000000000000⟩
def a204 : Packed := ⟨(-3354,409),.east,0x101010100000001030402020301000001040907030302010000040a0c090603020100000a0e0d0b0703020100000e0e0b070503020100000e0d0a050205040000000b090905030604000f0f0c060306050303010c0b0b06030605010101000004070003040000000000040700000000000000000004000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a204 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a204 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a204 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRRRLRLRLLRLL
#print axioms TurmiteLean.Highways.Frontier.LRRLRRRLRLRLLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRRRLRLRLLRLL.blank_if_entry
