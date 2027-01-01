import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLRLRLLRRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨832,-1476,6,8⟩,0x3dfffefbefff,⟨[.left,.left,.left,.left,.right,.left,.right,.left,.right,.left,.left,.right,.right,.right,.left,.right],by decide⟩,(1,-1)⟩
def clock : Nat := 16020997566
def period : Nat := 118

def a0 : Packed := ⟨(833,-1469),.south,0x2060c050002040a030300020800010c00040d0e0a00000409080a00000002060900000000030302000000000000⟩
def a64 : Packed := ⟨(835,-1475),.north,0x2070e060002050b040402040a02010c020810100b0002080b090b00020202080b00000001060704000002020202⟩
def a118 : Packed := ⟨(834,-1470),.south,0x3080e060002060c050502040a03030d020810110c00040d0e0a0c000409080a0c00000206090704000003030202⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a118 54 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a118 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a118 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLRLRLLRRRLR
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLRLLRRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLRLLRRRLR.blank_if_entry
