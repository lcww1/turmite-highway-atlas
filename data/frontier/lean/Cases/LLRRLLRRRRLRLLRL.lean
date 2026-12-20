import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLRRRRLRLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-319,-43,5,6⟩,0x6fffdef,⟨[.left,.left,.right,.right,.left,.left,.right,.right,.right,.right,.left,.right,.left,.left,.right,.left],by decide⟩,(-1,-1)⟩
def clock : Nat := 178993131
def period : Nat := 66

def a0 : Packed := ⟨(-316,-39),.west,0x100000a0502000e0f080200060a08020000020202000000000000⟩
def a64 : Packed := ⟨(-316,-41),.east,0x201000b0604010f110a0502070d0f080200060a08020002020202⟩
def a66 : Packed := ⟨(-317,-40),.west,0x201000b0604010f120a0502070e0f080200060a08020002020202⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a66 2 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a66 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a66 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLRRRRLRLLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRRRRLRLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRRRRLRLLRL.blank_if_entry
