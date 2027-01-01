import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLRLLRRRRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1650,-249,9,13⟩,0x7fffffdfeffffffdfe7f0f87c1c06,⟨[.left,.left,.right,.left,.right,.right,.left,.right,.left,.left,.right,.right,.right,.right,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 10137559466
def period : Nat := 224

def a0 : Packed := ⟨(-1645,-245),.north,0x202000000000000000502000000000000000602020200000000090705050200000000090706030100000000000604030100000000000006060202020000000000000605020000000000000804020000000000000003020000000000000000000000⟩
def a64 : Packed := ⟨(-1643,-241),.north,0x2020000000000000005020000000000000006020202000000000a08050502000000000a0806040201010000000705060503040200000007090506070200000000000707040100000000000905030100000000000004050200000000000000020200⟩
def a128 : Packed := ⟨(-1647,-243),.north,0x202020200000000000205050200000000000007060202020000000009070505020000000a09070603010000000a0806040302010000000705060705040200000007090708070200000000000808040100000000000905030100000000000004050200000000000000020200⟩
def a192 : Packed := ⟨(-1647,-241),.south,0x20200000000020304050200000000020608060202020000000709070505020000000a090706020000000a0a080604020000000a0807050605010000000705070906040200000007090708070200000000000808040100000000000905030100000000000004050200000000000000020200⟩
def a224 : Packed := ⟨(-1647,-243),.north,0x20200000000020304050200000000020608060202020000000709070505020000000a090706030100000a0a080604030100000a0807050606020202000705070907060502000007090709080402000000000809050302000000000905040200000000000004050200000000000000020200⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a224 32 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a224 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a224 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRRLRLLRRRRRL
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLLRRRRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLLRRRRRL.blank_if_entry
