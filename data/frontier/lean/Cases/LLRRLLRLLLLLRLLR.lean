import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLRLLLLLRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-350,66,10,10⟩,0xfc7f3fdffffffe7d8f8360c0,⟨[.left,.left,.right,.right,.left,.left,.right,.left,.left,.left,.left,.left,.right,.left,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 144267524
def period : Nat := 156

def a0 : Packed := ⟨(-344,66),.north,0x101010100000000000103070601000000000205090b060100000102060e0f060201000000090c000a0200000000000005090301000000000000010600000000000000000503000000000000⟩
def a64 : Packed := ⟨(-344,70),.north,0x101010100000000000103070601000000000205090b060100000002070b0c070201000102061012080301000000090c020e04000000000000050a0401000000000000020700000000000000000604000000000000⟩
def a128 : Packed := ⟨(-342,70),.north,0x101010100000000000103070601000000000205090b060100000002060e0f060201000002070c100a02010001020611140903010000000a0d030f04000000000000060b0401000000000000020700000000000000000604000000000000⟩
def a156 : Packed := ⟨(-346,68),.north,0x101010100000000000103070601000000000205090b060100010102060e0f060201010205090c100a02010002040813150903010000000a0d031106000000000000060b0503010000000000020700010100000000000604000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a156 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a156 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a156 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLRLLLLLRLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRLLLLLRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRLLLLLRLLR.blank_if_entry
