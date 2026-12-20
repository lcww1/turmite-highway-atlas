import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLRRRRLRRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨482,136,9,9⟩,0x1f8fe7fbffffffbe0f030,⟨[.left,.left,.left,.left,.right,.left,.right,.right,.right,.right,.left,.right,.right,.left,.left,.right],by decide⟩,(1,1)⟩
def clock : Nat := 651444239
def period : Nat := 138

def a0 : Packed := ⟨(482,139),.east,0x2020202000000000002070605040202000002080c08070806030002060c0e0a0c0d090000030800020e0100000000040b0400000000000000040e000000000000000200000000⟩
def a64 : Packed := ⟨(488,141),.west,0x2020202000000000002070605040202000003090d0a090a080300030810120d10100a0000040b0405100201000000040e0700000000000002070f000000000000020400000000⟩
def a128 : Packed := ⟨(484,141),.west,0x2020202000000000002070605040202000002080c08070704020002060c0e0a0b0b080300030810120e11100a0000040b0405100201000000040e0700000000000002070f000000000000020400000000⟩
def a138 : Packed := ⟨(483,140),.east,0x2020202000000000002070605040202000002080c08070806030002060c0e0a0c0d090400030810120e11100b0000040b0405100201000000040e0700000000000002070f000000000000020400000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a138 10 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a138 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a138 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLRRRRLRRLLR
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRRRRLRRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRRRRLRRLLR.blank_if_entry
