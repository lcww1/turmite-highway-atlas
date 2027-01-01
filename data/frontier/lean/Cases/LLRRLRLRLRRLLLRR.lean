import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLRLRRLLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1344,988,9,14⟩,0x1fffffffffffffffbfcfe7f7f7f0c060,⟨[.left,.left,.right,.right,.left,.right,.left,.right,.left,.right,.right,.left,.left,.left,.right,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 13430500224
def period : Nat := 288

def a0 : Packed := ⟨(-1336,990),.north,0x101010000000000000404020100000000000606050201000000000808070502010000000b0b09070502010000000d0c09060401000000000d09060502000000000b060404020000000c090604020000000d0a06060501000000000005040000000000000005020000000000⟩
def a64 : Packed := ⟨(-1340,994),.north,0x102020000000000000405040200000000000607060302000000000809080503020000000b0c0b080604020000000e0e0b070502000000000e0c080502000000000d090504020000000e0d0804020000000e0c09080501000000000007060000000000000006030000000000⟩
def a128 : Packed := ⟨(-1342,996),.south,0x10101010000000000020404020100000000050606050201000000070808070502010000090b0b0906030000000c0d0d0c0804020000000e0e0d090502000000000e0c080502000000000d090504020000000e0d0804020000000e0c09080501000000000007060000000000000006030000000000⟩
def a192 : Packed := ⟨(-1340,996),.north,0x10102020000000000020405040200000000050607060302000000070809080503020000090b0c0b09070402000c0d0e0e0d09050200000e0e0e0b0603010000000e0c090603010000000d090505040100000e0d0804020101000e0c09080501000000000007060000000000000006030000000000⟩
def a256 : Packed := ⟨(-1342,996),.south,0x10101010000000001020404020100000002050606050201000005070808070502010007090b0b0907050100090c0d0d0c090502000c0d0e0e0d09050200000e0e0e0b0603010000000e0c090603010000000d090505040100000e0d0804020101000e0c09080501000000000007060000000000000006030000000000⟩
def a288 : Packed := ⟨(-1338,992),.north,0x10101010000000001020404020100000002050606050201000005070808070502010007090b0b0907050201090c0d0d0c090604010c0d0e0e0d09060502000e0e0e0b0604040200000e0c090604020000000d0a0606050100000e0e0905040201000e0c09080502010000000007060000000000000006030000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a288 32 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a288 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a288 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLRLRRLLLRR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLRRLLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLRRLLLRR.blank_if_entry
