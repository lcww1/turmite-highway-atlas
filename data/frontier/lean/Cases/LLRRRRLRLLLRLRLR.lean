import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRRLRLLLRLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨320,449,9,7⟩,0x7ffffffffffc7e06,⟨[.left,.left,.right,.right,.right,.right,.left,.right,.left,.left,.left,.right,.left,.right,.left,.right],by decide⟩,(0,2)⟩
def clock : Nat := 590845310
def period : Nat := 156

def a0 : Packed := ⟨(321,449),.north,0x10102020000000001040706040200000001060a0a08050200000000000c0c08040200000000000000080500⟩
def a64 : Packed := ⟨(327,455),.north,0x10203020101000000010405060704010000020709090a0601000002070b0b0a070200000000000c0c09050200000000000000090600⟩
def a128 : Packed := ⟨(327,453),.south,0x10101010000000001030504020100000001040708070401000002080b0b0c0803010002080c0d0d0b0804010000000d0d0b0a06010000000000000a0700⟩
def a156 : Packed := ⟨(321,451),.north,0x10102020000000001040706040200000001060a0a080502000002080c0c0c0804020002080c0d0d0b0805020000000d0d0b0a07020000000000000a0700⟩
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
end TurmiteLean.Highways.Frontier.LLRRRRLRLLLRLRLR
#print axioms TurmiteLean.Highways.Frontier.LLRRRRLRLLLRLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRRLRLLLRLRLR.blank_if_entry
