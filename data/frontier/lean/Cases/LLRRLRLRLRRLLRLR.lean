import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLRLRRLLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨19,-714,8,7⟩,0x18fcffffff7f7f,⟨[.left,.left,.right,.right,.left,.right,.left,.right,.left,.right,.right,.left,.left,.right,.left,.right],by decide⟩,(-1,-1)⟩
def clock : Nat := 997191643
def period : Nat := 94

def a0 : Packed := ⟨(26,-709),.west,0xa03000000080b0e0d070200000a07090a080401000707060504040100020404020101010000010101000000000000000000000000⟩
def a64 : Packed := ⟨(22,-711),.west,0xb04000000090c10100a0300000b080b0e0d0702010707060908070401020405050303040100010202010101010000000000000000⟩
def a94 : Packed := ⟨(25,-710),.west,0xb04000000090c10100a0300000c080b0e0d070201090a07090a080401030707060504040100020404020101010001010101000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a94 30 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a94 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a94 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLRLRRLLRLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLRRLLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLRRLLRLR.blank_if_entry
