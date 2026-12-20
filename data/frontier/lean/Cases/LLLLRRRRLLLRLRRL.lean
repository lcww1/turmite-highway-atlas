import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRRRLLLRLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨920,-926,7,6⟩,0x3ffffdfffb0,⟨[.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.left,.right,.left,.right,.right,.left],by decide⟩,(1,1)⟩
def clock : Nat := 976962230
def period : Nat := 122

def a0 : Packed := ⟨(921,-925),.north,0x2020303010001030b0e0a000001060f06040d0001060c03090600010300000000⟩
def a64 : Packed := ⟨(921,-923),.south,0x101010101010001060707060200030810120c000003091108060e0002080d040b0700020400000000⟩
def a122 : Packed := ⟨(922,-924),.north,0x2020303010101030b0e0a060201060f16140d0001060c1309060e0103080e050b0700020400000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a122 58 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a122 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a122 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRRRRLLLRLRRL
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRRLLLRLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRRLLLRLRRL.blank_if_entry
