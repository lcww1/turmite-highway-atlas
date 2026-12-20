import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLLRRLRRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨483,532,9,9⟩,0x1fcff7fbfdffffbf9fc0c,⟨[.left,.left,.right,.left,.right,.right,.left,.left,.right,.right,.left,.right,.right,.right,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 446428179
def period : Nat := 208

def a0 : Packed := ⟨(484,537),.east,0x202020000000000000205060000000002020206090700000104070705050700000103060b0a060000000001050e020d0000000000000b0d0000⟩
def a64 : Packed := ⟨(486,533),.east,0x2030300000002020002060800000003060404070a08000003080a0a08070800000205080d0e0900000000010610050e0000000000000c0e0000⟩
def a128 : Packed := ⟨(488,535),.east,0x2020000000002020003060403000002050503040708000000040a0704070a080000040a0c0a080708000206080a0e0e0900000203030711050e0000000000000c0e0000⟩
def a192 : Packed := ⟨(486,539),.east,0x202020200000000000205040200000002020205060403000104070704040708000103060b0a06070a080001050e120d0807080002070b0d0f0e0900000203030711050e0000000000000c0e0000⟩
def a208 : Packed := ⟨(486,539),.east,0x202020200000000000205060501000002020206090704000104070705050708000103060b0a06070a080001050e120d0807080002070b0d0f0e0900000203030711050e0000000000000c0e0000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a208 16 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a208 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a208 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRRLLRRLRRRLL
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLLRRLRRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLLRRLRRRLL.blank_if_entry
