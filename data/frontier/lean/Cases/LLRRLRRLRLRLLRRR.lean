import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRLRLRLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-252,246,8,7⟩,0xfffffffffffe60,⟨[.left,.left,.right,.right,.left,.right,.right,.left,.right,.left,.right,.left,.left,.right,.right,.right],by decide⟩,(0,2)⟩
def clock : Nat := 180007950
def period : Nat := 132

def a0 : Packed := ⟨(-245,247),.north,0x101010100000001020404010000010407070502000103090d0b07040000050d0000000000⟩
def a64 : Packed := ⟨(-249,249),.north,0x101010100000001020404020100010205060605020101040a0b0807040102060d0f0b08050000060e0000000000⟩
def a128 : Packed := ⟨(-247,249),.north,0x101010100000001020404010000010407070502000102080d0b07040201040d110c08050202060e110c08050000060e0000000000⟩
def a132 : Packed := ⟨(-245,249),.north,0x101010100000001020404010000010407070502000103090d0b07040202050d110c08050202060e110c08050000060e0000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a132 4 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a132 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a132 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRRLRLRLLRRR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLRLRLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLRLRLLRRR.blank_if_entry
