import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLRRLRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨670,-45,10,6⟩,0xffbfffffffff034,⟨[.left,.left,.left,.right,.left,.right,.right,.left,.right,.left,.right,.right],by decide⟩,(1,1)⟩
def clock : Nat := 455285235
def period : Nat := 122

def a0 : Packed := ⟨(672,-45),.east,0x303020200020202020106090504000206050407080a0b08000207090609000b0000000000000a0800020000⟩
def a64 : Packed := ⟨(678,-43),.east,0x30302020000000000010609050403000202020405090b08060002070605080a0d0e090002080a0609020d0000000000000a0800030000⟩
def a122 : Packed := ⟨(673,-44),.east,0x303020200020202020106090504030206050407080a0b080602070906090c0b0e0e090205090a080b020e0000000000000b0900030000⟩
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
end TurmiteLean.Highways.Frontier.LLLRLRRLRLRR
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRLRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRLRLRR.blank_if_entry
