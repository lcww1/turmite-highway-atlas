import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLRLRRLRRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨520,-23,8,10⟩,0x6070f8f8fefefffffffc,⟨[.left,.left,.right,.left,.right,.right,.left,.right,.left,.right,.right,.left,.right,.right,.right,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 291328181
def period : Nat := 192

def a0 : Packed := ⟨(521,-18),.east,0x20300000000000002040800000000000205060000000000020202090c000000000002090b000000000002050502000000000001010000000000000000000000000000000000⟩
def a64 : Packed := ⟨(521,-20),.west,0x20200000000000002050400000000000103050900000000010306070000000002060402090d0000020302040d0e0000000003060a0802000000020202020000000000000000000000000000000000⟩
def a128 : Packed := ⟨(527,-20),.east,0x20200000000000002050400000000000103050900000000010408080000000002080703090d0001040605050d0e0001020207080a0902000002070503050200000204030102020000000101000000⟩
def a192 : Packed := ⟨(523,-20),.east,0x202000000000000020504000000000002040509000000020305090800000002040808050a0d000205060607101000020202090c100d03000002090b08070300000205050202020000000101000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a192 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a192 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRRLRLRRLRRRR
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLRRLRRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLRRLRRRR.blank_if_entry
