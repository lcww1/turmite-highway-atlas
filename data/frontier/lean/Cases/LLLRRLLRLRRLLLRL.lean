import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLLRLRRLLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨322,-164,9,7⟩,0x603c1feffffffdfc,⟨[.left,.left,.left,.right,.right,.left,.left,.right,.left,.right,.right,.left,.left,.left,.right,.left],by decide⟩,(1,-1)⟩
def clock : Nat := 291192832
def period : Nat := 106

def a0 : Packed := ⟨(324,-160),.south,0x1000000000000000001050e00000000000001050c0f0f090500000105090d09040301000102070703020000000001010101000000000000000000000000⟩
def a64 : Packed := ⟨(328,-160),.south,0x1000000000000000002060e00000000000002080e0f0f0a06000003090c0e090505020003080d0904030101000107070302000000000101010100000000⟩
def a106 : Packed := ⟨(325,-161),.south,0x102000000000000000105090f000000000001050e1210100a060001050c0f0f090505020105090d0904030101010207070302000000000101010100000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a106 42 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a106 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a106 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLLRLRRLLLRL
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLRLRRLLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLRLRRLLLRL.blank_if_entry
