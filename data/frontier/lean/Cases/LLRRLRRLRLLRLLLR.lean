import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRLRLLRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨326,277,9,7⟩,0x7ffffffffffffffc,⟨[.left,.left,.right,.right,.left,.right,.right,.left,.right,.left,.left,.right,.left,.left,.left,.right],by decide⟩,(0,2)⟩
def clock : Nat := 250727906
def period : Nat := 156

def a0 : Packed := ⟨(331,277),.north,0x101010100000000010204040100000001030607050201010102060b0d0a0604010104070c0f0b080000⟩
def a64 : Packed := ⟨(329,281),.north,0x1010101000000000001040402010000000002050806020100000204080a070402010204070d110e0804010205080e120e090000⟩
def a128 : Packed := ⟨(333,279),.south,0x1010202000000000102040504020101010204080c0a0604010103060b0e0b0806020205080d110e0906020205080e120e090000⟩
def a156 : Packed := ⟨(331,279),.north,0x101010100000000010204040100000001030607050201010102060b0d0a0604010104070c0f0b0806020205080e120e0906020205080e120e090000⟩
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
end TurmiteLean.Highways.Frontier.LLRRLRRLRLLRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLRLLRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLRLLRLLLR.blank_if_entry
