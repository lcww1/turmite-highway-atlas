import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRLRRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-59,764,6,7⟩,0x3ffdfffffdc,⟨[.left,.left,.right,.right,.left,.right,.right,.left,.right,.right,.right,.left],by decide⟩,(-1,1)⟩
def clock : Nat := 1640949341
def period : Nat := 78

def a0 : Packed := ⟨(-57,764),.east,0x10202010100000505040100090b08040100040208040100040906030100000704010000⟩
def a64 : Packed := ⟨(-57,768),.east,0x1010202000002040504020000090b0703000a100e080300060409060200050a07040100000805020000⟩
def a78 : Packed := ⟨(-58,765),.east,0x1010202010102040505040100090b0804010a100e080401060409060301050a07040101000805020000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a78 14 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a78 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a78 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRRLRRRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLRRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLRRRL.blank_if_entry
