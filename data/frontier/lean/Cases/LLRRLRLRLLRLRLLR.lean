import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLRLLRLRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-734,-385,5,8⟩,0x73def7ffff,⟨[.left,.left,.right,.right,.left,.right,.left,.right,.left,.left,.right,.left,.right,.left,.left,.right],by decide⟩,(-1,-1)⟩
def clock : Nat := 1563033349
def period : Nat := 78

def a0 : Packed := ⟨(-731,-378),.west,0x40100000007010000000c040100000c0801000008060200070603020001020200000000000000⟩
def a64 : Packed := ⟨(-733,-382),.west,0x50100000008020000000d050100000e0b030100090c0701080a08060203070603020101020200⟩
def a78 : Packed := ⟨(-732,-379),.west,0x5020100000a040100000f070100000e0c040100090c0801080a08060203070603020101020200⟩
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
end TurmiteLean.Highways.Frontier.LLRRLRLRLLRLRLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLLRLRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLLRLRLLR.blank_if_entry
