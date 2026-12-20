import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLRLRLLLRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨124,-477,7,6⟩,0x3e7cf9fbffe,⟨[.left,.left,.left,.left,.right,.left,.right,.left,.right,.left,.left,.left,.right,.left,.left,.left],by decide⟩,(1,-1)⟩
def clock : Nat := 683114472
def period : Nat := 142

def a0 : Packed := ⟨(124,-476),.south,0x20c0a0c000000020d040200000002080c0c0000000004060606000000000101010100000000000000⟩
def a64 : Packed := ⟨(128,-474),.north,0x2050d0a0c00000209130502000002090e0d0c0000020609070707000003030202020200000000000000⟩
def a128 : Packed := ⟨(128,-476),.north,0x205100e0d0000020c1a0c050000020d14120f000002080c0a0907000004050403020200000101000000⟩
def a142 : Packed := ⟨(125,-477),.south,0x205100e0d0000020c1a0c050000020d14120f000002080c0c0b07000004060606040200000101010100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a142 14 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a142 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a142 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLRLRLLLRLLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLRLLLRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLRLLLRLLL.blank_if_entry
