import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLLLLLRRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1323,243,9,9⟩,0x1f8fe7fbffffff3f8fc30,⟨[.left,.left,.right,.right,.left,.right,.left,.left,.left,.left,.left,.right,.right,.right,.left,.right],by decide⟩,(1,1)⟩
def clock : Nat := 5547850199
def period : Nat := 78

def a0 : Packed := ⟨(1324,245),.east,0x1010101000000000001050502010000000001060b08030100000001030a000b050201000001040c030d060000000001050d030d000000000002060e0400000000000100000000⟩
def a64 : Packed := ⟨(1328,249),.west,0x1010101000000000001050502010000000001060b07030100000001030a0f0a040100000001040c020c050201000001050d030d060000000002060e040e000000000104070f0500000000010200000000⟩
def a78 : Packed := ⟨(1325,246),.east,0x1010101000000000001050502010000000001060b08030100000001030a100b050201010001040c030d060402000001050d030d070000000002060e040e000000000104070f0500000000010200000000⟩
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
end TurmiteLean.Highways.Frontier.LLRRLRLLLLLRRRLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLLLLRRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLLLLRRRLR.blank_if_entry
