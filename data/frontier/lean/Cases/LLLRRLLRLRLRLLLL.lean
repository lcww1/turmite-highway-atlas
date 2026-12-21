import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLLRLRLRLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-511,-471,6,7⟩,0x38fffffffff,⟨[.left,.left,.left,.right,.right,.left,.left,.right,.left,.right,.left,.right,.left,.left,.left,.left],by decide⟩,(-1,-1)⟩
def clock : Nat := 1281859463
def period : Nat := 114

def a0 : Packed := ⟨(-506,-469),.west,0x70b050000000b020905010001050e050100080c0c050100040404050100010101010100000000000000⟩
def a64 : Packed := ⟨(-506,-467),.east,0x80d060000000d060b05010002070f080300090d110c030005070b0b0300010303030300000000000000⟩
def a114 : Packed := ⟨(-507,-470),.west,0x80d060000000e070b050201040b120905010a11150e050105080c0c0501020404040501010101010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a114 50 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a114 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a114 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLLRLRLRLLLL
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLRLRLRLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLRLRLRLLLL.blank_if_entry
