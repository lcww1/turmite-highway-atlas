import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLLRRRLRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨607,-40,8,8⟩,0xfefffffefefef8f8,⟨[.left,.left,.right,.right,.left,.left,.left,.right,.right,.right,.left,.right,.left,.left,.left,.right],by decide⟩,(2,0)⟩
def clock : Nat := 1511348527
def period : Nat := 172

def a0 : Packed := ⟨(608,-37),.east,0x101000000000001020405000000010207080a00000102070b0f00000001050b0e0400000001050a0f000000000102060000000000000101000000⟩
def a64 : Packed := ⟨(612,-37),.west,0x2020000000101020406060000010506090a0b000002060c0f11000001030810120500000102070d10000000000102060000000000000101000000⟩
def a128 : Packed := ⟨(612,-39),.west,0x101020200000001020405060600010207080a0b0b0001060a0e1112000002070b131506000002040a0f11010000010305070000000001010202000000⟩
def a172 : Packed := ⟨(610,-37),.east,0x101020200000001020405060600010207080a0b0b0102070b0f12120001050b0e1416060001050a0f1011010001020608080000000001010202000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a172 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a172 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a172 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLLRRRLRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLRRRLRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLRRRLRLLLR.blank_if_entry
