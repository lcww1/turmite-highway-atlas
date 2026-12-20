import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLRLRLLLRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨279,507,8,8⟩,0xffffffffffff0703,⟨[.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.right,.left,.left,.left,.right],by decide⟩,(1,1)⟩
def clock : Nat := 701978201
def period : Nat := 170

def a0 : Packed := ⟨(279,508),.east,0x20202020200000204080808080002040a0d0f0f0c0002080d010304010002080d0104050800000000000105070000000000000206⟩
def a64 : Packed := ⟨(281,512),.east,0x404040402000004070d0d0a080004080d12130f0c00040a0f030406020002080d0105070900000000000206080000000000000307⟩
def a128 : Packed := ⟨(283,512),.west,0x101000000020204060705020204090a0e0f0b0802080c1013130f0c02080d110404060202040a0f0105070900000000000206080000000000000307⟩
def a170 : Packed := ⟨(280,509),.east,0x20202020202000204080808080402040a0d0f0f0c0902080d111314110d02080d110405080302040a0f0105070a00000000000206080000000000000307⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a170 42 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a170 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a170 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLRLRLLLRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLRLLLRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLRLLLRLLLR.blank_if_entry
