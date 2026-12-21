import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLRRRLRLLRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨858,140,11,8⟩,0xfd9ff3fdfffffdffbfc008,⟨[.left,.left,.left,.right,.left,.right,.right,.right,.left,.right,.left,.left,.right,.left,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 2048480621
def period : Nat := 224

def a0 : Packed := ⟨(861,140),.west,0x2020303000000000000020609070402030300000002080a09050609030000000104080b0e0b07060000000104080b000f000000000000000000000f000000⟩
def a64 : Packed := ⟨(867,144),.east,0x202010102020000000001030604040602000000000105090c0905020303000002060a0d0c050609030000020305090c0f0b07060000000104080b01100000000000000000000010000000⟩
def a128 : Packed := ⟨(867,144),.east,0x303010103030000000002040705050803000202000206090d0a06040506020003070a0d0c05090f0600000304060a0d100d0b080000000205090c02110000000000000000000010000000⟩
def a192 : Packed := ⟨(865,146),.west,0x2020202000000000000020609060301030300000002080a09050508030002020104080b0d0a06040506020104080b0d0c05090f0600020605060a0d100d0b080002020205090c02110000000000000000000010000000⟩
def a224 : Packed := ⟨(863,142),.west,0x2020303000000000000020609070402030300000002080a09050609030002020104080b0e0b07060606020104080b100f060b100600020605070d0f110d0b0800020202060a0c02110000000000000000000010000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a224 32 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a224 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a224 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLRRRLRLLRLRR
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRRLRLLRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRRLRLLRLRR.blank_if_entry
