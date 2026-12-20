import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLRRLLLLRRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨47,368,10,8⟩,0xfe3fcffbfeffdf73c030,⟨[.left,.left,.left,.right,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left,.left,.right],by decide⟩,(2,2)⟩
def clock : Nat := 163986545
def period : Nat := 220

def a0 : Packed := ⟨(47,370),.east,0x303030300000000000004090704020200000000040b0d08060603000001050b00000a0704000001040a010000000000000000060f00000000⟩
def a64 : Packed := ⟨(53,374),.east,0x202020200000000000002060502000000000000020608050403000000000203070b0806030200000001050b0d0a080704000001050b00000b0805000001040a010000000000000000060f00000000⟩
def a128 : Packed := ⟨(53,370),.east,0x20202020000000000000206060301000000000003080a0705030000000003070b0d0906030200000105090d0e0a080704000104081003000b0805000002060f050000000000000000071000000000⟩
def a192 : Packed := ⟨(53,372),.west,0x303020200000000000004080603010000000000040a0c08050300000001050a0e100a0603020001040910130f0a0807040002060f1503000b08050000020710050000000000000000071000000000⟩
def a220 : Packed := ⟨(49,372),.east,0x303030300000000000004090704020202000000040b0d08060603010001050b10100a0704030001040a11130f0a0807040002060f1503000b08050000020710050000000000000000071000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a220 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a220 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a220 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLRRLLLLRRLLR
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRLLLLRRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRLLLLRRLLR.blank_if_entry
