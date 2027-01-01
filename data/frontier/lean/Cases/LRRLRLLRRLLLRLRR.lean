import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLLRRLLLRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-2346,2019,8,9⟩,0x1f7f7f7fffffefee0e,⟨[.left,.right,.right,.left,.right,.left,.left,.right,.right,.left,.left,.left,.right,.left,.right,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 44455668953
def period : Nat := 212

def a0 : Packed := ⟨(-2339,2022),.west,0x1010101000000020506030100000505090a040000000a0b0b0a04000000010f0a0004000000030c0700030000000000000002000000⟩
def a64 : Packed := ⟨(-2341,2026),.west,0x10000000000000001020101010000000206080502000007070c0e070200000e11100c0602000003140d0006020000030d0800040100000000000002000000⟩
def a128 : Packed := ⟨(-2343,2024),.west,0x102020303010000020404050502000003070a0705020007070d0f080502000e11100c0604020003140d0006040200030d0800050402000000000003020100⟩
def a192 : Packed := ⟨(-2339,2022),.east,0x1010101000102020506030100020405090a04000003080b0b0a040007080e0f0a0904000e13110c0706030004170f0006040200040f0900050402000000000003020100⟩
def a212 : Packed := ⟨(-2341,2024),.west,0x1010101000102020506030100030505090a040000060a0b0b0a0400070b110f0a0904000f15130c0706030005180f0006040200040f0900050402000000000003020100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a212 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a212 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a212 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRLLRRLLLRLRR
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRLLLRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRLLLRLRR.blank_if_entry
