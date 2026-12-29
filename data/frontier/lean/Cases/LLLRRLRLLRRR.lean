import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLRLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-521,110,10,9⟩,0xff7ffffffdff1fc7f0fc1e,⟨[.left,.left,.left,.right,.right,.left,.right,.left,.left,.right,.right,.right],by decide⟩,(-1,1)⟩
def clock : Nat := 590547904
def period : Nat := 122

def a0 : Packed := ⟨(-518,110),.north,0x10102020000000000010205060503000001020408090908040200000700000a0b09070200000000000b0a0b070200000000010b00080402000000000001090503000000000000000504010000⟩
def a64 : Packed := ⟨(-518,112),.south,0x101010100000000000102050502010000000102060808060201010204090a090a090601000700010b0b0a0b0601000000010c0a0c080301000000020c000804020000000000020a0503000000000000000605010000⟩
def a122 : Packed := ⟨(-519,111),.north,0x1010202000000000001020506050300010102040809090804020205070c0c0a0b090702000902020c0b0a0b0702000000010d0b0c080402000000020c010905030000000000020a0504010000000000000605020100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a122 58 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a122 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a122 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLRLLRRR
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLLRRR.blank_if_entry
