import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLLLRRLRRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1188,2462,10,10⟩,0xfc7f3fdfffffff7f9fc3c0f0,⟨[.left,.left,.right,.right,.right,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 30523633553
def period : Nat := 244

def a0 : Packed := ⟨(1195,2462),.west,0x10102020101000000010305060604010000010406080a09060200000607090c0b0906020000000b000e0907040100000003040e09050201000000000e0c08030000000000000c08040100000000⟩
def a64 : Packed := ⟨(1193,2468),.east,0x10101010101000000010204050504010000010305070a08040100010406080b0b0804010006070a0e0c0907040100000c02100a07040201000004050f0a050201000000000f0d08030000000000000d08040100000000⟩
def a128 : Packed := ⟨(1193,2466),.east,0x10101010101000000010305050504010000010406080a080401000206070a0d0b0804010007090c12110d09050100000c04130d0c08030100000405100c080401000000000f0d0a050000000000000d08040100000000⟩
def a192 : Packed := ⟨(1189,2468),.west,0x10102020101000000010204060604010000010305070909060200010406080b0a0805020206070a0e0c0906020007090c12120d09050100000c04130d0c08030100000405100c080401000000000f0d0a050000000000000d08040100000000⟩
def a244 : Packed := ⟨(1193,2464),.west,0x10102020101000000010305060604010000010406080a09060200020607090c0b0906020207090b100e0907040107090c13140e09050201000d05140e0c08030100000507120c08040100000000100f0c060000000000000d09060200000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a244 52 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a244 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a244 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLLLRRLRRLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLLRRLRRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLLRRLRRLLR.blank_if_entry
