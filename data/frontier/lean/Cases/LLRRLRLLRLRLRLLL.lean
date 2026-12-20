import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLLRLRLRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-49,-451,11,10⟩,0x1803b0ff9ffbff9ff7feffcff8ff,⟨[.left,.left,.right,.right,.left,.right,.left,.left,.right,.left,.right,.left,.right,.left,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 239280107
def period : Nat := 252

def a0 : Packed := ⟨(-40,-443),.west,0x101000000000000000000000100000502000000000c0d0a0d0f0b05010000000809090a0f0e070200000007090606070c0c040000000000040405070b050000000001020405030304010000000000020201010101000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-46,-447),.west,0x202000000000000000000020402000502000000000d100e11110b05010000000a0d0e0f110e0702000000080b0909080c0d060100000000040406080d070100000001020405040404010000000000020201010101000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-44,-445),.east,0x202000000000000000000020402000603000000000d100e11110d07020100000a0d0e0f110f0a04020100080b0909080c0f0a0401000000040406080e0c0602000001020405040508060200000000020201020404010000000000000001010101000000000000000000000000⟩
def a192 : Packed := ⟨(-42,-449),.east,0x202000000000000000000020402000603000000000d100e11110e08020100000a0d0e0f11100b05020100080b0909080c0f0b0501000000040406080f0e070200000102040505060c0c040000000002030304070b050000000000010204030304010000000000010101010101⟩
def a252 : Packed := ⟨(-42,-445),.west,0x202000000000000000000020402000603000000000d100e11110e08020100000a0d101011100b05020100080b0c0d0a0d0f0b05010000000809090a0f0e070200000207090606070c0c040000010306040405070b050000000101020405030304010000000000020201010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a252 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a252 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a252 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLLRLRLRLLL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLRLRLRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLRLRLRLLL.blank_if_entry
