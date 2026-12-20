import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLLRLRLRLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-692,248,9,10⟩,0xffffffffdfeff7f9fcfe0f,⟨[.left,.left,.right,.left,.right,.left,.left,.right,.left,.right,.left,.right,.left,.left,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 826762754
def period : Nat := 260

def a0 : Packed := ⟨(-687,249),.north,0x101020200000000040607060200000000000c0a060200000000000e07050200000000000e08030102020000000008020305020000000005040504020000000000000005030000⟩
def a64 : Packed := ⟨(-687,255),.north,0x20200000000020304050200000004080a090400000000000f0d07030000000000110d080200000000000f0d08020202000000000a050405020000000006050504020000000000000005030000⟩
def a128 : Packed := ⟨(-687,253),.south,0x2020101020200000002050607060200000004090d0b0602000000000f0e08050200000000110d090502020200000f0d09040405020000000a060505030100000006050605030100000000000006040000⟩
def a192 : Packed := ⟨(-687,255),.south,0x101020200000202020506050200000205080a09040000000409100e07030000000010120e080200000000120f0d0802020200000f0d0a050405020000000a060505030100000006050605030100000000000006040000⟩
def a256 : Packed := ⟨(-691,249),.south,0x1010202000002030406070602000003070a0c0a06020000050a100e07050200000010120e080301020200120f0d0802030502000f0d0a050405040200000a060505040503000006050605050603000000000006050302⟩
def a260 : Packed := ⟨(-689,251),.north,0x1010202000002030406070602000003070a0c0a06020000050a100e07050200000010120e080301020200120f0d0802030502000f0d0a050405040200000a060506050503000006050605060703000000000006050302⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a260 4 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a260 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a260 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLLRLRLRLLRL
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLRLRLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLRLRLLRL.blank_if_entry
