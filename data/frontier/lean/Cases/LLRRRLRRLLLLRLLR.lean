import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLRRLLLLRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨469,93,10,12⟩,0xf03e0fc3f8ff3feffdff7fc7f1f41c,⟨[.left,.left,.right,.right,.right,.left,.right,.right,.left,.left,.left,.left,.right,.left,.left,.right],by decide⟩,(2,2)⟩
def clock : Nat := 270611441
def period : Nat := 212

def a0 : Packed := ⟨(469,94),.east,0x2020101000000000000030604020100000000000306070603010000000003060709080401000000030708090a09050100000205090a090a0a0700000002070b0a090a0c0000000104080b0c0b0c0000000101030a0e000d000000000003070b0000⟩
def a64 : Packed := ⟨(475,98),.west,0x1010101000000000000010405030100000000000104080703010000000001040709080401000000010508090a09050100000105090a090a0a070200010406090a090a0c0900010102070b0a090b0d0000000104080b0c0c0d0000000101030a0e000e000000000003070b0000⟩
def a128 : Packed := ⟨(477,102),.east,0x202010100000000000002060503010000000000020508080401000000000205080a090501000000010609090a0a0702000001050a0a090a0c0902000104070a0a090b0d0900010102080c0b0b0d0e00000002060b0d0d0e0e0000000203060d0f000e000000000004090c0000⟩
def a192 : Packed := ⟨(475,96),.east,0x2020101000000000000030604020100000000000306070603010000000003060709080401000000030708090a09050100000205090a090a0a0702000002070b0a090a0c0902000104080b0a090b0d0900010102090c0b0b0d0e00000002060b0d0d0e0e0000000203060d0f000e000000000004090c0000⟩
def a212 : Packed := ⟨(471,96),.east,0x2020101000000000000030604020100000000000306070603010000000003060709080401000000030708090a09050100000205090a090a0a0702000002070b0a090a0c0902000104080b0c0b0c0e09000101030a0e0e0d0e0e00000003070b0e0e0e0e0000000203060d0f000e000000000004090c0000⟩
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
end TurmiteLean.Highways.Frontier.LLRRRLRRLLLLRLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLLLLRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLLLLRLLR.blank_if_entry
