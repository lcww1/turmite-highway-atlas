import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRLRRLRLLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨2318,1345,9,9⟩,0x1f0fc7f3f9feffff1f86c,⟨[.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.right,.left,.left,.right,.right,.left],by decide⟩,(2,2)⟩
def clock : Nat := 83040428816
def period : Nat := 312

def a0 : Packed := ⟨(2318,1348),.north,0x20202020000000001030a0a040000000001060c02000800000002070b01090307000002060c00050000000000040b0105000000000001000e040000⟩
def a64 : Packed := ⟨(2324,1352),.north,0x1010101000000000002080703020000000004090f0d050000000004090f060209000000030a0d020a0408000003070c00050000000000040b0105000000000001000e040000⟩
def a128 : Packed := ⟨(2322,1346),.south,0x20202020000000001030a0a040200000001060c110d0500000002070b10060209000002070d10040a04080001060b1002050000000102060c0105000000000102000e040000⟩
def a192 : Packed := ⟨(2322,1348),.south,0x1010101000000000001060603020000000002070e0c050200000002070e140e0500000002080d12080309000002080e11070c04080001060c1204060000000102070e0306000000000102000f050000⟩
def a256 : Packed := ⟨(2322,1352),.south,0x2020202000000000002090803020000000004090f0f080300000004090f171207000000030a0f130a0509000003091014090d04080001070d1306070000000102070e0407000000000102000f050000⟩
def a312 : Packed := ⟨(2320,1350),.north,0x20202020000000001030a0a040200000001060c12100803000002070b11191307000002060c10150d06090000040b11150b0e04080001070e1407080000000102070f0507000000000102000f050000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a312 56 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a312 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a312 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRRLRRLRLLRRL
#print axioms TurmiteLean.Highways.Frontier.LLLLRRLRRLRLLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRLRRLRLLRRL.blank_if_entry
