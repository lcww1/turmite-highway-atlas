import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLRLLRRRLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨653,2686,10,11⟩,0x3fcffbffffffeff3f8f81e038040,⟨[.left,.left,.left,.right,.right,.left,.right,.left,.left,.right,.right,.right,.left,.left,.right,.left],by decide⟩,(1,1)⟩
def clock : Nat := 82928279945
def period : Nat := 122

def a0 : Packed := ⟨(659,2686),.east,0x10101010000000000010206060302000000010206090b08040301000105080a0a0c09050000010508090b0b0d0000000102060a0c0d000000000001020a0000000000000000010600000000000000000004000000000000000000000000000000⟩
def a64 : Packed := ⟨(661,2692),.west,0x20202020000000000030407070403010100030608090b08050502010408090b0a0c0a06000102060a0b0c0c0e0000000102090d0d0e000000000001040c0000000000000000020700000000000000000105000000000000000001000000000000⟩
def a122 : Packed := ⟨(660,2687),.east,0x10101010000000000010206060302000000010206090b08040301010105080a0a0c09050502010508090b0b0d0a06000102060a0c0d0c0e00000001020a0e0d0e000000000001060e0000000000000000040900000000000000000205000000000000000001000000000000⟩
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
end TurmiteLean.Highways.Frontier.LLLRRLRLLRRRLLRL
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLLRRRLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLLRRRLLRL.blank_if_entry
