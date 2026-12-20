import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLRLLLRRLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨184,438,9,11⟩,0x7e3f9fcfe7f3f0f81c0f01c03,⟨[.left,.left,.right,.right,.left,.left,.right,.left,.left,.left,.right,.right,.left,.right,.right,.left],by decide⟩,(2,2)⟩
def clock : Nat := 211356380
def period : Nat := 184

def a0 : Packed := ⟨(184,438),.north,0x1010101010000000001040406060000000000050b0a090000000000050b0d00000000000104050d00000000000001020a0000000000000001070a0000000000000003050b0000000000000000090b⟩
def a64 : Packed := ⟨(190,446),.north,0x1010101000000000001040402010100000001050907070600000001020a100b090000000001070e0f00000000000104070f00000000000002040b0000000000000102080b0000000000000003060c00000000000000000a0c⟩
def a128 : Packed := ⟨(188,448),.north,0x1010101000000000001040404030000000000050b08040201000000050b0c09080600000104050c110b090000010102080e0f00000000000104070f00000000000002040b0000000000000102080b0000000000000003060c00000000000000000a0c⟩
def a184 : Packed := ⟨(186,440),.north,0x1010101010100000001040406060201000000050b0a090703000000050b0d0c0c0800000104050d120c0a00000101020a1110000000000001070a0f00000000000003050b0000000000000103090b0000000000000004070c00000000000000000a0c⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a184 56 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a184 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a184 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLRLLLRRLRRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRLLLRRLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRLLLRRLRRL.blank_if_entry
