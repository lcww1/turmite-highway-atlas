import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLRRLRLRLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨127,475,7,15⟩,0x1e3e7cfdfbf7efdfbffffcf8f06,⟨[.left,.left,.right,.right,.right,.left,.right,.right,.left,.right,.left,.right,.left,.right,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 441958489
def period : Nat := 252

def a0 : Packed := ⟨(127,480),.east,0x101010000000001040402000000010407080000000104080f0000000104080c0000000104070a0000000104070a0000000104060809000001040606080000010206080000000001050a000000000104080000000000020600⟩
def a64 : Packed := ⟨(129,478),.west,0x202010000000003060402000000030607080000000306080f0000000306080c0000000306070a0000000306070a000000030606080a000003070707090000020609090000000104080b0000000102060a0000000000030700⟩
def a128 : Packed := ⟨(129,482),.west,0x101010100000001040503000000010408070300000104060a0b00000104060a110000010407090c0000010407070a0000010406070a000001040606080a00010408080709000104080b0900000102060a0b0000000103070a0000000000030700⟩
def a192 : Packed := ⟨(133,488),.east,0x302010100000104060503000001040608070300010406060a0b00010406060a1100010406080a0c0001040608090a0001040606080b000102060807090a0001050a090709000104080b0900000102060a0b0000000103070a0000000000030700⟩
def a252 : Packed := ⟨(129,482),.east,0x101010100000001040402010000010407080500000104080f0d04000104080c0f0c000104070a0d11000104070a0c0d0001040608090b0001040606080b000102060807090a0001050a090709000104080b0900000102060a0b0000000103070a0000000000030700⟩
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
end TurmiteLean.Highways.Frontier.LLRRRLRRLRLRLRLL
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLRLRLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLRLRLRLL.blank_if_entry
