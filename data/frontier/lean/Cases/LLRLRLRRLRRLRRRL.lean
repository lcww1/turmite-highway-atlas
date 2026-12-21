import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLRRLRRLRRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨882,-626,9,9⟩,0x198fe3ffffffffffffdfc,⟨[.left,.left,.right,.left,.right,.left,.right,.right,.left,.right,.right,.left,.right,.right,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 3793343840
def period : Nat := 176

def a0 : Packed := ⟨(886,-618),.south,0x70500000000000003050405000000000002040504050a00000002050302070c00000002020103080a000000000002050403000000000002020000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(888,-622),.north,0x80600000000000003050506000000000002040505070b000000020504050a0d000001040302070c0b000002020103080a06000000000205040302000000000202000000000000000000000000⟩
def a128 : Packed := ⟨(888,-624),.south,0x80600000000000004060506000000000103050605070b000001030505070b0d0000020504050a0d0b0000030302070c0b060000000103080a0602000000020504030200000000020200000000⟩
def a176 : Packed := ⟨(888,-620),.south,0x2020000080600000002050405060506000000040705050605070b000305040505070b0d0002040504050a0d0b0002050302070c0b060002020103080a0602000000020504030200000000020200000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a176 48 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a176 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a176 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLRRLRRLRRRL
#print axioms TurmiteLean.Highways.Frontier.LLRLRLRRLRRLRRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLRRLRRLRRRL.blank_if_entry
