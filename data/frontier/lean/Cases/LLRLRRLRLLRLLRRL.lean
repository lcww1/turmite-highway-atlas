import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLRLLRLLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1126,-803,9,12⟩,0xf07c3e1f0fc7fffffeff7fffffc,⟨[.left,.left,.right,.left,.right,.right,.left,.right,.left,.left,.right,.left,.left,.right,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 3656626442
def period : Nat := 224

def a0 : Packed := ⟨(1127,-797),.south,0x1030000000000000001040800000000000002070800000000000002040600000000000000010506000000000000000204060709000000000205050709000000000202020600000000000000020500000000000000020200000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(1133,-795),.north,0x103000000000000000104080000000000000207080000000000000305060000000000010102060600000000000001030406080a00000001030607090a000000020505070900000000020202060700000000000002050502000000000002020202000000000000000000⟩
def a128 : Packed := ⟨(1133,-795),.north,0x2020204000000000002050405090000000001030509090000000001030607070000000002070503070600000002040302030406080a00010101030607090a000000020505070900000000020202060700000000000002050502000000000002020202000000000000000000⟩
def a192 : Packed := ⟨(1131,-801),.south,0x2020204000000000002050405090000000001030509090000000001040707070000000002070605090700000002040305060507080a000101020406080a0a000000020607090a00000001040507090700000001010206080602000000000205040302000000000202000000⟩
def a224 : Packed := ⟨(1129,-799),.south,0x2020204000000000002050405090000000001030509090000000001040808070000000002070807090700000002040609070507080a000105060507080a0a000002040607090a00000002050507090700000002020206080602000000000205040302000000000202000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a224 32 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a224 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a224 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRRLRLLRLLRRL
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLLRLLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLLRLLRRL.blank_if_entry
