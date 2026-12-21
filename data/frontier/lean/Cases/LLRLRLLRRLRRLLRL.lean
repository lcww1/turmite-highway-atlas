import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLLRRLRRLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1414,-916,10,12⟩,0x11fcfe3f8ff3feffbfeffbfeffffb,⟨[.left,.left,.right,.left,.right,.left,.left,.right,.right,.left,.right,.right,.left,.left,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 9370261747
def period : Nat := 272

def a0 : Packed := ⟨(1416,-905),.west,0x900000000020708080806000000000103050505000000000001030404050000000000010304050405000000000103050303070900000002050301050c0c00000002020103060a0c0000000000020503030400000000000202010100000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(1418,-911),.east,0xa000000020609090909070000000206070707060000000000020505050600000000000103040506070000000001030504060a0a00000002050404080d0d00000002020206080a0c0000000000020604030400000000000202010100000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(1416,-913),.east,0xa000000020609090909070000000206070707060000000000020505050600000000000103040506070000000001030504060a0a00000002050405080d0d00000002020307090b0c0000000000040a0a070500000000020508090703000000000202020303020000000000000000000000⟩
def a192 : Packed := ⟨(1420,-907),.east,0xa00000002060a0a0a0a070000000207080909070000000001030506060600000000010304040506070000000204040504060a0a00000204050405080d0d00000205030307090b0c0000020201050c0c08050000000002060a0b0904000000000202020304050200000000000000000202⟩
def a256 : Packed := ⟨(1422,-913),.west,0xa00000002060a0a0a0a070000020609090909070000000206070707060600000000020505050606070000000204040505070a0a00000204050405090e0d00000205030307090c0d0002040301050c0c09060002020103060a0c0a04000000020503030404050200000202010100000202⟩
def a272 : Packed := ⟨(1418,-907),.west,0xa00000002060a0a0a0a07000002060a0a0a09070000000207080808060600000001030505050606070000010304040505070a0a00010304050405090e0d00010305030307090c0d0002050301050c0c09060002020103060a0c0a04000000020503030404050200000202010100000202⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a272 16 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a272 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a272 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLLRRLRRLLRL
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRRLRRLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRRLRRLLRL.blank_if_entry
