import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLRLRRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨741,-255,10,10⟩,0x4018ff3fcff3ffffffeffbf8,⟨[.left,.left,.right,.left,.right,.left,.right,.left,.right,.right,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 531008473
def period : Nat := 240

def a0 : Packed := ⟨(745,-246),.east,0x80000000000000000000a03000000000000060909000b000000000006090506000000000002060607080a00000000020202080009070600000000020508070202000000000202020200000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(747,-252),.west,0x90000000000000000000b0400000000000006090a010b0000000203070a0606000000000306070708080a00000003060302090109070600020301030509080202000000020503030502000000000202010102020000000000000000000000⟩
def a128 : Packed := ⟨(745,-248),.east,0x90000000000000000000b0400000000000006090a030c0000000203070b080801000000030607090a080a000000030603040b010907060002040506070a080202000001070a06050502000000020506050202020000000202010100000000⟩
def a192 : Packed := ⟨(747,-250),.east,0x90000000000000000000b04000000000000070a0b040d0000000203090e0a0b030000000306080c0b0a0c000000030604050c030b090700020406070a0e0a0403000001070c09070602000000020508070202020000000202020200000000⟩
def a240 : Packed := ⟨(747,-248),.east,0x90000000000000000000b04000000020201080b0b040d00000206050a0f0a0b030000000609090c0b0a0c000000060905060c030b090702060607080a0e0a0403020202080c09070602000000020508070202020000000202020200000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a240 48 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a240 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a240 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLRLRRRL
#print axioms TurmiteLean.Highways.Frontier.LLRLRLRLRRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLRLRRRL.blank_if_entry
