import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRLRLLLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨377,-2825,12,9⟩,0x7e1fe9fffffffffff7ff7ff1ff,⟨[.left,.left,.left,.right,.left,.left,.right,.left,.right,.left,.left,.left,.left,.right,.right,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 40007206367
def period : Nat := 280

def a0 : Packed := ⟨(388,-2819),.west,0x90909050000000000000808060606060300000b0000070607060606030000080a0a070606070604010000080908060606060704010000030305060505060607030000000003030202030303030000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(378,-2819),.west,0x9090a060303000000000808070807070703000c000007060a090606040000090b0c0a0808080604010000090b0a0a0906060704010000040405080705060607030000000003050402030303030000000000010100000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(386,-2823),.west,0x9090a060303000000000808070807070703000c000007060a090606060300090b0c0a0808080606060300090b0a0a0906060706040100040405090906060607040100000205060605050404070300000202010102020101030300000000000000000000000000⟩
def a192 : Packed := ⟨(378,-2821),.east,0xa0a0a06030300000000090b090a0a0a0a04000c00000a0a0b0a0909090500090b0c0c0a08080606060502090b0a0a0a070607060402020404060a0a07060607040100000307070705050404070300000303010102020101030300000000000000000000000000⟩
def a256 : Packed := ⟨(384,-2825),.east,0xa0a0a06030300000000090b090a0a0a0a04000c00000a0a0b0a0909090500090b0c0c0a08080606060603090b0a0a0a070607060606030404060a0a07060607060401000307070706060606070401000303010104050506060703000000000001020203030303⟩
def a280 : Packed := ⟨(386,-2821),.west,0xa0a0a06030300000000090b090a0a0a0a04000c00000a0a0b0a0909090500090b0c0c0a08080606060603090d0b0a0a070607060606030406080a0a07060607060401000308090806060606070401000303030506050506060703000000000303020203030303⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a280 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a280 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a280 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLRLRLLLLRRR
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLRLLLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLRLLLLRRR.blank_if_entry
