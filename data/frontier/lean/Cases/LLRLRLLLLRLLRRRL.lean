import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLLLLRLLRRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨362,393,8,13⟩,0xfcfcfcfcf8f8fcfcfffffef818,⟨[.left,.left,.right,.left,.right,.left,.left,.left,.left,.right,.left,.left,.right,.right,.right,.left],by decide⟩,(2,2)⟩
def clock : Nat := 472986350
def period : Nat := 264

def a0 : Packed := ⟨(365,393),.north,0x20202030000000002050405000000000103050000000000010305000000000002040506000000000305050600000000030706050606000003070809080600000307080d0f0000000306090000000000000609000000⟩
def a64 : Packed := ⟨(365,397),.north,0x20202030000000002050405000000000103050000000000010305000000000002040506000000000307070600000000040b0c0809090000040a0f100d09000003080b111100000003070a000000000000070a000000⟩
def a128 : Packed := ⟨(365,403),.south,0x20201010000000002050302030000000103050405000000010304050000000002040405000000000204040506000000020508080600000002060d0f0909090001070d11110d090001060b0c111100000004080a000000000000070a000000⟩
def a192 : Packed := ⟨(367,401),.south,0x20201010000000002050303040000000204050506000002030305060000000204040506000000020505050606000002060809080600000206080d0f0909090205090d11110d090205080b0c111100020204080a000000000000070a000000⟩
def a256 : Packed := ⟨(369,395),.south,0x20202030302000002050405070300000103050506050000010305060506000002040506060000000305050606000000030706050606000003070809080600000307080d0f0909090306090d11110d090205080b0c111100020204080a000000000000070a000000⟩
def a264 : Packed := ⟨(367,395),.north,0x20202030302000002050405070300000103050506050000010305060506000002040506060000000305050606000000030706050606000003070809080600000307080d0f0909090306090d11110d090306090c0c111100020306090a000000000000070a000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a264 8 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a264 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a264 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLLLLRLLRRRL
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLLLRLLRRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLLLRLLRRRL.blank_if_entry
