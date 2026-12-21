import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLRLRLLRLLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨472,-320,10,9⟩,0x60399fffbfcff3fcfe3f0,⟨[.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.right,.left,.left,.left,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 1218825940
def period : Nat := 324

def a0 : Packed := ⟨(472,-314),.south,0x10000000000000000000c07000000020000000b040f040000050f000b000a030000000509080d040f000000000002040a0b060000000000000202020200000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(478,-316),.south,0x3020000000000000001100a000002040000000c06110500020911000b010c04000002090c090d0611000000020204070c0c060000000000000404020200000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(476,-316),.north,0x3020000000000000001100a000002040000000c06110500020a12000b010c040000050f100a0e07110000000509080a100d060000000002040808040200000000000202020200000000000000000000000000⟩
def a192 : Packed := ⟨(476,-318),.south,0x3020000000000000003120a00000204000001100a120500020a12000c0611050000050f100b110c140000000509080d1611070000000002040a0c070300000000000202030300000000000000000000000000⟩
def a256 : Packed := ⟨(480,-318),.south,0x3020000000000000003120a00000204000001100a120502040a12000c06110500020a12100b110c140000050f0f090d1611070000050706070c0d070300000001010404030300000000000000000000000000⟩
def a320 : Packed := ⟨(476,-316),.north,0x3020000000000000003120a00000204000001100a120502040a12000c06110500020a12100b130e140000050f100b101a130700000509080d140f070300000002040a0b060300000000000202020200000000⟩
def a324 : Packed := ⟨(474,-316),.south,0x3020000000000000003120a00000204000001100a120502040a12000c07120500020a12100b140f140000050f100b101a130700000509080d140f070300000002040a0b060300000000000202020200000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a324 4 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a324 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a324 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLRLRLLRLLLRL
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLRLLRLLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLRLLRLLLRL.blank_if_entry
