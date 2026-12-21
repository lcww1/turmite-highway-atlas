import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLRLRLRRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1386,-430,9,9⟩,0x277bbffdffffffbfdfc,⟨[.left,.right,.right,.left,.right,.left,.right,.left,.right,.left,.right,.right,.left,.left,.left,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 6435380481
def period : Nat := 180

def a0 : Packed := ⟨(1387,-422),.east,0x800000000040003060a0c000001020006070c0e000001020406070a00000001030205080808000001010104080804000000000001030300000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(1391,-424),.west,0x900000101040003070c0d000103020007080d0f0001020204080a0b000001020302060b0b09000103020205090a05000101010304040300000000010303010000000000010101010000⟩
def a128 : Packed := ⟨(1389,-426),.west,0x900000102050003070c0d000305030007080d0f0003040204080a0b000001040604060b0b090001040605060a0a05000101040708080400000000030808040100000000010303010000⟩
def a180 : Packed := ⟨(1389,-424),.east,0x900000102050004080c0d0003060400080a0d0f00040503060a0c0c0001020406070c0e0c0901020406070a0c0a05010302050808080400010101040808040100000000010303010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a180 52 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a180 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a180 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRLRLRLRRLLLR
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRLRLRRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRLRLRRLLLR.blank_if_entry
