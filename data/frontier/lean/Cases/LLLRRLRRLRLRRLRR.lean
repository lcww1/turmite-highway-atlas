import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLRRLRLRRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨2089,677,8,8⟩,0xfcfffffffffffefc,⟨[.left,.left,.left,.right,.right,.left,.right,.right,.left,.right,.left,.right,.right,.left,.right,.right],by decide⟩,(2,0)⟩
def clock : Nat := 52597478954
def period : Nat := 180

def a0 : Packed := ⟨(2089,683),.south,0x101030405000001020505070800000105080c0f00000001050c030608000001030b0f010200000002040708000000000001010000⟩
def a64 : Packed := ⟨(2095,681),.north,0x1010305060000020306060809000002080a0d1101000104090e050909000105070d11030300010205060809000000010102020000⟩
def a128 : Packed := ⟨(2093,681),.north,0x1010000000000020305060600000304070809090003060a0d0f110100030910140709090002080b1012030300020305060809000000010102020000⟩
def a180 : Packed := ⟨(2091,683),.south,0x2020000000101030405060601020505070809090105080c0f10110101050c131608090901030b0f1112030300020407080909000000010103030000⟩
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
end TurmiteLean.Highways.Frontier.LLLRRLRRLRLRRLRR
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRRLRLRRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRRLRLRRLRR.blank_if_entry
