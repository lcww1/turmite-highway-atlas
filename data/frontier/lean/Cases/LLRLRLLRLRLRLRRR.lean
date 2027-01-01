import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLLRLRLRLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨2233,1417,9,11⟩,0x7f3ffffffff3fdfeff9fcfc0f,⟨[.left,.left,.right,.left,.right,.left,.left,.right,.left,.right,.left,.right,.left,.right,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 31137359038
def period : Nat := 212

def a0 : Packed := ⟨(2233,1417),.north,0x202010100000000000205030304000002020103060000000002050301050700000000040a07050800000000030b0b080a0a0000000204080e0b0a0000000001070e0b0000000000000606080e⟩
def a64 : Packed := ⟨(2237,1425),.north,0x202010100000202010305030304000206050304060000000206070605060700000202040c0a060800000000040c0b080a0a0000020505080e0b0a0000020202080f0c0000000000000707090f⟩
def a128 : Packed := ⟨(2239,1421),.south,0x20202030302000000020504050703000202010305050605000207060406070000000208090807060700000202060e0a060800000000060e0b080a0a0000020606080e0b0a0000020202080f0c0000000000000707090f⟩
def a192 : Packed := ⟨(2235,1421),.south,0x202010100000000000205030304030202020103060606070302050301050705060500040a07050808000000030b0b080a090700000204080e0b070800000001070e0b080a0a0000020606080e0b0a0000020202080f0c0000000000000707090f⟩
def a212 : Packed := ⟨(2235,1419),.north,0x202010100000000000205030304030202020103060606070302050301050705060500040a07050808000000030b0b080a0a0800000204080e0b0a0b00000001070e0b090c0b0000020606080e0c0b000002020208110e00000000000007080a0f⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a212 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a212 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a212 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLLRLRLRLRRR
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLRLRLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLRLRLRRR.blank_if_entry
