import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLRLRLRLRRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1543,-991,8,9⟩,0x1e3e7ffffffefcf8f0,⟨[.left,.left,.left,.left,.left,.right,.left,.right,.left,.right,.left,.right,.right,.left,.right,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 26974328634
def period : Nat := 252

def a0 : Packed := ⟨(1545,-983),.south,0x207000000000000050f0a00000000030b080e0500000205000a020900000209020f0703000002090a060300000002020202000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(1547,-987),.south,0x20801000000000005100b00000000030c090e0500000307010a02090002050c040f07030002080f0d070300000208080503000000020202020000000000000000000000⟩
def a128 : Packed := ⟨(1547,-987),.south,0x2040801000000000208110b0000000005100b0f060000030c090e040a000205100a120803000209120f0703000002090a0603000000020202020000000000000000000000⟩
def a192 : Packed := ⟨(1549,-989),.north,0x2040801000000000208110b0000000005100b0f060000030c090e040a000307110a12080302050d150f0703000208100e0703000002090905030000000202020200000000⟩
def a252 : Packed := ⟨(1547,-985),.south,0x2040801000000020408110b0000000207100b0f060000050f0a0f060b00030b180e150b040205101a120904000209120f0703000002090a06030000000202020200000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a252 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a252 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a252 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLRLRLRLRRLRR
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLRLRLRRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLRLRLRRLRR.blank_if_entry
