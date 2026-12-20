import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLRLLLLRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-626,-106,13,7⟩,0x781feffffffffffffefff,⟨[.left,.left,.right,.right,.left,.right,.left,.right,.left,.left,.left,.left,.right,.left,.right,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 681146409
def period : Nat := 244

def a0 : Packed := ⟨(-615,-102),.west,0x604010000000000000009090806040100000009080806070706050201000007050405040404040201000000010202010101010101000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-623,-104),.east,0x60401000000000000000a0a090705020000000a090907080908070502000007070607060507070403010000020405040202030302000100000101020200000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-621,-102),.west,0x70502010000000000000a0a0a0806040100000a0a0a07080a0908060401000707080b090708070605020100020406070706040404020100000101020202020101010100000000000000000000000000000000⟩
def a192 : Packed := ⟨(-621,-106),.east,0x70502010000000000000a0a0a0807050201000a0a0a07080a0a0a080604010707080b090708090908060401020406070706050707060502010101020202020203040402010000000000000000000101010000⟩
def a244 : Packed := ⟨(-617,-104),.west,0x70502010000000000000a0a0a0807050201000a0a0a07080a0a0a08060401080a0a0c0a070809090806040103080c090808060707060502010103070504050404040402010000010102020101010101010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a244 52 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a244 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a244 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLRLLLLRLRR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLLLLRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLLLLRLRR.blank_if_entry
