import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLLRRLRLRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-239,-1112,7,6⟩,0x187ffefffff,⟨[.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.right,.left,.right,.left,.right,.left],by decide⟩,(-1,-1)⟩
def clock : Nat := 9270454772
def period : Nat := 110

def a0 : Packed := ⟨(-236,-1108),.south,0x20a00000000070a0f070401000a03030a05020000060a090402000101010202000000000000000000⟩
def a64 : Packed := ⟨(-238,-1110),.south,0x30b00000000070c12090502010a05080e070401000810110802000102040706010000000000010100⟩
def a110 : Packed := ⟨(-237,-1109),.south,0x30b00000000080d120a0602010b070a0f070401000a13130a05020204060a09040201010101020200⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a110 46 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a110 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a110 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLLRRLRLRLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLRRLRLRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLRRLRLRLRL.blank_if_entry
