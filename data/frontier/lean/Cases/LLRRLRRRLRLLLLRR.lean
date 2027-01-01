import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRRLRLLLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1587,-1766,12,12⟩,0x1f03f03f0ff1ff3ff7ff7ff7fffff7ff7ff,⟨[.left,.left,.right,.right,.left,.right,.right,.right,.left,.right,.left,.left,.left,.left,.right,.right],by decide⟩,(-2,0)⟩
def clock : Nat := 35694359352
def period : Nat := 212

def a0 : Packed := ⟨(-1576,-1764),.north,0x40201010000000000000000070504010000000000000b0b0807040100000000000a080606050201000000000b060404040201000000000b09050404020100000000000706040402010000000000000806040201000000000000080705020100000000000000000402010000000000000000000101000000000000000000⟩
def a64 : Packed := ⟨(-1580,-1764),.south,0x40201010000000000000000080604010000000000000c0c0a09050200000000000c0a0707060402000000000e0c0704040302000000000c0c0a0704030200000000000908050503020000000000000a08040302000000000000090805020100000000000000000402010000000000000000000101000000000000000000⟩
def a128 : Packed := ⟨(-1582,-1756),.north,0x40201010000000000000000090704010000000000000e0e0b0a050200000000000e0e0a08060402000000000e0e0b06040302000000000c0c0b0905030200000000000909070603020000000000000b0b080502000000000000090908060401000000000000000504020101000000000000000202000000000000000000⟩
def a192 : Packed := ⟨(-1582,-1762),.south,0x202000000000000000000050504020101000000000000090907050401000000000e0e0b0b080704010000000e0e0a08060605020100000e0e0b06040404020100000c0c0b0905040402010000000909070603020101000000000b0b080502000000000000090908060401000000000000000504020101000000000000000202000000000000000000⟩
def a212 : Packed := ⟨(-1578,-1764),.north,0x202000000000000000000050504020101000000000000090907050401000000000e0e0b0b080704010000000e0e0a08060605020100000e0e0b06040404020100000c0c0b0905040402010000000909070604040201000000000b0b080604020100000000090908070502010000000000000505040201000000000000000202010100000000000000⟩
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
end TurmiteLean.Highways.Frontier.LLRRLRRRLRLLLLRR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLRLLLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLRLLLLRR.blank_if_entry
