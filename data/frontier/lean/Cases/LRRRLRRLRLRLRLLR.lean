import Propagation

namespace TurmiteLean.Highways.Frontier.LRRRLRRLRLRLRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-681,926,10,8⟩,0x7ffffffffffff9fff86e,⟨[.left,.right,.right,.right,.left,.right,.right,.left,.right,.left,.right,.left,.right,.left,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 2848424871
def period : Nat := 204

def a0 : Packed := ⟨(-672,927),.west,0x3030303010000000000070606070501010100000806070a06020301000007080900000302010000080b070306040201000000000004040005000000⟩
def a64 : Packed := ⟨(-678,933),.west,0x1010101010000000000010303030200000000040505050503000000000a0906070703010100000c0b080a0602030100000b0d0a000003020100000a0c070306040201000000000004040005000000⟩
def a128 : Packed := ⟨(-676,933),.east,0x1010102030100000000010303040603000000040505050506030101000a0906070705040301000c0b080a0603060401000b0d0a000003030604000a0c070306040407040000000004040007030100⟩
def a192 : Packed := ⟨(-678,927),.east,0x103030303010000000105070606070501010105090806070a060203010a0907080908050302010c0b080b0703060402010b0d0a000003030705000a0c070306040408040000000004040007030100⟩
def a204 : Packed := ⟨(-674,929),.west,0x103030303010000000105070606070501010105090806070a060203010a0907080908050302010c0c080b0703060402010b0e0b000004040705000a0c080407050508040000000005050007030100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a204 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a204 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a204 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRRLRRLRLRLRLLR
#print axioms TurmiteLean.Highways.Frontier.LRRRLRRLRLRLRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRRLRRLRLRLRLLR.blank_if_entry
