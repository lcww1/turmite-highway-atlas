import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLLLRRRLRLRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1539,-322,15,8⟩,0x3c007c01ffffffffefffdfff8fff,⟨[.left,.left,.right,.left,.left,.left,.right,.right,.right,.left,.right,.left,.right,.left,.right,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 6487134025
def period : Nat := 212

def a0 : Packed := ⟨(-1525,-318),.west,0x905010000000000000000000000000906020000000000000000000000060907030000040404030304050905010406030000020202010100020607030002020000000000000000020303020000000000000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-1537,-316),.west,0xa07030100000000000000000000000a09040100000000000000000000060a08030000050505050505060a06010507030000030304040503030708040103020000000001010202020303050300000000000000000000000000020200000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-1537,-318),.west,0xa07030100000000000000000000000a09050100000000000000000000070b09060200050505050505060a0702060a07050203030404050303070a060105070502000001010202020304070401030200000000000000000000020503000000000000000000000000000202000000⟩
def a192 : Packed := ⟨(-1529,-320),.east,0xa07030100000000000000000000000a0a070301000000000000000000070b0a090501050505050505060a0702070b09060203030404050303080b070206090703000001010203030405090501040603000000000001010002060703000202000000000000000002030302000000⟩
def a212 : Packed := ⟨(-1527,-320),.west,0xa07030100000000000000000000000a0a070301000000000000000000070b0a090501050505050505060a0702070b09060203030505050303080b070206090703000204040403030405090501040603000202020201010002060703000202000000000000000002030302000000⟩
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
end TurmiteLean.Highways.Frontier.LLRLLLRRRLRLRLRL
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRLRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRLRLRL.blank_if_entry
