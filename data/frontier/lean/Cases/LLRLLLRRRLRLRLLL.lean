import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLLLRRRLRLRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1002,136,15,8⟩,0x7800f803fbfff7ffffffffff9fff,⟨[.left,.left,.right,.left,.left,.left,.right,.right,.right,.left,.right,.left,.right,.left,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 2000369253
def period : Nat := 212

def a0 : Packed := ⟨(-989,140),.west,0x90501000000000000000000000000090602000000000000000000000006090704010000000403030405090501040604010000000201010002060703000202000000000000000002030302000000000000000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-999,140),.west,0xa07030100000000000000000000000a09050100000000000000000000060a09050100000005050505060a0601050804010000000404050303070804010302000000000101020202030305030000000000000000000000000002020000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-999,142),.east,0xa07030100000000000000000000000a0a060301000000000000000000070b0a080401000005050505060a0702060a08040100000404050303070a06010507040100000101020202030407040103020000000000000000000002050300000000000000000000000000020200000000⟩
def a192 : Packed := ⟨(-991,138),.west,0xa07030100000000000000000000000a0a070301000000000000000000070b0a090501000005050505060a0702070b09060200000404050303080b07020609070401000102030303040509050104060401000001010101000206070300020200000000000000000203030200000000⟩
def a212 : Packed := ⟨(-991,138),.west,0xa07030100000000000000000000000a0a070301000000000000000000070b0a090501000005050505060a0702070b09060200000505050303080b07020609070401020505040303040509050104060401020303020101000206070300020200000000000000000203030200000000⟩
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
end TurmiteLean.Highways.Frontier.LLRLLLRRRLRLRLLL
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRLRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRLRLLL.blank_if_entry
