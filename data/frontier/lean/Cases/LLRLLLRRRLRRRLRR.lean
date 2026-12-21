import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLLLRRRLRRRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-203,-1503,15,8⟩,0x7800f803f83ff67fffffffff9fff,⟨[.left,.left,.right,.left,.left,.left,.right,.right,.right,.left,.right,.right,.right,.left,.right,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 6828832731
def period : Nat := 212

def a0 : Packed := ⟨(-194,-1499),.west,0x90501000000000000000000000000090602000000000000000000000006090705020000000000000005090501040605020000000404000002060703000202000000000101020202030302000000000000000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-196,-1501),.east,0xa07030100000000000000000000000a09050100000000000000000000070b09060200000000000000060a0702060907030000000404000003070905010406030000000101020202030306030002020000000000000000000002020000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-202,-1499),.west,0xa07030100000000000000000000000a0a070301000000000000000000070b0a090501000000000000060a0702060a09060100000404000003070a06010508060402000101020202030407040103050502000000000000000002050300020200000000000000000000020200000000⟩
def a192 : Packed := ⟨(-192,-1503),.east,0xa07030100000000000000000000000a0a070301000000000000000000070b0a090501000000000000060a0702070b09060200000505000003080b07020609070502020505050303040509050104060502020303030201000206070300020200000000000100000203030200000000⟩
def a212 : Packed := ⟨(-196,-1501),.west,0xa07030100000000000000000000000a0a070301000000000000000000070b0a090501000000000000060a0702070b09060200000505000003080b07020609070502020505050505050509050104060502020303040405030206070300020200000000010102020203030200000000⟩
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
end TurmiteLean.Highways.Frontier.LLRLLLRRRLRRRLRR
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRRRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRRRLRR.blank_if_entry
