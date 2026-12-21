import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLLLRRRLRRLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-105,-869,15,8⟩,0x7800f803fbfff7ffffffffff9fff,⟨[.left,.left,.right,.left,.left,.left,.right,.right,.right,.left,.right,.right,.left,.right,.right,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 1462622479
def period : Nat := 212

def a0 : Packed := ⟨(-92,-865),.west,0x90501000000000000000000000000090602000000000000000000000006090705020000000403030405090501040605020000000201010002060703000202000000000000000002030302000000000000000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-102,-865),.west,0xa07030100000000000000000000000a09050100000000000000000000060a09060200000005050505060a0601050805020000000404050303070804010302000000000101020202030305030000000000000000000000000002020000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-104,-867),.west,0xa07030100000000000000000000000a0a070301000000000000000000070b0a090501000005050505060a0702060a09040000000404050303070a06010508040000000101020202030407040103030000000000000000000002050300000000000000000000000000020200000000⟩
def a192 : Packed := ⟨(-94,-867),.west,0xa07030100000000000000000000000a0a070301000000000000000000070b0a090501000005050505060a0702070b09060200000404050303080b07020609070502000102030303040509050104060502000001010101000206070300020200000000000000000203030200000000⟩
def a212 : Packed := ⟨(-94,-867),.west,0xa07030100000000000000000000000a0a070301000000000000000000070b0a090501000005050505060a0702070b09060200000505050303080b07020609070502020505040303040509050104060502020303020101000206070300020200000000000000000203030200000000⟩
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
end TurmiteLean.Highways.Frontier.LLRLLLRRRLRRLRRR
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRRLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRRLRRR.blank_if_entry
