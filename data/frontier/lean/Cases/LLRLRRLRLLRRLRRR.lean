import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLRLLRRLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1192,-598,12,9⟩,0x6607e07f0ff7ffffffffffffff,⟨[.left,.left,.right,.left,.right,.right,.left,.right,.left,.left,.right,.right,.left,.right,.right,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 4986369479
def period : Nat := 224

def a0 : Packed := ⟨(-1186,-591),.west,0x9090000000000000000000007070605020000000000000006050202020000000000000604050200000000000808060502020200000000030407040100000000000000010102020000000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-1184,-597),.east,0xa0a0000020200000000000008090907050200000000000006070706050200000000000604060502020200000808060603030502000000030407050201010202000000010102030100000000000000000000000100000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-1184,-597),.east,0xa0a0000020200000000000008090907050200000000000006070706050200000000000604060502020200000909070703030502000000040509070302010202000000020405060503010000000000020503030704010000000000020201010202000000000000⟩
def a192 : Packed := ⟨(-1190,-595),.west,0xa0a00000202000000000000080a0a07060300000000000007080909080400000000000705060707060502000909070906040605020202040509070505020204010000020405070603010001010000020503040704010000000000020201010202000000000000⟩
def a224 : Packed := ⟨(-1188,-593),.west,0xa0a00000202000000000000080a0a07060300000000000007080909080400000000000705070707060502000909070907050605020202040509080709060405020000020405080806050202020000020503040704010000000000020201010202000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a224 32 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a224 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a224 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRRLRLLRRLRRR
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLLRRLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLLRRLRRR.blank_if_entry
