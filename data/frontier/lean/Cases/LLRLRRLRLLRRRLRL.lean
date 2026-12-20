import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLRLLRRRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-511,-117,13,9⟩,0x6607f07fc3fe7ff7ffffffffe7ff,⟨[.left,.left,.right,.left,.right,.right,.left,.right,.left,.left,.right,.right,.right,.left,.right,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 266851953
def period : Nat := 224

def a0 : Packed := ⟨(-503,-112),.west,0x90900000000000000000000060707060502000000000000060406050202020000000000000603030502000000000000080602010102020000000000030405020000000000000000000202020200000000000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-507,-110),.west,0xa0a00000000000000000000070808060502000000000000070506050202020000000000000906040502000000000000090705050202020000000000040507060301000000000000020503040704010000000000000202010102020000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-505,-114),.west,0xa0a00000202000000000000070809090705020000000000070506070706050200000000000906040605020202000000090807070303050200000000040508080502010202000000020503040704010000000000000202010102020000000000000000000000000000000000000000⟩
def a192 : Packed := ⟨(-507,-114),.east,0xa0a0000020200000000000007080a0a0706030000000000070507080909080400000000000907050607070605020000090807090604060502020200040508080605020205020000020503040704010000020200000202010102020000000000000000000000000000000000000000⟩
def a224 : Packed := ⟨(-505,-114),.west,0xa0a0000020200000000000007080a0a0706030000000000070507080909080400000000000907050607070605020000090807090604060502020200040509090706030305020000020504050806020101020200000202020304050200000000000000000002020202000000000000⟩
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
end TurmiteLean.Highways.Frontier.LLRLRRLRLLRRRLRL
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLLRRRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLLRRRLRL.blank_if_entry
