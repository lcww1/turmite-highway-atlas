import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLRLRLLRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-180,365,7,11⟩,0x7fffffffdfbf7ef8c10,⟨[.left,.left,.right,.left,.right,.right,.left,.right,.left,.right,.left,.left,.right,.left,.right,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 114286979
def period : Nat := 232

def a0 : Packed := ⟨(-176,365),.east,0x2020202000001040605020000080b0803010000000f0803010000000c0906020000000e0a06020000000e0a060200000000060400000000000300000000⟩
def a64 : Packed := ⟨(-176,371),.west,0x2030302000001040808030000080c0a0703000000110c08050100000d0d0b050100000f0c08030000000f0c080300000000080600000000000400000000⟩
def a128 : Packed := ⟨(-176,371),.west,0x1010000000001030402000002050706020002080d0b0400000910100a03000000110f0c060100000d0e0d060100000f0c08030000000f0c080300000000080600000000000400000000⟩
def a192 : Packed := ⟨(-178,375),.west,0x2010000020201040502000205080b0802000209100f0802000910110c0905010011100e0a0501000d0e0d070200000f0c08030000000f0c080300000000080600000000000400000000⟩
def a232 : Packed := ⟨(-178,367),.east,0x2020202020201040605020205080b0803010209100f0803010910110c0906020011100e0a0602000d0e0e0a0602000f0c09060402000f0c080301000000080600000000000400000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a232 40 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a232 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a232 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRRLRLRLLRLRR
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLRLLRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLRLLRLRR.blank_if_entry
