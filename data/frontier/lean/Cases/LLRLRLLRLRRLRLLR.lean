import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLLRLRRLRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨14,-863,11,8⟩,0x181fc3fbfffffffffffff,⟨[.left,.left,.right,.left,.right,.left,.left,.right,.left,.right,.right,.left,.right,.left,.left,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 954102808
def period : Nat := 220

def a0 : Packed := ⟨(16,-856),.south,0x4010000000000000c0d0a03000000000000000508090300000000050505030102020000000504040405020000000000030202020202000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(18,-860),.south,0x5020000000000000c0e0d0500000000000000070b0c0500000000060607060304050200000605050606030102020000040303030305020000000000010101010202000000000000000000000000000000⟩
def a128 : Packed := ⟨(22,-862),.north,0x5020000000000000c0f0e0500000000000000070d0e0502020000060607060506070602000605050606040305060200040303040405030102020000010103040405020000000000010102020202000000⟩
def a192 : Packed := ⟨(18,-858),.north,0x5020000000000000c0f0e0601000000000000070d0f08040200000606070607090b0a03000605060707060407090300050605050505030102020003070504040405020000000203030202020202000000⟩
def a220 : Packed := ⟨(14,-858),.south,0x5020000000000000d100e0702020200000000080f120a0504010006060706080c0d0a03000605060707060508090300050605050505030102020003070504040405020000000203030202020202000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a220 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a220 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a220 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLLRLRRLRLLR
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLRRLRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLRRLRLLR.blank_if_entry
