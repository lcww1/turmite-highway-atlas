import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLRLLRLRRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨761,2303,11,10⟩,0x3ffffffffffffffffff9ff3fc1b0,⟨[.left,.left,.right,.left,.right,.right,.left,.right,.left,.left,.right,.left,.right,.right,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 26580564477
def period : Nat := 224

def a0 : Packed := ⟨(761,2308),.east,0x20201010000000000000002050303000000000000000103050400000000020201020306080000000002050303070000000002020205060406000000000205060707060000000000020500090900000000⟩
def a64 : Packed := ⟨(769,2306),.west,0x202010100000000000001040704030000000000000103060705000000000202020505070900010001040604060900000001030507070605070000000004080909080700000000000306000a0a00000000⟩
def a128 : Packed := ⟨(769,2306),.east,0x202010100000000000001040704030000000202020506080805000000030604060907080900020306070605070900000002060909080705070000000004080a0a080700000000000306000a0a00000000⟩
def a192 : Packed := ⟨(763,2308),.east,0x202020200000000000000020504030200000202010102050705040000020503030606080905020202050604060907080902050607070605070900000205070909080705070000020204080a0a080700000000000306000a0a00000000⟩
def a224 : Packed := ⟨(763,2310),.east,0x202010102020000000000020503030502000000000001030504040200000202010203060805040000020503030707090905020202050604060907080902050607070605070900000205070909080705070000020204080a0a080700000000000306000a0a00000000⟩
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
end TurmiteLean.Highways.Frontier.LLRLRRLRLLRLRRRR
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLLRLRRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLLRLRRRR.blank_if_entry
