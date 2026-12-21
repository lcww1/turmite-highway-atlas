import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLRLLRRLLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1105,-645,10,10⟩,0xc03c277fffff3fcffbfeffffb,⟨[.left,.left,.right,.left,.right,.left,.right,.left,.left,.right,.right,.left,.left,.right,.left,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 4172280231
def period : Nat := 236

def a0 : Packed := ⟨(1106,-637),.east,0x6000000000f00000002060006050a0d0700000202020809070707000000000205050400000000000002020004000000000000000002050400000000000000020200000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(1108,-643),.east,0x6000000001000000002060007070c100900000202020a0e0a0909000000000207090600000000000002030306000000000000000005080400000000000002050602000000000000020202020000000000000000000000⟩
def a128 : Packed := ⟨(1112,-637),.east,0x20207000000001000000205070007070c100900020503020a0e0a09090002020103070906000000000002050504060000000000020202080a0500000000000002080a04000000000000020304050200000000000000000202⟩
def a192 : Packed := ⟨(1110,-641),.west,0x202000000000000000002050407000000001000000508070007070c100900060903030b0e0a09090206070605080a06000002020207070605060000000000020303080a0500000000000002080a04000000000000020304050200000000000000000202⟩
def a236 : Packed := ⟨(1108,-639),.east,0x202000000000000000002050407000000001000000508070007070c100900060903030c0f0b090902060706050a0d07000002020208090707070000000002050504090b05000000020200040a0a04000000000002050404050200000000020200000202⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a236 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a236 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a236 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLRLLRRLLRLR
#print axioms TurmiteLean.Highways.Frontier.LLRLRLRLLRRLLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLRLLRRLLRLR.blank_if_entry
