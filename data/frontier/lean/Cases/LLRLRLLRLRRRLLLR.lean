import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLLRLRRRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-336,-914,10,10⟩,0x180f8fffffffffffffffffbfc,⟨[.left,.left,.right,.left,.right,.left,.left,.right,.left,.right,.right,.right,.left,.left,.left,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 2101738991
def period : Nat := 212

def a0 : Packed := ⟨(-330,-905),.west,0x104000000000000000204040505000000000002040404040505080000020404040504050b0000020404050405090f00000204050404050b0d00000205030304040605000002020101020201010000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-334,-911),.east,0x305000000000000000307060606000000000003050505050606090000020404040505080d00000204040504050b1100000204050405090f0e000002050303050a0d06000002020101020505020000000000000001010000000000000000000000⟩
def a128 : Packed := ⟨(-334,-913),.west,0x305000000000000000307060606000000000004060606050606090001030505050606090d00010304040505080d11000103040504050b110e000103050404050c0e06000205030304050705020002020101020402010000000000000001010000⟩
def a192 : Packed := ⟨(-328,-911),.east,0x305000000000000000307060606000000000004060606050606090001030505050606090d00010304040505080d11000204040504050b110e020304050405090f0e060204050404050b0d06020205030304040605020002020101020201010000⟩
def a212 : Packed := ⟨(-328,-907),.west,0x305000000000000000307060606000000020104060606050606090204040505050606090d02040404040505080d11020404040504050b110e020404050405090f0e060204050404050b0d06020205030304040605020002020101020201010000⟩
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
end TurmiteLean.Highways.Frontier.LLRLRLLRLRRRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLRRRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLRRRLLLR.blank_if_entry
