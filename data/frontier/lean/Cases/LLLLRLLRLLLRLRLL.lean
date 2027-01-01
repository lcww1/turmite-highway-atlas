import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLLRLLLRLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨3333,348,9,8⟩,0x303cfffffffffffffe,⟨[.left,.left,.left,.left,.right,.left,.left,.right,.left,.left,.left,.right,.left,.right,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 85657822305
def period : Nat := 300

def a0 : Packed := ⟨(3333,352),.east,0x205000000000000000206090000000e0000030807060e0a0800000303030902040d0000000003090a0806000000000303020201000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(3337,350),.west,0x2050000000000000002060900000210000003080706100e0a00000303030b08080e00000000040e110c07000000030706050401000000030300000000000000000000000000⟩
def a128 : Packed := ⟨(3337,350),.east,0x4070000000000000306080a00000210000307090807100e0a00030807060e0a080e000303030811130c07000000030807050401000000030300000000000000000000000000⟩
def a192 : Packed := ⟨(3337,350),.east,0x4070000000000000306080a0000021000030709080712100a0003080706100e0a0e000303030b17170d07000000030b0f0b0804000000030304040303000000000000000000⟩
def a256 : Packed := ⟨(3337,352),.west,0x4070000000000000407080a000002100205080a080712100a0206090806100e0a0e030806040b18180d07030302060e110c0804000003080605040303000003030000000000⟩
def a300 : Packed := ⟨(3335,350),.east,0x4070000000000000407080a000002100205080a080712100a0206090807100e0a0e030807060e1a180e080303030912140d0a05000003090a08060503000003030202010100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a300 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a300 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a300 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLLRLLLRLRLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLRLLLRLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLRLLLRLRLL.blank_if_entry
