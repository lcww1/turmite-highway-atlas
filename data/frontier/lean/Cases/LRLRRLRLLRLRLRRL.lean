import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRRLRLLRLRLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-541,-56,11,11⟩,0xfc3f8ff3feffdffbff7ffffbe0300,⟨[.left,.right,.left,.right,.right,.left,.right,.left,.left,.right,.left,.right,.left,.right,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 240652169
def period : Nat := 192

def a0 : Packed := ⟨(-531,-54),.west,0x10100000000000000000002030100000000000001020103040100000001010304030404010000000304030508040100000000060808090a05010000000808090c090604030100000d0f0d0c0800000000000000010d0000000000000000⟩
def a64 : Packed := ⟨(-537,-52),.east,0x10100000000000000000002030100000000000001020103040100000001010304030405020000000305040508050301020100070c0c0b0b0704030301090a0c100c0705050401000e110e0d0900000000000000020e0000000000000000⟩
def a128 : Packed := ⟨(-539,-48),.east,0x10100000000000001010001030100000000010303020303010000000104030407040100000101040706080a05010000030505070a080604030100070c0c0b0b0704030301090a0c100c0705050401000e110e0d0900000000000000020e0000000000000000⟩
def a192 : Packed := ⟨(-533,-52),.west,0x10100000000000000000002030100000000000001020103040100000101010304030404010001030304030508040100000406060808090a05010000050808090c090604030100070d0f0d0c0804030301090a0d110d0805050401000e110e0d0900000000000000020e0000000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a192 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a192 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRRLRLLRLRLRRL
#print axioms TurmiteLean.Highways.Frontier.LRLRRLRLLRLRLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRRLRLLRLRLRRL.blank_if_entry
