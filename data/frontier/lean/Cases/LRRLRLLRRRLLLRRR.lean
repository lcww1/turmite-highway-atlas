import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-2878,1853,11,11⟩,0x7ff7ffff7feffd7f8ff1fe1bc1f838,⟨[.left,.right,.right,.left,.right,.left,.left,.right,.right,.right,.left,.left,.left,.right,.right,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 60248240309
def period : Nat := 236

def a0 : Packed := ⟨(-2869,1858),.west,0x1020203030100000000000305040505020000000000060809070502000000000007000c080502000000000000000a070402010100000000000a07040504010000000000000503000401000000000000000402040300000000000000040305000000⟩
def a64 : Packed := ⟨(-2871,1858),.east,0x101000000000101000000010304030304030100000000040806060804000000000007090a090804000000000008000c0a0804000000000000000b0a0804010100000000000b0a070604010000000000000604000401000000000000000402040300000000000000040305000000⟩
def a128 : Packed := ⟨(-2873,1858),.east,0x1010000010101010000000103040406070401000000000408070a0b05010000000007090b0b0a06010000000008000d0b0906010101000000000b0b0904020301000000000b0b080604020100000000000705000402010000000000000605060400000000000000050607000000⟩
def a192 : Packed := ⟨(-2875,1858),.east,0x10101010101000001010001030202030100000103040407080503010000000408070a0c07030100000007090b0b0a07030101010008000d0b0a07020303010000000b0b0a05020403010000000b0b080604020403000000000705000403050300000000000605060502010000000000050607000000⟩
def a236 : Packed := ⟨(-2871,1860),.west,0x10202030301000001010003050405050200000103050608090705020000000409070a0c08050200000007090b0b0a07040201010008000d0b0a07040504010000000b0b0a05030604010000000b0b080604020403000000000705000403050300000000000605060502010000000000050607000000⟩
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
end TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLRRR
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLRRR.blank_if_entry
