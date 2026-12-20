import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLLRRRLLRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-538,-13,10,11⟩,0x37fffdfffffff3fcff3fcdf3780e,⟨[.left,.right,.right,.left,.right,.left,.left,.right,.right,.right,.left,.left,.right,.right,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 352338836
def period : Nat := 240

def a0 : Packed := ⟨(-532,-12),.north,0x101010100000000040305070401000000000806080a05010000000000000a0805010000000000000a0805010101000000000a0804020301000000000a070004020100000000060400040201000000000000000004000000⟩
def a64 : Packed := ⟨(-536,-12),.south,0x10101010101000000000103020203010000000404070805030100000008070a0c07030100000000000b0a07030101010000000b0a07020203010000000b0a05020302010000000b080004020201000000070500040201000000000000000004000000⟩
def a128 : Packed := ⟨(-530,-6),.north,0x10202030301000000000305040505020000000506080907050200000009080a0c08050200000000000b0a07040201010000000b0a07040504010000000b0a05030604010000000b080004020403000000070500040305030000000000000005020100⟩
def a192 : Packed := ⟨(-532,-8),.south,0x101000000000101000001030403030403010000000408060608040000000507090a09080400000009080a0d0a080400000000000b0b0a080401010000000b0b0a070604010000000b0a06040604010000000b080004020403000000070500040305030000000000000005020100⟩
def a240 : Packed := ⟨(-534,-10),.north,0x10100000101010100000103040305070401000000040806080a050100000507090b0a080501000009080b0e0a080501010100000c0c0a080402030100000b0b0a070604020100000b0a06040604020100000b080006050604000000070500050607030000000000000005020100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a240 48 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a240 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a240 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRLLRRRLLRRLL
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRRLLRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRRLLRRLL.blank_if_entry
