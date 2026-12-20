import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLRLLRLLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨59,422,11,10⟩,0x3f8ff1fe7fcffeffffeff8780c0,⟨[.left,.left,.right,.right,.left,.right,.left,.right,.left,.left,.right,.left,.left,.right,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 209555880
def period : Nat := 224

def a0 : Packed := ⟨(66,422),.north,0x101010000000000000002040402010000000000000509090501000000000205000b0d070201010000050a0c090a0a0604010000000d00090b0c07040100000000000f0e0904000000000000000f0a000000000000⟩
def a64 : Packed := ⟨(66,430),.north,0x20302010100000000000205060504010000000000050a0b0703010000000306000d0f070302010000060d100c0b0b0704010000000f040c0d0d07040100000000001110090400000000000000100b000000000000⟩
def a128 : Packed := ⟨(62,428),.north,0x101020200000000000000020405040200000000000205060706030200000000050a0c0805050402000306000d10080607050200060d100c0b0c0907040100000f040c0d0d07040201000000001110090400000000000000100b000000000000⟩
def a192 : Packed := ⟨(62,426),.south,0x10101010000000000000102040402010000000000020509090501000000000205070b0d070201010000050a0c0908080604010306000d10080608070401060d100c0b0c0907040201000f040c0d0d07040201000000001110090400000000000000100b000000000000⟩
def a224 : Packed := ⟨(64,424),.north,0x10101010000000000000102040402010000000000020509090501000000000205070b0d070201010000050a0c090a0a0604010306000d10090b0c070401060d100c0b0f0e09040201000f040c0d0f0a0502010000000011100a0500000000000000100b000000000000⟩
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
end TurmiteLean.Highways.Frontier.LLRRLRLRLLRLLRRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLLRLLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLLRLLRRL.blank_if_entry
