import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLRLLLRLLRRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨377,345,9,11⟩,0x7fbfdfeff7f3f9feffffdfccf,⟨[.left,.left,.left,.left,.left,.right,.left,.left,.left,.right,.left,.left,.right,.right,.right,.left],by decide⟩,(2,2)⟩
def clock : Nat := 525158942
def period : Nat := 360

def a0 : Packed := ⟨(377,345),.north,0x40401010000000000040a08080000000000040c00000000000000040b0f00000000000001070c0200000000050703060e010000040b0d06020b000000040a0b0c0b0500000000000000020805⟩
def a64 : Packed := ⟨(381,349),.north,0x40401010000000000040b09080000000000050e01000000000000050e11000000000404010a1003000000040a09040810010000040c0f07040d000000040a0c0e0e0700000000000001030906⟩
def a128 : Packed := ⟨(381,351),.north,0x40401010000000000040b09080000000000050e01000000040401060e11000000040a06020b1003000002070c0b050810010002070f1107040d0000040a0c0c0e0e0700000404000001030906⟩
def a192 : Packed := ⟨(381,353),.south,0x101000000000000050707050000000000050b0c07010000000002070d0a080000000002070e01000000040401060e11000000040a06020b1003000002070c0b050810010002070f1107040d0000040a0c0c0e0e0700000404000001030906⟩
def a256 : Packed := ⟨(379,355),.north,0x40401010101000000040a08080701000000040c0f0d0701000000040a0c0e0a0800000000040a0f01000000040401060e11000000040a06020b1003000002070c0b050810010002070f1107040d0000040a0c0c0e0e0700000404000001030906⟩
def a320 : Packed := ⟨(385,349),.north,0x40401010404000000040a08080a04000000040c10100a02000000040b0f140f0900000001070c1204000000050703060e11000001070c06020b1003000204070c0b050810010002070f1107040d0000040a0c0c0e0e0700000404000001030906⟩
def a360 : Packed := ⟨(379,347),.north,0x40401010404000000040a08080a04000000040c10100a02000000040b0f140f0900000001070c1204000000050703060e110000040b0d06020b100300040a0b0c0b0508110200040a101208050f0100040a0d0d0f100800000404000001030906⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a360 40 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a360 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a360 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLRLLLRLLRRRL
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLLLRLLRRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLLLRLLRRRL.blank_if_entry
