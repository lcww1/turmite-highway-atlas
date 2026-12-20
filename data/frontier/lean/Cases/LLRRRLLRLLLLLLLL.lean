import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLLRLLLLLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-24,39,11,9⟩,0x1fffffffffffff1fe1fc0f81e,⟨[.left,.left,.right,.right,.right,.left,.left,.right,.left,.left,.left,.left,.left,.left,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 179598898
def period : Nat := 224

def a0 : Packed := ⟨(-21,39),.north,0x1010101010100000000010204030304020100000005060608070404020100000000000b0704040401000000000000060808040100000000000000000a040100000000000000000603010000⟩
def a64 : Packed := ⟨(-19,43),.north,0x202020202020000000002050705050503020000000608080a080404030200000000000c080608080300000000000007090c0a0300000000000000000b060200000000000000000704010000⟩
def a128 : Packed := ⟨(-21,41),.north,0x101010101010101000000010405050303040201000002060a08080704040201000608090b0b0704040401000000000c080608080401000000000007090c0a0401000000000000000b070401000000000000000704020100⟩
def a192 : Packed := ⟨(-17,47),.north,0x101010203020202000000010405060608070302000002060a090a0b07040302000608090b0c0806080803000000000c0807090c0a03000000000007090c0b0602000000000000000b070401000000000000000704020100⟩
def a224 : Packed := ⟨(-23,41),.north,0x1010101010100000101010204030304020100010405060608070404020102060a090a0b07040404010608090b0c0806080804010000000c0807090c0a04010000000007090c0b0603010000000000000b070402010000000000000704020100⟩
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
end TurmiteLean.Highways.Frontier.LLRRRLLRLLLLLLLL
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLRLLLLLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLRLLLLLLLL.blank_if_entry
