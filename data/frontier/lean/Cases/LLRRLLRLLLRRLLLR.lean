import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLRLLLRRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨52,-625,6,6⟩,0x30ffff7df,⟨[.left,.left,.right,.right,.left,.left,.right,.left,.left,.left,.right,.right,.left,.left,.left,.right],by decide⟩,(-1,-1)⟩
def clock : Nat := 778403386
def period : Nat := 82

def a0 : Packed := ⟨(53,-621),.south,0xa02000000000c0300000a0e0a030000030708030000000102020000000000000000⟩
def a64 : Packed := ⟨(55,-623),.north,0xb0300000000110901000b10100a0200040a0d080200000307060100000101010100⟩
def a82 : Packed := ⟨(52,-622),.south,0xb0300000000120a02010b10110c0300040a0e0a0300000307080300000101020200⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a82 18 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a82 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a82 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLRLLLRRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRLLLRRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRLLLRRLLLR.blank_if_entry
