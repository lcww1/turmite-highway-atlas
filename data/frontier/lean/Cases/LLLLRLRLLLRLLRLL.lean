import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLRLLLRLLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨252,466,6,8⟩,0xffffbefbefbc,⟨[.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.right,.left,.left,.right,.left,.left],by decide⟩,(1,1)⟩
def clock : Nat := 710292605
def period : Nat := 150

def a0 : Packed := ⟨(253,468),.east,0x20202020200020808070000020a020f000002090308000004090e060000040a0c00000002080c0000⟩
def a64 : Packed := ⟨(255,472),.west,0x40302020200040c0a070000030d040f0004070b040800040a0c10080002080c0e02000204090d0000⟩
def a128 : Packed := ⟨(253,472),.west,0x20202020000020808070402020a110d0900020912050f0004090e050800040a0c10080002080c0e02000204090d0000⟩
def a150 : Packed := ⟨(254,469),.east,0x20202020202020808070704020a120f0a0002091308110004090e060a00040a0c10080002080c0e02000204090d0000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a150 22 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a150 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a150 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLRLLLRLLRLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLLLRLLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLLLRLLRLL.blank_if_entry
