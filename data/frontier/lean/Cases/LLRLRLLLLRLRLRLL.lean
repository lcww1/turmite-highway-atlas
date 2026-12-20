import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLLLLRLRLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨335,-48,7,10⟩,0x3e7fffffe7cf9f3e7c,⟨[.left,.left,.right,.left,.right,.left,.left,.left,.left,.right,.left,.right,.left,.right,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 102545813
def period : Nat := 220

def a0 : Packed := ⟨(337,-46),.east,0x20201010000000205030304000002040500000000030606000000000308090000000003080a0000000003080a0000000003070b0000⟩
def a64 : Packed := ⟨(335,-40),.west,0x20202020100000205040403000001030504040400010304050000000205070700000002060c0c00000001070c0c00000001060a0a0000000004080b0000⟩
def a128 : Packed := ⟨(341,-44),.east,0x20202030302000205040507030002040505060500030606060000000509090700000206080c0c00000205090c0c00000205080a0a0000020204080b0000⟩
def a192 : Packed := ⟨(339,-46),.east,0x202010100000002050303040302020405050607030306060605060503080806060000030709090700000307090d0c000003070a0d0c000003070a0b0a0000020306090b0000⟩
def a220 : Packed := ⟨(339,-44),.east,0x20201010000000205030304030202040505060703030606060506050308090706000003080a0c09000003080a100f000003070b0f0e000003070a0d0c00000203060a0c0000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a220 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a220 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a220 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLLLLRLRLRLL
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLLLRLRLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLLLRLRLRLL.blank_if_entry
