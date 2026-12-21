import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLRLRLLLRRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨613,55,8,9⟩,0x6373ffffffffffcfc,⟨[.left,.left,.left,.left,.right,.left,.right,.left,.right,.left,.left,.left,.right,.right,.right,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 1007395618
def period : Nat := 220

def a0 : Packed := ⟨(615,63),.south,0x60a0000000000000b020500000002060f0604000002040a02000b000002080e0c07030000020809050200000002020202000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(617,57),.south,0x80c0000000000000e05050000000207110704000002050c03000b00020409100e08030002070c0a060300000207070402000000020202020000000000000000000000⟩
def a128 : Packed := ⟨(617,55),.south,0x80c0000000000000e06060000000308110906000002070f05030d0002050c14110a04000209100e08030000040b0a0603000000040503020000000000000000000000⟩
def a192 : Packed := ⟨(613,57),.south,0x80c0000000000000e06060000000308110906000003091005030d0002060f16130c0402040a12100a060202080e0c0703010102080905020000000202020200000000⟩
def a220 : Packed := ⟨(617,61),.south,0x80c0000000202000f0706000002060a120a070000030b1205040e0002060f16140d0402040a12100b070202080e0c0703020202080905020000000202020200000000⟩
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
end TurmiteLean.Highways.Frontier.LLLLRLRLRLLLRRRR
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLRLLLRRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLRLLLRRRR.blank_if_entry
