import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLRLRRLRLLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-50,491,11,10⟩,0x3fffffffe3fcff8ff0fe01c03006,⟨[.left,.right,.left,.left,.right,.left,.right,.right,.left,.right,.left,.left,.left,.right,.right,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 210127568
def period : Nat := 212

def a0 : Packed := ⟨(-42,496),.north,0x10202020201000000000000000005050301000000000000080b0a0602000000000000000d090704000000000000000009080500000000000000000000000001000000000000000000000100000000000000000000000000⟩
def a64 : Packed := ⟨(-46,498),.north,0x1010000000000000000010303010000010202020203050502000000000005050606040200000000090c0b0905030200000000000e0a0806030200000000000009080501010000000000000000000001000000000000000000000100000000000000000000000000⟩
def a128 : Packed := ⟨(-44,498),.north,0x1010000000000000000010303010000010202020305070602000000000006080907060400000000090d0c0b08070500000000000e0a0a0a060402010000000009090601030301000000000000000003020000000000000000000302000000000000000000010100⟩
def a192 : Packed := ⟨(-46,498),.north,0x10101010101010100000002040404020204030100000205050506080906020000000000060a0c09070400000000090e0d0b09080500000000000f0b0b0c07040201000000000a0a0702030301000000000000000003020000000000000000000302000000000000000000010100⟩
def a212 : Packed := ⟨(-44,498),.north,0x101010202020201000000020404050505050301000002050505080b0a06020000000000060b0d09070400000000090e0d0b09080500000000000f0b0b0c07040201000000000a0a0702030301000000000000000003020000000000000000000302000000000000000000010100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a212 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a212 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a212 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLLRLRRLRLLLRRR
#print axioms TurmiteLean.Highways.Frontier.LRLLRLRRLRLLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLRLRRLRLLLRRR.blank_if_entry
