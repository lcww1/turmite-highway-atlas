import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLLRLLLLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1175,-340,9,15⟩,0x43e3f1f8fcfeff7fbfdfeff7fbffffff,⟨[.left,.left,.right,.right,.left,.right,.left,.left,.right,.left,.left,.left,.left,.right,.right,.left],by decide⟩,(-1,-1)⟩
def clock : Nat := 6968638277
def period : Nat := 218

def a0 : Packed := ⟨(-1175,-326),.west,0xf090603000000000f000b0502000000000f0d0c050000000000000c090400000000060a0904020000000a07050402000000000907050200000000000907040100000000000908050100000000000a07050100000000000805020100000000000402010000000000010101000000000000000000000000000000⟩
def a64 : Packed := ⟨(-1173,-330),.west,0x1000000000f090604010000000f000b0605020000000f0d0c070402000000000c0b0702000000060a0c09050100000a07050807020100000908070503010000000908060301000000000908050100000000000a07050100000000000805020100000000000402010000000000010101000000000000000000000000000000⟩
def a128 : Packed := ⟨(-1169,-338),.east,0x1000000000f090604010000000f000b0605020000000f0d0c070402000000000c0b0802000000060a0c09060200000a07050807030200000908070504020000000908070502000000000908070401000000000a07080501000000000907060501000000000706040201000000020404020100000000010101010000000000⟩
def a192 : Packed := ⟨(-1171,-330),.east,0x1000000000f090604010000000f000c0705020000000f0d0e0a0502000000010d0d0c05000000070c0f0c090400000c09060a09040200000b0a070504020000000a09070502000000000a09070401000000000c09080501000000000b0a070501000000000708050201000000020404020100000000010101010000000000⟩
def a218 : Packed := ⟨(-1176,-327),.west,0x100000000100a07050200000010020f090603000000100f100b0502000000020f0d0c05000000070d100c090400000c09060a09040200000b0a070504020000000a09070502000000000a09070401000000000c09080501000000000b0a070501000000000708050201000000020404020100000000010101010000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a218 26 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a218 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a218 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLLRLLLLRRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLRLLLLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLRLLLLRRL.blank_if_entry
