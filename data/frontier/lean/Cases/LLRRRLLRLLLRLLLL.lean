import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLLRLLLRLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨924,-348,13,9⟩,0x1ffefffffffffdffefff7ff3ff800c,⟨[.left,.left,.right,.right,.right,.left,.left,.right,.left,.left,.left,.right,.left,.left,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 1184696827
def period : Nat := 380

def a0 : Packed := ⟨(926,-347),.east,0x20201010100000000000000020506050500000001010101020508090a0800000001040506070808080b0a00000001050b0a090b08070d0000000001060d0f0c0d0c090b00000000000000000000000e0c0000⟩
def a64 : Packed := ⟨(928,-343),.east,0x20303020000000000000000000308070402010000000000000003080a0706000000010101010205080b0d0900000001040506070808090d0b00000001050b0a090b09080d0000000001060d0f0c0d0d0c0e0000000000000000000000110f0000⟩
def a128 : Packed := ⟨(928,-347),.east,0x10101010101000000000000000104050504020100000000000001050a0805040200000000000001050a0a08070000000101010102060b0e0e090000000104050607080a0f110b00000001050b0a090b090c110000000001060d0f0c0d0d0d0e0000000000000000000000110f0000⟩
def a192 : Packed := ⟨(934,-345),.east,0x10101010101000000000000000104050504020100000000000001050a0805040200010101010102050a0a08070000010404020305070b0e0e09000001040705080a090a0f110b00000102060c0c0d0e0c0e110000000001060e100f10100f0e0000000000000000000000110f0000⟩
def a256 : Packed := ⟨(936,-343),.east,0x10101010101000000000000000104050504020100000000000002060a0805040200030404020204060a0a08070001050a08040506070b0e0e090001050a0906090a090a0f110b00010406080c0c0d0e0c0e110000010102070e100f10100f0e0000000000000000000000110f0000⟩
def a320 : Packed := ⟨(934,-345),.east,0x10101010101000000000000010305050504020101010101010407080a0805040201040506060708070a0a08070001050a09080907070b0e0e090001050a0c0a0b0a090a0f110b000104060b0f0c0d0e0c0e110000010102070e100f10100f0e0000000000000000000000110f0000⟩
def a380 : Packed := ⟨(928,-345),.east,0x20201010101000000000000020506050504020101010101020508090a0805040201040506070808080b0a08070001050b0a090b08070d100e090001060d0f0c0d0c090b11110b0002080a0d100d0e0e0c0e110000020404070e100f10100f0e0000000000000000000000110f0000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a380 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a380 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a380 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLLRLLLRLLLL
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLRLLLRLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLRLLLRLLLL.blank_if_entry
