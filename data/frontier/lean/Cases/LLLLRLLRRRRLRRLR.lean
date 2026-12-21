import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLLRRRRLRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-819,199,11,8⟩,0x3ffffffffffffffbce0180,⟨[.left,.left,.left,.left,.right,.left,.left,.right,.right,.right,.right,.left,.right,.right,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 1126593466
def period : Nat := 320

def a0 : Packed := ⟨(-809,201),.north,0x3030303010103030000000308070505070803000006070d0b080d0d05010000000d0c0f0304000501000000000d01040000000000000000070400000000000000⟩
def a64 : Packed := ⟨(-811,203),.north,0x404040402020404000001060b0907080a0a040000070a120f0a0f0f06010000010e0e130504000501000000000e03050000000000000000080500000000000000⟩
def a128 : Packed := ⟨(-811,203),.north,0x303000003030101000000030806060705050604000001080f0b070a0d0b040000070c15100b111006010000010f0f140604000501000000000e03050000000000000000080500000000000000⟩
def a192 : Packed := ⟨(-815,205),.north,0x30300000404010103030003080607090707080803000109100c090b0f0f090300070d16120d111108050300010f10160704000501000000000e03050000000000000000080500000000000000⟩
def a256 : Packed := ⟨(-817,205),.south,0x3030303010100000303000308070504050400030806070c0a070a0b04000109100c0b0e10100b0400070d16120d11120a070400010f10160704000602000000000e03050000000000000000080500000000000000⟩
def a320 : Packed := ⟨(-811,203),.north,0x3030303010103030303000308070505070803030806070d0b080d0d05010109100d0c0f13140d0501070d17130d11140d090803010f10160704000703030300000e03050000000000000000080500000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a320 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a320 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLLRRRRLRRLR
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLRRRRLRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLRRRRLRRLR.blank_if_entry
