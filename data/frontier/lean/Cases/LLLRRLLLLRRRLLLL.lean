import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLLLLRRRLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-492,99,12,8⟩,0x19e3ff7ffffffff7ff3ff1ff,⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.right,.left,.left,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 928149620
def period : Nat := 420

def a0 : Packed := ⟨(-484,106),.south,0x40d00000e0701000000000007010c05000802000000050a00070b050e060200000103040a0d0f050e050100000000020306070b0b03010000000000010102020202000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-488,102),.north,0x71000000e0701000000000009040d06010802000000050a0007100b0f060200000103040a0d130a0f060200000000020306070b0f08020000000000010102030707010000000000000000010101010000000000000000000000000000⟩
def a128 : Packed := ⟨(-488,102),.north,0x71000000e0701000000000009040d06010903000000050a0007100b130b0502000103040a0d130a140f0802000000020306070c130f070100000000010102040a09020100000000000000010101010000000000000000000000000000⟩
def a192 : Packed := ⟨(-486,102),.south,0x71000000f0802010000000009040d07040c05010000050a0007110c150e0602000103040a10170b151008020000000203090c0f1510070100000000010206070b0b030100000000000101020202020000000000000000000000000000⟩
def a256 : Packed := ⟨(-490,100),.south,0x81100000f080201000000010a071007040c05010000060b0009140d160f0602000205050a1017101b11080200010103040a0d131a11080200000000020306070b0d060200000000000101020203030000000000000000000000000000⟩
def a320 : Packed := ⟨(-488,100),.south,0x81100000f080201000000010a071007040c05010000060b0009140d160f0703000205050a1017101b130b0502010103040a0d131a140d0602000000020306070c130d0501000000000101020309090201000000000000000101010100⟩
def a384 : Packed := ⟨(-488,100),.south,0x81100000f080201000000010a071007040f08020100060b0009140d17140e07010205050a1017111c15100802010103040a0e151b150e0602000000020307090e150e050100000000010103050b0b0301000000000000000202020200⟩
def a420 : Packed := ⟨(-486,104),.south,0x81100000f080201000000010a081107040f08020100060b010a140d17140e07010205060b1017111c15100802010205050a10171b150e060200010103040a0d0f150e050100000000020306070b0b0301000000000001010202020200⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a420 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a420 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append (Zone.Leg.append part192 part256) (Zone.Leg.append part320 part384)))
theorem closes : band.checked a0 a420 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLLLLRRRLLLL
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLLLRRRLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLLLRRRLLLL.blank_if_entry
