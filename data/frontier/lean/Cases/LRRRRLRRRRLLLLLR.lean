import Propagation

namespace TurmiteLean.Highways.Frontier.LRRRRLRRRRLLLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨69,-795,15,8⟩,0x6001fec2ffe7ffefffffffdfffbfff,⟨[.left,.right,.right,.right,.right,.left,.right,.right,.right,.right,.left,.left,.left,.left,.left,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 1657747957
def period : Nat := 308

def a0 : Packed := ⟨(83,-790),.west,0xb0b0000000000000000000000000a07070a0a0a0a0a0003080000000009000408070706060a000f05000000050a09050404030305070a06000000030606020202020202030303010000010000010101010101010101010000000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(75,-790),.west,0xc0c0000000000000000000000000b08080b0b0b0b0b000308000000000a00050b0b0b0b0b0b000f05000000050a0a070708080908070a06000000030606020203030404030303010000010000010101010101010101010000000000000000000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(73,-794),.east,0xc0c0000000000000000000000000b08080b0b0b0b0b000409000000000a00050b0b0b0b0b0c021308010000050a0a0707080809090a100f05000003060602020303040405070a060000010000010101010101010203030100000000000000000000000001010100000000000000000000000000000000⟩
def a192 : Packed := ⟨(77,-792),.west,0xc0c0000000000000000000000000b08080b0b0b0b0b000409000000000a00050b0b0b0b0b0c021308010000050a0a07070a0a09090a100f05000003060905040805040405070a060000010004090805020202020303030100000001050501010101010101010100000000000000000000000000000000⟩
def a256 : Packed := ⟨(71,-792),.east,0xc0c0000000000000000000000000b08080b0b0b0b0b000409000000000a00050b0b0b0b0b0c021409010000050a0a07070a0a0a0a0a1212070100030609050408070706060a0f0d0500010004090805040403030507090500000001050501010101010102020100000000000000000000000000000000⟩
def a308 : Packed := ⟨(81,-792),.west,0xc0c0000000000000000000000000b08080b0b0b0b0b000409000000000a00050b0b0b0b0b0c021409010000060b0a07070a0a0a0a0a1213080100060a09050408070706060a100f05000303050a09050404030305070a0600000103060602020202020203030301000101000001010101010101010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a308 52 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a308 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a308 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRRRLRRRRLLLLLR
#print axioms TurmiteLean.Highways.Frontier.LRRRRLRRRRLLLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRRRLRRRRLLLLLR.blank_if_entry
