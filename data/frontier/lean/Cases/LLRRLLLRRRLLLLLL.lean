import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLLRRRLLLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1161,-897,13,9⟩,0x601f01fe7ffffffffffffffefff,⟨[.left,.left,.right,.right,.left,.left,.left,.right,.right,.right,.left,.left,.left,.left,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 4560032293
def period : Nat := 440

def a0 : Packed := ⟨(-1149,-892),.west,0xe09040200000000000000000a030c060200000d00000b0b0b0f040e05010000090a0a090705070b0b0401000004030304020204030304010000010101010101010101010100000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-1157,-894),.west,0xe09040200000000000000000a030c060200000e00000d0d0c10040e060200000a0b0b0b0b08080c0f0902000004040405050505050809020000010101020202020202020200000000000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-1159,-890),.west,0x10100000000000000000e09060401000000000000000a030d080401000e00000d0d0c10040f080401000a0b0b0b0b08080c110c04010004040406060606060a0a040100010102040404040403030401000000010101010101010101010000000000000000000000000000⟩
def a192 : Packed := ⟨(-1157,-892),.west,0x10100000000000000000f0b080601000000000000000e09100b0601000e00000d0d0d150b120a0501000a0b0b0b0c0a0a0f140e05010004040406070707070b0b040100010102040404040403030401000000010101010101010101010000000000000000000000000000⟩
def a256 : Packed := ⟨(-1161,-894),.west,0x10100000000000000000f0b080601000000000000000e09110c0601000e00000d0d0d150e170b0502010a0b0b0b0c0a0a13190f07040104040406070707080d110a0300010102040404040405090902000000010101010101020202020000000000000000000000000000⟩
def a320 : Packed := ⟨(-1155,-894),.east,0x10100000000000000000f0b080601000000000000000e09110c0702000e00000d0d0d150e170e0904020a0b0b0b0c0a0a141a130c0602040404060707070a0f140e05010101020404040405070b0b04010000010101010102040303040100000000000000010101010101⟩
def a384 : Packed := ⟨(-1149,-896),.east,0x10100000000000000000f0b080601000000000000000e09110c0702000e00000d0d0d150e170e0904020a0b0f0f0d0b0b151a130c060204050a0e0c0a0a0b0f140e05010103050909070605070b0b04010001020202020102040303040100000000000000010101010101⟩
def a440 : Packed := ⟨(-1151,-894),.west,0x10100000000000000000f0b080601000000000000000e09110c0702000e00000d0d0d150e170e0904020d0e0f0f0d0b0b151a130c0602080d0d0f0d0b0b0b0f140e05010308090a0a090705070b0b04010102040303040202040303040100010101010101010101010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a440 56 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a440 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append (Zone.Leg.append part192 part256) (Zone.Leg.append part320 part384)))
theorem closes : band.checked a0 a440 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLLRRRLLLLLL
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLRRRLLLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLRRRLLLLLL.blank_if_entry
