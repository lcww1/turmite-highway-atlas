import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLRRLLRRRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨270,-937,13,10⟩,0x18e1e71ffdffff9ffcffc7fc3fe1fc0,⟨[.left,.right,.right,.left,.right,.left,.right,.right,.left,.left,.right,.right,.right,.left,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 2187449062
def period : Nat := 220

def a0 : Packed := ⟨(271,-929),.south,0xa0a000000000004000000000b0e0e0d00000001020000000a070e0109040000010203000b0d0a090a0702000001030607060c0d050200000000010307080606060401000000000103030707010001000000000001010103030100000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(281,-931),.south,0xb0b000000010205000000000c0f0f0e00000305030000000a080f0109040002030203000b0d0b0a0a0702000102030607060d0f070300000001020307080607080602000000010203030808020101000000000103020204040301000000000001010101000001010000000000000000000000000000000000⟩
def a128 : Packed := ⟨(281,-931),.north,0xb0b000000010205000000000c0f0f0e00000305030000000a080f0109040003040203000b0d0b0a0a0702010203050708070d0f07030000010203050a0b0808080602000001020406060b0a030101000000010204050405050301000000000103020203010001010000000001010101010100000000000000⟩
def a192 : Packed := ⟨(275,-931),.north,0xb0b000000010205000000000c0f0f0e00000306040000000a080f0109040004050304000b0d0c0b0a070201020305090a070e1108030000010203060b0d0a090a0702000001030607060c0d050202000000010307080606060401000000000103030707010001010000000001010103030100000000000000⟩
def a220 : Packed := ⟨(273,-931),.south,0xb0b000000010205000000000c11110e00000306040000000a0a13040b050004050304000b0e0e0d0c090301020305090a070e1109040000010203060b0d0a090a0702000001030607060c0d050202000000010307080606060401000000000103030707010001010000000001010103030100000000000000⟩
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
end TurmiteLean.Highways.Frontier.LRRLRLRRLLRRRLLL
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRRLLRRRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRRLLRRRLLL.blank_if_entry
