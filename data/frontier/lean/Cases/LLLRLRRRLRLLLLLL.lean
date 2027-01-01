import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLRRRLRLLLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-2417,886,13,8⟩,0x1ffbffdffe7ff3ff9fbfc3ec1c,⟨[.left,.left,.left,.right,.left,.right,.right,.right,.left,.right,.left,.left,.left,.left,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 45318063630
def period : Nat := 280

def a0 : Packed := ⟨(-2405,887),.north,0x3030303000000000000000000040708030003030303000000000809070303070a0903000000000e070408080b00090100000a0d0a06000000000f0801000000090500000000000a08030000⟩
def a64 : Packed := ⟨(-2411,893),.north,0x202000000000000000002020103060400000000000000020604050905010000000000000005080905030503030300000000090a070304080a0903000000000f080408080b00090100000b0e0b07000000000f08010000000a0600000000000a08030000⟩
def a128 : Packed := ⟨(-2417,891),.south,0x202020200000000000002020103060602000202010100020604050906020103060400000005080905030604050904000000090a070304080a0b09040000000f080408080b000a0503000b0e0b07000000000f08010000000a0600000000000a08030000⟩
def a192 : Packed := ⟨(-2409,893),.north,0x202020200000000000002020204060602000202020200020605060906020205070602000005090a050407060a0e06000000090b080405090b0e0e060000000f080509080b000b0706020b0e0b07000000000f09020202000a0600000000000a08030000⟩
def a256 : Packed := ⟨(-2411,889),.north,0x3030303000000000000020202040708030003030303000206050609070303070a0903000005090a050408080b1009010000090b0804050a0c0e0f080100000f080509090c000d0a08030b0e0b0700000000100d050303000a0600000000000b0a040000⟩
def a280 : Packed := ⟨(-2407,889),.north,0x3030303000000000000020202040708030003030303000206070809070303070a09030000060c0e070408080b10090100000a0d0a06060a0c0e0f0801000010090509090c000d0a08030b0e0b0700000000100d050303000a0600000000000b0a040000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a280 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a280 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a280 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLRRRLRLLLLLL
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRRLRLLLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRRLRLLLLLL.blank_if_entry
