import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLLRRLLLRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-708,1438,14,10⟩,0xffc3ff8fff3ffefffdfbf7f187e00fc00f0,⟨[.left,.left,.right,.right,.right,.left,.left,.right,.right,.left,.left,.left,.right,.left,.right,.left],by decide⟩,(2,2)⟩
def clock : Nat := 9307246484
def period : Nat := 256

def a0 : Packed := ⟨(-704,1438),.north,0x203030200000000000000000000030807040202020000000000000003080907070503030302000000000205090c0c0006060604020100000002080d0e0f0000000606000000000207090d020f00000000000000000003040b01010000000000000000000000090b0f0400000000⟩
def a64 : Packed := ⟨(-698,1442),.south,0x1010101010100000000000000000104040404010000000000000000010509090602020200000000000001060c0c080705030303020000000207080a0d0c0006060604020100020303080e0f0f0000000606000000000207090e030f00000000000000000003040b02030100000000000000000000090b110600000000⟩
def a128 : Packed := ⟨(-698,1444),.south,0x10101010101000000000000000001040505040201010100000000000105090a0804040402010101000001060c0c0b0a06050505050301000207090b100f00070707070502000203030910100f0000000707000000000207090e030f00000000000000000003040b02030100000000000000000000090b110600000000⟩
def a192 : Packed := ⟨(-698,1444),.north,0x203030200000000000000000000030807040201010000000000000003080907060402010101000000000205090b0a0804040402010101000002080d0c0b0a06050505050301000207090b100f00070707070502000203030910100f0000000707000000000207090e030f00000000000000000003040b02030100000000000000000000090b110600000000⟩
def a256 : Packed := ⟨(-702,1440),.north,0x203030200000000000000000000030807040202020000000000000003080907070503030302000000000205090c0c0a06060604020101000002080d0e0f0c06050606050301000207090d120f00070707070502000203040b11111000000007070000000003090b0f041000000000000000000004050c040502000000000000000000000a0c120700000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a256 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a256 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLLRRLLLRLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLRRLLLRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLRRLLLRLRL.blank_if_entry
