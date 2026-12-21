import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLRRLRRLRLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-215,449,12,10⟩,0x3f07f0ff1ff3ff7feffeff8798180,⟨[.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.right,.left,.right,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 1153275164
def period : Nat := 280

def a0 : Packed := ⟨(-206,450),.north,0x20204040000000000010103060d0e04000000000001070b01080e020000000101050c050e05070200000102080e040c090d0300000003080f0800070c05000000000000060f0b00000000000000000000080d00000000000000⟩
def a64 : Packed := ⟨(-212,456),.north,0x101010100000000000000030407070100000000010104070e1107010000000102080c01080e030100000203080e050e050702000002040a10050c090d03000000040b120900070c0500000000000209110c00000000000000000000090e00000000000000⟩
def a128 : Packed := ⟨(-214,456),.south,0x20204040000000000000003060d0d0300000000010104070f180f030000000102080c010a14090300000203080e050e070a03000002040a10050c090d03000000040b120900070c0500000000000209110c00000000000000000000090e00000000000000⟩
def a192 : Packed := ⟨(-214,456),.north,0x20202020000000000000003050a0a0200000000000005090f1209020000000101050a121a10050200000102080d020b15090300000203080e050e070a03000002040a10050c090d03000000040b120900070c0500000000000209110c00000000000000000000090e00000000000000⟩
def a256 : Packed := ⟨(-212,454),.south,0x20204040000000000010103060d0e04000000000001070b11180e020000000101050c151e15070200000102080e040c180c0300000203080e060f070b04000002040a10050c090d03000000040b120900070c0500000000000209110c00000000000000000000090e00000000000000⟩
def a280 : Packed := ⟨(-208,452),.north,0x20204040000000000010103060d0e04000000000001070b11180e020000000101050c151e15070200000102080e040c190d0300000203080f0810070c05000002040a10060f0b0e04000000040b120901080d0701000000000209110c00000101000000000000090e00000000000000⟩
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
end TurmiteLean.Highways.Frontier.LLLLLRRLRRLRLRRL
#print axioms TurmiteLean.Highways.Frontier.LLLLLRRLRRLRLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLRRLRRLRLRRL.blank_if_entry
