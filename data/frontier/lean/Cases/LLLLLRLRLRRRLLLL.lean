import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLRLRLRRRLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-300,586,9,11⟩,0x7e3f9feffffffdfcfe3f0fc33,⟨[.left,.left,.left,.left,.left,.right,.left,.right,.left,.right,.right,.right,.left,.left,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 1434481420
def period : Nat := 396

def a0 : Packed := ⟨(-300,586),.south,0x30303030000000000030b0b080502020000040d020f0c08040000040c0109070d000000020a0f09020000000002060d050c000000000003090207000000000000040d060a00000000000200000608⟩
def a64 : Packed := ⟨(-294,592),.north,0x50503030000000001070e0b080503030001060f06120e0b050000050d050e0a0f000000020a110c030000000002060f070c000000000003090308000000000000040d070b00000000000200000709⟩
def a128 : Packed := ⟨(-296,590),.south,0x30303030000000000030b0a060400000000030b110d090503030003091108130e0b050002080e060f0a0f000002040a110c030000000002060f070c000000000003090308000000000000040d070b00000000000200000709⟩
def a192 : Packed := ⟨(-294,592),.south,0x50503030000000001070e0a060400000001060d15110905030300040a160f150e0b05000209120b110a0f000002050e140c030000000003070f070c000000000003090308000000000000040d070b00000000000200000709⟩
def a256 : Packed := ⟨(-296,592),.south,0x50503030000000001070e0b080502020001060d16140c08050300040b1710170f0b0500020a140c110a0f0000020610160d0300000000030913090c0000000000040d0608000000000002080f070b00000000020400000709⟩
def a320 : Packed := ⟨(-296,594),.south,0x30303030000000000030b0a060400000000030b100b080502020003090e16140c08050302080d1811170f0b0502050c150c110a0f0000030710160d0300000000030913090c0000000000040d0608000000000002080f070b00000000020400000709⟩
def a384 : Packed := ⟨(-294,588),.north,0x30303030000000000030b0b080502020000040d120f0c08040200040c1119170d080503020a0f1912170f0b0502060d150c110a0f0000030912160d0300000000040c15090c0000000000060f0608000000000103080f070b00000000020400000709⟩
def a396 : Packed := ⟨(-298,588),.south,0x30303030000000000030b0b080502020000040d120f0c08040200040c1119170d080503020a0f1912170f0b0502060d150c110a0f0000030912170e0300000000040d160a0d0000000002080f0608000000000204080f070b00000000020400000709⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a396 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a396 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append (Zone.Leg.append part192 part256) (Zone.Leg.append part320 part384)))
theorem closes : band.checked a0 a396 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLRLRLRRRLLLL
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLRLRRRLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLRLRRRLLLL.blank_if_entry
