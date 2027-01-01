import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRLRRLLRRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1941,578,11,10⟩,0xffbfffffffffffff3feff9fe1f8,⟨[.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.right,.right,.right,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 66136987476
def period : Nat := 492

def a0 : Packed := ⟨(-1934,578),.north,0x20204040202000000010406090b0d0b03010000060c010202040f060100000a02090a0a07000601000000000a0c08060e0401000000000f0a050e080300000000020c08040b040000000000000a0401090200000000⟩
def a64 : Packed := ⟨(-1934,582),.north,0x20204040202000000010406090b0d0b03010000060c0102020410070100000a02090b0b07010903000000000b0f0a0611090300000001110d070f0c0701000000030e0a060d060201000000000b05020a0301000000⟩
def a128 : Packed := ⟨(-1936,584),.south,0x10102020101000000000203060808060100000104060a0e111007020000060c0204050712090200000a020a0d0c07020a03000000000b0f0a0611090300000001110d070f0c0701000000030e0a060d060201000000000b05020a0301000000⟩
def a192 : Packed := ⟨(-1936,584),.south,0x1010101000000000000020307070302000000000204090e100b0200000104060a1013140d040000060c02040507120b0400000a020a0d0c07020a03000000000b0f0a0611090300000001110d070f0c0701000000030e0a060d060201000000000b05020a0301000000⟩
def a256 : Packed := ⟨(-1936,584),.south,0x10101010000000000000203070704030000000002040b10110e0501000104060b13161611080100060c03050609140f0801000a020b0e0d09040c05010000000b100b0712090300000001110d070f0c0701000000030e0a060d060201000000000b05020a0301000000⟩
def a320 : Packed := ⟨(-1932,582),.south,0x101010100000000000003050808050300000000030a1112120f0601000104081118181712090100060d0407080915110901000a020c100e09040d06010000000c120c0712090300000001110e080f0c0701000000030e0a060d060201000000000b05020a0301000000⟩
def a384 : Packed := ⟨(-1940,584),.south,0x20203030202000001010406090a0b0a02000102060c111212130c030002060a12181817120a0200070e0407080915110901000b030c100e09040d06010000000c120c0712090300000001110e080f0c0701000000030e0a060d060201000000000b05020a0301000000⟩
def a448 : Packed := ⟨(-1940,582),.south,0x20204040202000001010406090b0d0b03010102060c111212140f060102060a12191a1a17100601070e04070a0c18160e04010b030c100f0a040d07020000000c120c0712090300000001110e080f0c0701000000030e0a060d060201000000000b05020a0301000000⟩
def a492 : Packed := ⟨(-1936,580),.north,0x20204040202000001010406090b0d0b03010102060c111212140f060102060a12191a1a17100601070e04070a0c18160e04010b030c100f0a050e08030000000c120c08140b0400000001110f0a14110902000000030e0b08120b0402000000000b05020a0402000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a448 64 := Zone.leg (by decide +kernel)
theorem part448 : band.Leg a448 a492 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a492 period :=
  (Zone.Leg.append (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192)) (Zone.Leg.append (Zone.Leg.append part256 part320) (Zone.Leg.append part384 part448)))
theorem closes : band.checked a0 a492 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRRLRRLLRRRLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRRLRRLLRRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRLRRLLRRRLL.blank_if_entry
