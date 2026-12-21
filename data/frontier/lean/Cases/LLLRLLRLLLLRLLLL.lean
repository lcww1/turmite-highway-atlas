import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRLLLLRLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1309,-409,9,11⟩,0x187c3f1f9fdfeffffffdfeff,⟨[.left,.left,.left,.right,.left,.left,.right,.left,.left,.left,.left,.right,.left,.left,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 6166262897
def period : Nat := 340

def a0 : Packed := ⟨(-1301,-406),.west,0xc070300000000000c0e0903000000000007070603000000000c060606030000000d08070604010000000c08060704010000080807060607030000030303030303030000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-1307,-400),.east,0x10100000000000c080401000000000c110c030000000000070a0903000000000f0a0807030000000d0b100c04010000000c090b0b04010000090909070607030000040404040303030000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-1303,-406),.east,0x30300000000000c080703000000000c110c040100000000070a0904010000000f0a0807060300000d0b100c06060300000c0a0d0c0604010009090a0a0707040100040404050404070300000000000101030300000000000000000000⟩
def a192 : Packed := ⟨(-1309,-402),.west,0x30300000000030f080703000000000f170f040100000000090e0c0502000000110d0907070400000e0d110c06060300000d0c0e0c06040100090b0f0c0707040100040608070404070300000001010101030300000000000000000000⟩
def a256 : Packed := ⟨(-1309,-406),.west,0x30300000000030f080703000000000f170f050200000000090e100c07030000110d090c0e0903000e0d110c07070603000d0c0e0c06060603090b0f0c0707060400040608070404070300000001010101030300000000000000000000⟩
def a320 : Packed := ⟨(-1303,-408),.west,0x30300000000030f080703000000000f170f050200000000090e100c07030000110d090c0e0903000e0d110c07070603000d0c0e0c06060603090b0f0c070706040104060a090606070401000205060606060703000202030303030303⟩
def a340 : Packed := ⟨(-1303,-408),.west,0x30300000000030f080703000000000f170f050200000000090e100c07030000110d090c0e0903000e0d110c07070603000d0c0e0c06060603090b0f0d080706040104070c0c0806070401000408080706060703000303030303030303⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a340 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a340 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a340 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLRLLLLRLLLL
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLLLLRLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLLLLRLLLL.blank_if_entry
