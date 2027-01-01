import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRRLRRLLRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1787,34,10,11⟩,0x3f1fcff7fdff3fcffffffe3f0f8,⟨[.left,.left,.left,.right,.right,.right,.left,.right,.right,.left,.left,.right,.left,.left,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 25011236752
def period : Nat := 284

def a0 : Packed := ⟨(-1782,34),.north,0x1010303000000000002040708030000000103050a0c060200000000060a0d070402000000000d0f070503000000070f060d0705010000000f0a060f090301000000000005000702000000000000030a040100000000⟩
def a64 : Packed := ⟨(-1786,42),.south,0x1010101000000000002030504000000010103050809030000000205060a0c060200000000070c0e070402000000000e130a0503000000070f07120c06010000000f0a06130e0401000000000006030902000000000000040c050100000000⟩
def a128 : Packed := ⟨(-1780,38),.north,0x1010303000000000002040708030000010103050a0c060200000205060a0d070402000000070c0e070503000000000e140c0705010000081109130e0903010000100c07130f0602000000000006030a03000000000000040c050100000000⟩
def a192 : Packed := ⟨(-1782,42),.north,0x1010303000000010102040708030000010205060a0c060200000205070c0e070402000000070e130a0503000000000f17120c0601000008110914130e04010000100c0714130902000000000006040c05010000000000040c050201000000⟩
def a256 : Packed := ⟨(-1784,38),.north,0x1010303000000000002040708030000010103050a0c060200010205060a0d070402000205070c0e070503000000070e130b0705010000000f17120d0803010008110914130f06020000100c0714130a03000000000006040c05010000000000040c050201000000⟩
def a284 : Packed := ⟨(-1784,36),.north,0x1010303000000000002040708030000010103050a0c060200010205060a0d070402000205070d0f070503000000070f160d0705010000000f1a160f0903010008110916151007020000100c0714130a04010000000006040c05020100000000040c050201000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a284 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a284 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a284 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRRLRRLLRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRRLLRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRRLLRLLLR.blank_if_entry
