import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRLRRRLRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-231,590,8,9⟩,0xfcfefffffffff87878,⟨[.left,.left,.left,.right,.left,.left,.right,.left,.right,.right,.right,.left,.right,.left,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 244535741
def period : Nat := 196

def a0 : Packed := ⟨(-231,594),.east,0x303020200000000030705040000030301060a060000030707060b0e000003070a00000000000303050000000000000005000000⟩
def a64 : Packed := ⟨(-225,594),.east,0x3030202000202000409060400020604030a0e080000050908080e100000050a0b00000000030706070000000003030106000000⟩
def a128 : Packed := ⟨(-227,596),.east,0x3030202000000000309060403000303020a0e080500030708080e10080000050b0a080e100000050a0b00000000030706070000000003030106000000⟩
def a192 : Packed := ⟨(-229,598),.west,0x303020100000000030705030200030301060a060403030707060b0e080503070a0a080e10080303050b0a080e100000050a0b00000000030706070000000003030106000000⟩
def a196 : Packed := ⟨(-229,596),.east,0x303020200000000030705040300030301060a060503030707060b0e080503070a0a080e10080303050b0a080e100000050a0b00000000030706070000000003030106000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a196 4 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a196 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a196 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLRLRRRLRLLL
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLRRRLRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLRRRLRLLL.blank_if_entry
