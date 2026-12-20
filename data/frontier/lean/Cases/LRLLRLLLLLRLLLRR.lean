import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLRLLLLLRLLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨364,-562,8,9⟩,0x60fcfffffffefefefc,⟨[.left,.right,.left,.left,.right,.left,.left,.left,.left,.left,.right,.left,.left,.left,.right,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 658494931
def period : Nat := 252

def a0 : Packed := ⟨(364,-557),.east,0x2000000000000000205080c0000000001020800040100000104050a0d0b00000102020207080000000001040500000000000102020000000000000000000000000000000000⟩
def a64 : Packed := ⟨(370,-559),.east,0x2000000000000000205080c00000000010208010602000001050b11100d00000204080809090000010102050600000000010405030000000001030301000000000001010000⟩
def a128 : Packed := ⟨(366,-557),.east,0x103000000000000020708090d0000000205080c020702000102081014120d000104050a0c0b090001020202060700000000010405030000000001030301000000000001010000⟩
def a192 : Packed := ⟨(370,-557),.east,0x103000000000000020708090d0000000306080c020702010203081116120d0102050b110e0b090104050808070700010202020506030000000104050301000000010202010000⟩
def a252 : Packed := ⟨(366,-559),.east,0x103000000000001030708090d0000020708090d0207020205080c1217120d0102081014110d090104050a0d0b0900010202020708030000000104050301000000010202010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a252 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a252 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a252 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLLRLLLLLRLLLRR
#print axioms TurmiteLean.Highways.Frontier.LRLLRLLLLLRLLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLRLLLLLRLLLRR.blank_if_entry
