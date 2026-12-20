import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLRRRRLRRLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨261,-299,8,9⟩,0x8fcfffffefffffcfc,⟨[.left,.left,.left,.right,.left,.right,.right,.right,.right,.left,.right,.right,.left,.left,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 212185871
def period : Nat := 232

def a0 : Packed := ⟨(264,-291),.east,0x500000000000104080c000000000104060c070500000104060c0e0b00000104080908000000020604040602000002020101020200000000000000000000000000000000⟩
def a64 : Packed := ⟨(266,-297),.east,0x600000000000104090d000000000104070d0705000002070a0f0f0b000002090f0d09000000030b0a060602000003070502020200000002020000000000000000000000⟩
def a128 : Packed := ⟨(262,-297),.east,0x6000000000001040a0e000000020305090e07050002060a0e120f0b0002050b14120a000002050b0c080703000206070502020300020202020000000000000000000000⟩
def a192 : Packed := ⟨(264,-299),.east,0x6000000000002050a0e0000000304060b0f08060003070b1216110c0003060c17150b000003060c0e0b0903000308090805040300030303040100000000000000010000⟩
def a232 : Packed := ⟨(266,-293),.east,0x6000000020202050a0e0000020605070b0f08060104080c1216110c0104060c17150b000104060c0e0b0903010408090805040302060404060200000202010102020000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a232 40 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a232 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a232 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLRRRRLRRLLRL
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRRRLRRLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRRRLRRLLRL.blank_if_entry
