import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRRLRLRLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-264,710,9,12⟩,0xfffffffffffffffefe7f3fc7e78,⟨[.left,.left,.left,.right,.left,.left,.right,.right,.left,.right,.left,.right,.left,.right,.right,.left],by decide⟩,(0,4)⟩
def clock : Nat := 490967648
def period : Nat := 304

def a0 : Packed := ⟨(-258,710),.north,0x3030303000000000003070703000000030406080401030300050a0906030407000004080a08070706000004040a0d0d0804030000000a0e0a06060300000c0e0b06000000⟩
def a64 : Packed := ⟨(-260,718),.north,0x3030000000000000003070403030000000000050a09040000000304070b0602040300050a0906030508000004080b0a080908000004040c100e0a07040000000c100b07070400000d0f0c07000000⟩
def a128 : Packed := ⟨(-258,718),.south,0x3030000000000000003060301010303000001060a0504070300000104090b0a050000000306090b0703040300050a0b08040608000004080c0c090908000004040c100e0a07040000000c100b07070400000d0f0c07000000⟩
def a192 : Packed := ⟨(-256,716),.north,0x3030303000000000003070605030303000001060a0706070300020304090c0c070100030606090c0905050300060c0d090406080000060c0f0d090908000006060d110e0a07040000000c100b07070400000d0f0c07000000⟩
def a256 : Packed := ⟨(-262,718),.south,0x3030303000000000003070703000000030406080401000001050a0906030303000104080a0706070300030404090c0c070100030606090c0905050300060c0d090406080000060c0f0d090908000006060d110e0a07040000000c100b07070400000d0f0c07000000⟩
def a304 : Packed := ⟨(-258,714),.north,0x3030303000000000003070703000000030406080401030301050a0906030407030104080a08070706030304040a0d0d0804030306060a0e0a06060300060c0e0b0607080000060d100d0a0a08000006060d110e0a07040000000c100b07070400000d0f0c07000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a304 48 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a304 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a304 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLRRLRLRLRRL
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRRLRLRLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRRLRLRLRRL.blank_if_entry
