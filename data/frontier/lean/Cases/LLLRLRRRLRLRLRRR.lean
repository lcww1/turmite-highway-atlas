import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLRRRLRLRLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨817,-135,8,9⟩,0x1b1e6f7ffefffffcfc,⟨[.left,.left,.left,.right,.left,.right,.right,.right,.left,.right,.left,.right,.left,.right,.right,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 1485908170
def period : Nat := 196

def a0 : Packed := ⟨(817,-127),.south,0x9000000000003060c0000000000050a000500000203070d0f0e000002060a0d0a000000020607070602000002020202020200000000000000000000000000000000⟩
def a64 : Packed := ⟨(821,-133),.north,0xa010000000003070d0000000000070c000500000305090e0f0e000004090c0e0a000000050b0b090602000206080703020200020203030000000000000000000000⟩
def a128 : Packed := ⟨(819,-131),.north,0xa010000000003070d0000000000070c000500000305090e0f0e000105090c0e0a000203070d0d0a060202060a0d0a03020202060707060200000202020202020000⟩
def a192 : Packed := ⟨(821,-127),.north,0x101000a010000000205080e000000000009100407000003060c1314100001050a10150e000203070d0f0e090302060a0d0a03030302060707060200000202020202020000⟩
def a196 : Packed := ⟨(819,-129),.south,0x202000a010000000206090e000000000009100407000003060c1314100001050a10150e000203070d0f0e090302060a0d0a03030302060707060200000202020202020000⟩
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
end TurmiteLean.Highways.Frontier.LLLRLRRRLRLRLRRR
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRRLRLRLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRRLRLRLRRR.blank_if_entry
