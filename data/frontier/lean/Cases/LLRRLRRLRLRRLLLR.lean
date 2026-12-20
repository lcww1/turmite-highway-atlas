import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRLRLRRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨596,-33,7,8⟩,0xfdfbffffffbf7c,⟨[.left,.left,.right,.right,.left,.right,.right,.left,.right,.left,.right,.right,.left,.left,.left,.right],by decide⟩,(2,0)⟩
def clock : Nat := 832725667
def period : Nat := 164

def a0 : Packed := ⟨(598,-33),.east,0x10100000000000104000000010102070b00000104060a0b00000205090d00000002040a0d000000000206080000000000010000⟩
def a64 : Packed := ⟨(600,-29),.west,0x10100000000010204000000010204090c00020306070d0e000205080c1002000104070f10000001020509090000000101020000⟩
def a128 : Packed := ⟨(598,-27),.west,0x101020200000001040405000101020506090c01040508090d0e0104080c1012020102080c1212000001040709090000000101020000⟩
def a164 : Packed := ⟨(600,-33),.east,0x10102020000000104070700010102070b0c0c0104060a0b0e0e0205090d10120202040a0d1212000002060809090000000102020000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a164 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a164 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a164 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRRLRLRRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLRLRRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLRLRRLLLR.blank_if_entry
