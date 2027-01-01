import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLRLLLLRLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1121,3767,11,11⟩,0x1ff3ffffffffff3fe7fcfd9f83f03e0,⟨[.left,.right,.right,.left,.right,.left,.right,.left,.left,.left,.left,.right,.left,.right,.right,.left],by decide⟩,(2,2)⟩
def clock : Nat := 95846848267
def period : Nat := 248

def a0 : Packed := ⟨(1126,3767),.east,0x1010101000000000000000103020204000000000101010204000000000000010302010500000000010202020404050000000002040505000606000000000204050a000000000000000204050b00000000000000020507080000000000⟩
def a64 : Packed := ⟨(1124,3775),.east,0x1010103030100000000000103020405020000000101010203020305000000010302010204000000010101020302010500000001030302020404050000000103040505000606000000010304060b000000000000000407080d00000000000000030809090000000000⟩
def a128 : Packed := ⟨(1130,3771),.west,0x1010103030100000000000104040405020000000101010506020305000000010302040605000000010202020305080900000102040403030609090000010304040606000707000001030404060b000000000001010407080d00000000000000030809090000000000⟩
def a192 : Packed := ⟨(1130,3767),.east,0x1010101000000000000000103020204030100000101010204040506020000010302010506030405010202020303050706000002040403030406090900000204040605030609090000020404050706000707000002050504060b000000000001030607080d00000000000000040809090000000000⟩
def a248 : Packed := ⟨(1128,3769),.east,0x1010101000000000000000103020204030100000101010204040506020000010302010506030405010202020404050706000002040505060606090900000204050a0b0606090900000204050b0f090007070000020507080a0c000000000001040707080d00000000000001040809090000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a248 56 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a248 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a248 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRLRLLLLRLRRL
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRLLLLRLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRLLLLRLRRL.blank_if_entry
