import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRRRRLRLRLRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨326,-20,9,9⟩,0x307e7fffffefe7e3f1f0,⟨[.left,.right,.left,.right,.right,.right,.right,.left,.right,.left,.right,.left,.right,.right,.left,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 111481799
def period : Nat := 228

def a0 : Packed := ⟨(328,-13),.east,0x3030000000000000103060b01000000000001070f04000a00000001060a0a0a06000000010605030400000000000103030000000000000001000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(330,-19),.west,0x3030000000000000103060c03000000000001081409020b00000001090f0e0d07000001040906040500000104040203030000000104030001000000000001020000000000000000000000000000⟩
def a128 : Packed := ⟨(328,-17),.west,0x50500000000000104070a0e030000010303040c1609020b010201030c100e0d07000002050b09050500000104040306040000000104030102000000000001030200000000000000010100000000⟩
def a192 : Packed := ⟨(332,-17),.east,0x50500000000000104070a0e030000010303040c1609020b010304050d13110e070001050b100e0a0600000105090809060000000105040304000000000001030301000000000000010100000000⟩
def a228 : Packed := ⟨(330,-15),.east,0x50500000000000104070a0e030000010303060e1609020b0103060b1114110e070001070f14100a06000001060a0a0a060000000106050304000000000001030301000000000000010100000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a228 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a228 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a228 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRRRRLRLRLRRLR
#print axioms TurmiteLean.Highways.Frontier.LRLRRRRLRLRLRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRRRRLRLRLRRLR.blank_if_entry
