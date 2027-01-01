import Propagation

namespace TurmiteLean.Highways.Frontier.LRRRLRRLRLRLRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1643,1009,8,11⟩,0xfcfffffffefbfbfefe7f03,⟨[.left,.right,.right,.right,.left,.right,.right,.left,.right,.left,.right,.left,.right,.left,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 11001427221
def period : Nat := 204

def a0 : Packed := ⟨(1643,1010),.east,0x101010100000000010302020500000001020304000000010506000604000003070a00030400000306070907000000030606080b00000003070807080a0000000000000b0d⟩
def a64 : Packed := ⟨(1649,1014),.west,0x101010100000000010302020500010303020304000102050706000604010305070a00030401030506080a0700010105090b0d0c000000040a0c0b0a0b0000000000000c0e⟩
def a128 : Packed := ⟨(1649,1014),.west,0x101010404010000010304060703010303040603040702050605030304000203050706000604010305070a00030401030506080a0700010105090b0d0c000000040a0c0b0a0b0000000000000c0e⟩
def a192 : Packed := ⟨(1645,1018),.west,0x101010100000000010302020404010001020304060703010506050603040703070a08030304000306070907000604030606080b00030403070807080a0700010509090b0d0c000001050a0c0b0a0b0000000000000c0e⟩
def a204 : Packed := ⟨(1645,1012),.east,0x101010100000000010302020504010001020304070803010506050604050703070a08030405000306070907000705030606080b00040503070807080a0800010509090b0d0c000001050a0c0b0a0b0000000000000c0e⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a204 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a204 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a204 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRRLRRLRLRLRLRR
#print axioms TurmiteLean.Highways.Frontier.LRRRLRRLRLRLRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRRLRRLRLRLRLRR.blank_if_entry
