import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRLLLLRRLRRRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨33,1779,11,10⟩,0x3f87f0ff9ff3fbfffff87e03e00c,⟨[.left,.right,.left,.right,.left,.left,.left,.left,.right,.right,.left,.right,.right,.right,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 15052028849
def period : Nat := 216

def a0 : Packed := ⟨(35,1780),.east,0x101000000000000000000020302020100000000000002060806000100000000010304080b07030100000001030408000008000000000103070b0c0e0000000000000004080a0b0300000000000000000002020000⟩
def a64 : Packed := ⟨(39,1782),.west,0x101000000000000000001040401000000000000010303040402020100000001030304080906000100000001040606090b07030100000001040509000008000000000103080f0f0e00000000000000050b0d0c0400000000000000000003030000⟩
def a128 : Packed := ⟨(41,1782),.east,0x1010000000000000000000203020201000000000000020607050301000000000103040708050301000000010304060b0b060001000001030608080a0b0703010001020205070a00000800000000010309100f0e00000000000000050b0d0c0400000000000000000003030000⟩
def a192 : Packed := ⟨(35,1784),.east,0x101000000000000000000020302020100000000000002060806030100000000010304080a060301000000010304070f0f07000102010103070a0b0d0d0905030101020407080a02040a0000000002040a12121000000000000000050d0f0c0400000000000000000003030000⟩
def a216 : Packed := ⟨(37,1782),.east,0x101000000000000000000020302020100000000000002060806030100000000010304080b07030100000001030408101008000202010103070b0c0e0f0b060301010204080a0b03060a0000000002050b12121000000000000000050d0f0c0400000000000000000003030000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a216 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a216 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a216 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRLLLLRRLRRRRR
#print axioms TurmiteLean.Highways.Frontier.LRLRLLLLRRLRRRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRLLLLRRLRRRRR.blank_if_entry
