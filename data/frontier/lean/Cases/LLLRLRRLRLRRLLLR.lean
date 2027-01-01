import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLRRLRLRRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-205,2544,6,10⟩,0x7df7dffff7ff3ce,⟨[.left,.left,.left,.right,.left,.right,.right,.left,.right,.left,.right,.right,.left,.left,.left,.right],by decide⟩,(-1,1)⟩
def clock : Nat := 26571968064
def period : Nat := 122

def a0 : Packed := ⟨(-200,2546),.north,0x2020200000007060200000009050200000a0604020000080907010000000c080603000e0b0a09030000000b050200000008040200⟩
def a64 : Packed := ⟨(-202,2552),.north,0x202020000000807020000000a060200000a0605040100080908050603000e0a0909030f0d0d0b050200000e080402000009060300⟩
def a122 : Packed := ⟨(-201,2547),.north,0x202020200000507060200000909050200000a060402000b0809070100090b0c080603000e0b0a09030f0e0e0b050200000e080402000009060300⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a122 58 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a122 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a122 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLRRLRLRRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRLRLRRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRLRLRRLLLR.blank_if_entry
