import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRLRRRRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨94,737,7,7⟩,0xfffff7efdf86,⟨[.left,.left,.left,.right,.left,.left,.right,.left,.right,.right,.right,.right,.left,.left,.left,.right],by decide⟩,(-1,1)⟩
def clock : Nat := 756323613
def period : Nat := 110

def a0 : Packed := ⟨(99,738),.west,0x202030300000007080703000000000d0802030300000c0707080300000b0b0b06020000000000040200⟩
def a64 : Packed := ⟨(95,738),.east,0x101030300000204060703000007090b07010303000d0a06060703000d08090a0401000c0c0c06020100000000040200⟩
def a110 : Packed := ⟨(98,739),.west,0x2020303000003070807030000080c0d08020303000e0c07070803000f0b0b0b0602000e0e0e08040200000000050300⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a110 46 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a110 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a110 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLRLRRRRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLRRRRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLRRRRLLLR.blank_if_entry
