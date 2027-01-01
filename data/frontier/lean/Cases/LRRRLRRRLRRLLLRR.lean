import Propagation

namespace TurmiteLean.Highways.Frontier.LRRRLRRRLRRLLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-3650,-1121,7,7⟩,0xfffff7efcf8c,⟨[.left,.right,.right,.right,.left,.right,.right,.right,.left,.right,.right,.left,.left,.left,.right,.right],by decide⟩,(-1,1)⟩
def clock : Nat := 87454414625
def period : Nat := 130

def a0 : Packed := ⟨(-3645,-1118),.west,0x10100000004050301000000000f090202010000050b0705010000000a0c0801000000000e060000⟩
def a64 : Packed := ⟨(-3647,-1118),.west,0x1030301000000050a0903000000001411050201000008100908040000000b0e0c04000000000f070000⟩
def a128 : Packed := ⟨(-3645,-1118),.east,0x101000001040503010000050b0f090202010014150b0705010008100a0c080100000b0f0e060100000010080000⟩
def a130 : Packed := ⟨(-3646,-1117),.west,0x101000001040503010000050c0f090202010015150b0705010008100a0c080100000b0f0e060100000010080000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a130 2 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a130 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a130 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRRLRRRLRRLLLRR
#print axioms TurmiteLean.Highways.Frontier.LRRRLRRRLRRLLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRRLRRRLRRLLLRR.blank_if_entry
