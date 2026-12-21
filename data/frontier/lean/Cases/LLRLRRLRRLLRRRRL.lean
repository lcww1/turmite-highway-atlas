import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLRRLLRRRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨652,896,7,9⟩,0x7efdfbf7efd7ddb2,⟨[.left,.left,.right,.left,.right,.right,.left,.right,.right,.left,.left,.right,.right,.right,.right,.left],by decide⟩,(2,2)⟩
def clock : Nat := 3162064669
def period : Nat := 196

def a0 : Packed := ⟨(653,896),.east,0x20200000000000205050500000000060d0d0000000006010500000002060a020400000203000a0400000000000900⟩
def a64 : Packed := ⟨(657,900),.east,0x20303020000000308080300000003090a060500000204080e0d0000000006020600000002060a040600000203000c0600000000000a00⟩
def a128 : Packed := ⟨(655,900),.east,0x20200000202000205050505020000050c0c05000000050c0e0a06000205050a110e0002020006020600000002060a040600000203000c0600000000000a00⟩
def a192 : Packed := ⟨(655,898),.west,0x20200000202000205050505020000060d0d070100000611150e070002060a12140e0002030309030600000005080a040600020504000c0600020200000a00⟩
def a196 : Packed := ⟨(655,898),.east,0x20200000202000205050505020000060d0d070100000611150e070002060a12140e000203030a040600000005090b040600020504000c0600020200000a00⟩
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
end TurmiteLean.Highways.Frontier.LLRLRRLRRLLRRRRL
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRRLLRRRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRRLLRRRRL.blank_if_entry
