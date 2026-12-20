import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLRLLLLLLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨107,472,8,7⟩,0xf0f8f8fc7e3f1f,⟨[.left,.left,.right,.right,.left,.left,.right,.left,.left,.left,.left,.left,.left,.left,.right,.left],by decide⟩,(2,2)⟩
def clock : Nat := 813129220
def period : Nat := 140

def a0 : Packed := ⟨(108,472),.north,0x101010000000000010606020000000001070b0602000000010309010c03000000010500070e⟩
def a64 : Packed := ⟨(110,474),.north,0x101010100000000010606020000000001070b06020000000103090f0a0300000001050f060e04000000020601090f⟩
def a128 : Packed := ⟨(112,474),.north,0x101010100000000010606020100000001070b06020000000103090f0a0300000001040e150d04000000020610080f04000000020601090f⟩
def a140 : Packed := ⟨(110,474),.north,0x101010100000000010606020100000001070b0602000000010309110c03000000010510170e04000000020611090f04000000020601090f⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a140 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a140 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a140 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLRLLLLLLLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRLLLLLLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRLLLLLLLRL.blank_if_entry
