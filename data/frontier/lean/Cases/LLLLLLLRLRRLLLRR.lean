import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLLLRLRRLLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨416,-191,9,9⟩,0x18f87c3fdffffff3f9f0,⟨[.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.right,.left,.left,.left,.right,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 492027522
def period : Nat := 380

def a0 : Packed := ⟨(419,-183),.south,0xe000000000000020a05000000000000020a03000000000000020a020b0c02000000020a040f0b0a020000020a0e08020202000002020505000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(419,-187),.south,0xf010000000000020b06000000000000020b04000000000000020b050d0c02000000020e0a110b0a0200000713140a020202000007090806000000000000010100000000000000000000000000⟩
def a128 : Packed := ⟨(419,-187),.north,0xf010000000000020b06000000000000020b04000000000000030c050d0d0300000003120e17110f06000007161911070606000007090907000000000000010100000000000000000000000000⟩
def a192 : Packed := ⟨(423,-187),.north,0xf010000000000020b06000000000000020b04000000000000030c050d0d0300000306120f18110f0600040c181b1207060600060f0c0b0a020000000606020202020000000000000000000000⟩
def a256 : Packed := ⟨(421,-185),.south,0xf010000000000040d06000000000006090d050000000000060e12060d0d030000060e170f18110f0600060e181b1207060600060f0c0b0a020000000606020202020000000000000000000000⟩
def a320 : Packed := ⟨(423,-187),.north,0xf010000000000040d060000000000060b0f050000000000061116080e0d03000007101a1219110f060209101a1c120706060209120e0b0a020000020a0a040202020000020202020000000000⟩
def a380 : Packed := ⟨(421,-185),.south,0xf010000000202050e0600000000020a0e100500000000020a1518080e0d0300020a131c1219110f06020a121b1c12070606020a140f0b0a020000020a0e080202020000020205050000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a380 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a380 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a380 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLLLRLRRLLLRR
#print axioms TurmiteLean.Highways.Frontier.LLLLLLLRLRRLLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLLLRLRRLLLRR.blank_if_entry
