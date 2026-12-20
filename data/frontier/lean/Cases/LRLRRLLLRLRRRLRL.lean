import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRRLLLRLRRRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-541,-373,7,9⟩,0xe7e7ffff7efcf8f,⟨[.left,.right,.left,.right,.right,.left,.left,.left,.right,.left,.right,.right,.right,.left,.right,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 613527676
def period : Nat := 188

def a0 : Packed := ⟨(-536,-366),.south,0x301000000030d0501000000000109020000080b000c0300000406090903000000020203020000000000010100000000000000000000000000000000⟩
def a64 : Packed := ⟨(-540,-370),.north,0x301000000040e050100000000020b040100090c000f08020005080b0e09020000040608060100000102020302000000000001010000000000000000⟩
def a128 : Packed := ⟨(-538,-370),.north,0x402000000040f070200000000040e050100090c01120b040105080b100f0802000406090d0902000102030605010000000001010000000000000000⟩
def a188 : Packed := ⟨(-538,-368),.south,0x403010000040f070403010000040f070301090c01130d050105090c111109020005080b100c03000104060909030000010202030200000000000101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a188 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a188 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a188 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRRLLLRLRRRLRL
#print axioms TurmiteLean.Highways.Frontier.LRLRRLLLRLRRRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRRLLLRLRRRLRL.blank_if_entry
