import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLLRLLRRLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-111,-267,9,8⟩,0x60787fff7fbfcfe3f,⟨[.left,.left,.left,.right,.right,.left,.left,.right,.left,.left,.right,.right,.left,.right,.right,.right],by decide⟩,(-1,-1)⟩
def clock : Nat := 137789550
def period : Nat := 106

def a0 : Packed := ⟨(-103,-263),.north,0x10000000000000005030000000000000009040200000800000d0e0803010000070b0a0a0b050100000203050606050100000001010202010100000000000000000000⟩
def a64 : Packed := ⟨(-109,-265),.north,0x2010000000000000605010000000000020b050300000901020f0f0904020000080d0b0a0d080200000203060809090300000001020506050300000000010102020000⟩
def a106 : Packed := ⟨(-104,-264),.north,0x2010000000000000605010000000000020b05030000090102101009040200000810100d0e0803010003070b0a0a0b0501000002030506060501000000010102020101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a106 42 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a106 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a106 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLLRLLRRLRRR
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLRLLRRLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLRLLRRLRRR.blank_if_entry
