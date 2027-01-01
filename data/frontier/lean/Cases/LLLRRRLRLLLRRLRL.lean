import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRRLRLLLRRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-2340,969,9,11⟩,0x3ffffff7f9fc7e3f1f87c3e06,⟨[.left,.left,.left,.right,.right,.right,.left,.right,.left,.left,.left,.right,.right,.left,.right,.left],by decide⟩,(-1,1)⟩
def clock : Nat := 51329748592
def period : Nat := 142

def a0 : Packed := ⟨(-2336,970),.north,0x20203030000000103040608030000000006080a060203030000000d0a050608030000000008090b0602000000000d0e09060200000000020c08060200000000000907040200000000000805030000000000000000010000⟩
def a64 : Packed := ⟨(-2338,976),.south,0x10101010000000002030505010000010304070a050100000006080c0a0504030000000d0c08090b0400000000090c0e0904000000000e110b070300000000030d08060200000000000a08040200000000000906030000000000000000010000⟩
def a128 : Packed := ⟨(-2340,974),.south,0x20203030000010103040608030000020506080a0602030300070a0d0a0506080300000e0d08090b06020000000a0d0e0905010000000e120c080501000000030d09070301000000000a08040200000000000906030000000000000000010000⟩
def a142 : Packed := ⟨(-2337,971),.north,0x20203030000010103040608030000020506080a0602030300070a0d0a0506080300000e0d08090b06020000000a0d0e0906020000000e120c080602000000030d09070402000000000a08050300000000000907050100000000000000020100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a142 14 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a142 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a142 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRRLRLLLRRLRL
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRLLLRRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRLLLRRLRL.blank_if_entry
