import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRLLRRLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-595,-636,9,10⟩,0x18ff3f9fcffffffbffffff,⟨[.left,.right,.left,.right,.left,.left,.right,.right,.left,.right,.right,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 823350864
def period : Nat := 228

def a0 : Packed := ⟨(-588,-628),.south,0x30100000009080008020000000000090906020000000000090503040100000000060304040100000a0107040401000000060807040100000000000202010000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-590,-634),.south,0x3010000000a0901090200000000000a0a07030000000000090504050100000000060406050100000a0108060804000000060808080502020100000202040403030100000000010404010000000000000101000000⟩
def a128 : Packed := ⟨(-588,-636),.south,0x3010000000a0901090200000000000a0a07030000000000090504050100000000060406050100000b030b080804000000070b0f0d050202010000040a0c0603030100000205070704010000000001020201000000⟩
def a192 : Packed := ⟨(-594,-632),.south,0x4020000000a09010a0301020100000a0a08050303010000090605090601000000060508080401000b030b080905010201070b0f0d060303030100040a0d0704040100010306080704010000010202020201000000⟩
def a228 : Packed := ⟨(-590,-630),.south,0x4020000000a09010a0301020100000a0b0a0704030100000b09080c0802000000080809090602000b030b080905030401070b0f0d060304040100040a0d0704040100010306080704010000010202020201000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a228 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a228 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a228 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRLLRRLRRL
#print axioms TurmiteLean.Highways.Frontier.LRLRLLRRLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRLLRRLRRL.blank_if_entry
