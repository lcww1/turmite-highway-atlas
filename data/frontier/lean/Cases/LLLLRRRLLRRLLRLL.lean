import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRRLLRRLLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨429,-1599,9,7⟩,0x18fe7f7fffffeff,⟨[.left,.left,.left,.left,.right,.right,.right,.left,.left,.right,.right,.left,.left,.right,.left,.left],by decide⟩,(-1,-1)⟩
def clock : Nat := 20292722444
def period : Nat := 154

def a0 : Packed := ⟨(434,-1594),.south,0x1000000000d020c0703000000000d070f0904010000080e020f0d060100010405070807060100000002020101010100000000000000000000⟩
def a64 : Packed := ⟨(432,-1596),.north,0x1000000000e040d070300000000120d10090401000009130b140d0601000206070c0f0a060100010103030303010100000000000000000000⟩
def a128 : Packed := ⟨(432,-1598),.south,0x1000000000e040d080400000000120d110a0502000009130c160f0803010206070d120f0d0601010103040607070601000000010101010101⟩
def a154 : Packed := ⟨(433,-1595),.south,0x2010000000e040e0a0601000000120d120c0703000009130d170f0904010206080e120f0d0601010104050708070601000000020201010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a154 26 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a154 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a154 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRRRLLRRLLRLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRLLRRLLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRLLRRLLRLL.blank_if_entry
