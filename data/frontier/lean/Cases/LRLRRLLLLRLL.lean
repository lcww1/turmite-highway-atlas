import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRRLLLLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-107,-1250,8,6⟩,0x30ffffffff7f,⟨[.left,.right,.left,.right,.right,.left,.left,.left,.left,.right,.left,.left],by decide⟩,(-1,-1)⟩
def clock : Nat := 6476068248
def period : Nat := 98

def a0 : Packed := ⟨(-104,-1246),.south,0x304000000000209080201070200080805070a070200020202020404010000000000010100000000000000000000⟩
def a64 : Packed := ⟨(-106,-1250),.south,0x40500000000030b0903040902000a0e09080e0a0200040808050706010001020202020201000000000000000000⟩
def a98 : Packed := ⟨(-105,-1247),.south,0x40500000000030b0903040a04010a0e09080e0d070204080805070a070201020202020404010000000000010100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a98 34 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a98 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a98 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRRLLLLRLL
#print axioms TurmiteLean.Highways.Frontier.LRLRRLLLLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRRLLLLRLL.blank_if_entry
