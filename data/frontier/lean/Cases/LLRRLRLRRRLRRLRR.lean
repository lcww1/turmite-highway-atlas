import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLRRRLRRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-296,-561,6,8⟩,0x33ffff7df7df,⟨[.left,.left,.right,.right,.left,.right,.left,.right,.right,.right,.left,.right,.right,.left,.right,.right],by decide⟩,(-1,-1)⟩
def clock : Nat := 753959766
def period : Nat := 106

def a0 : Packed := ⟨(-291,-555),.south,0x802000003060d050100090f0f07020007080a070200000606050100000404020100000101010000000000000000⟩
def a64 : Packed := ⟨(-295,-557),.north,0x90300000408100702010a12130a040108090d0b0502000607090602000405050401000102020101000000000000⟩
def a106 : Packed := ⟨(-292,-556),.south,0xa040000040a130802010a13160d050108090f0f07020007080a0702000506060501000204040201000101010100⟩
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
end TurmiteLean.Highways.Frontier.LLRRLRLRRRLRRLRR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRRRLRRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRRRLRRLRR.blank_if_entry
