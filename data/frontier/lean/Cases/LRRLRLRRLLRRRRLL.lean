import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLRRLLRRRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨848,-2,10,9⟩,0x1c0703e0fe3ffffbfeffbf8,⟨[.left,.right,.right,.left,.right,.left,.right,.right,.left,.left,.right,.right,.right,.right,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 1142479412
def period : Nat := 168

def a0 : Packed := ⟨(848,2),.south,0x40000000000000000010200000000000000000102030000000000000001030607060000000000010307080606060500000103030707010000000001010103030100000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(852,2),.north,0x102050000000000000003050300000000000000030402030000000000000103040607060000000001030407080707070600010304040a0a030100000103030305050301000001010101000001010000000000000000000000⟩
def a128 : Packed := ⟨(854,-2),.south,0x10205000000000000000306040000000000000004050304000000000001020305080907000000010203050a0c0907070601020406060c0c040100010204050506060401000103020304010001010001010101010100000000⟩
def a168 : Packed := ⟨(850,0),.south,0x10205000000000000000306040000000000000004050304000000000001020305090a07000000010203060b0d0b08070601030607060c0e070200010307080606060502000103030707010001010001010103030100000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a168 40 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a168 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a168 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRLRRLLRRRRLL
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRRLLRRRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRRLLRRRRLL.blank_if_entry
