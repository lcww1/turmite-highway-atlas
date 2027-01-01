import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLRLLRLRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1094,-1400,12,9⟩,0x1801807fe3ff7ffffffff7ff3ff,⟨[.left,.left,.right,.right,.left,.right,.left,.right,.left,.left,.right,.left,.right,.right,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 16881557364
def period : Nat := 220

def a0 : Packed := ⟨(-1084,-1394),.south,0xb08000000000000000000000b0a00000000000000000c0b0a0a0a080604010000000007080909080604010000000404060707060502010000010204050404040201000000000002020101010100000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-1092,-1396),.north,0xb08000000000000000000000b0a00000000000000000d0c0a0a0a0807050201000000090a0a0a0a0806040100000405080809090805030100010204050507070504020100000002020203030201010000000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-1092,-1398),.north,0xb08000000000000000000000b0a00000000000000000d0c0a0a0a0807050201000000090a0a0a0a080604010000040509090a0a0907050200010205060608090807050200000104030305070704030100000101010102030302010100000000000000000000000000⟩
def a192 : Packed := ⟨(-1086,-1394),.north,0xb08000000000000000000000b0a00000000000000000d0d0b0a0a08070502010000000c0d0a0a0a08070502010005070a090a0a0a08060401020406060608090908060401010205040406070706050201000101020405040404020100000000000202010101010000⟩
def a220 : Packed := ⟨(-1086,-1396),.south,0xc09000000000000000000000d0c00000000000000000d0e0e0d0b08070502010000000d100d0b0a08070502010005070c0b0a0a0a08060401020406070708090908060401010205040406070706050201000101020405040404020100000000000202010101010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a220 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a220 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a220 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLRLLRLRRLL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLLRLRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLLRLRRLL.blank_if_entry
