import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRRLLRLRLRRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨6,1009,11,9⟩,0x3ff7fffffffffffffffcff8fe,⟨[.left,.right,.left,.right,.right,.left,.left,.right,.left,.right,.left,.right,.right,.right,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 3480856151
def period : Nat := 260

def a0 : Packed := ⟨(16,1011),.west,0x10000000000000000000003010000010100000000000304020203030100000000020608070504050100000004090e0b0807050100000000000c0b0e0804010000000000000d0d050303010000⟩
def a64 : Packed := ⟨(8,1013),.west,0x1010000000000000001000203010000000000000302010304010000000000030503040503010100000003070a0905040602000000050a100d0a09070200000000000d0d130c05020000000000000e10070303010000⟩
def a128 : Packed := ⟨(8,1013),.east,0x1010000000000000001000203010000000000000302010405010000010100030503050704020302010003070a0a06060905020000050a100e0b0b0b0401020100000d0d140e08050303010000000e10080405040100⟩
def a192 : Packed := ⟨(10,1011),.west,0x1010000010100000001000203010103030100000302010405040303040100030503070b08050504010003070b0d0a090b07040100050a110f0b0c0b0503030100000d0d140e08050303010000000e10080405040100⟩
def a256 : Packed := ⟨(14,1013),.west,0x1010000000000000000000203010000010100000002010304020203030100000403010608070504050100040703090e0b080705010004080b0f0c0b0e08040100050a12110c0d0d0503030100000e0e140e08050303010000000e10080405040100⟩
def a260 : Packed := ⟨(14,1013),.west,0x1010000000000000000000203010000010100000002010304020203030100000404020608070504050100040804090e0b080705010004080b0f0c0b0e08040100050a12110c0d0d0503030100000e0e140e08050303010000000e10080405040100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a260 4 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a260 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a260 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRRLLRLRLRRRLL
#print axioms TurmiteLean.Highways.Frontier.LRLRRLLRLRLRRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRRLLRLRLRRRLL.blank_if_entry
