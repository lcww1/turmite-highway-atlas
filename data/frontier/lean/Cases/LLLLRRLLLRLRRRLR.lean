import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRLLLRLRRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1311,952,7,6⟩,0x3ffefdfbf7e,⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.left,.right,.right,.right,.left,.right],by decide⟩,(1,-1)⟩
def clock : Nat := 25707936490
def period : Nat := 178

def a0 : Packed := ⟨(1311,957),.south,0x1070f0f0f0300030a0605000000030d0706000000030c0c0907000003030303010000000000000000⟩
def a64 : Packed := ⟨(1313,955),.south,0x1071010100400040c0c0b0100000510100e000000050f120e07000004050504010000000000000000⟩
def a128 : Packed := ⟨(1313,953),.south,0x102081111110401060e0e0d020000071514100100000915151008000108080606020001010101010100⟩
def a178 : Packed := ⟨(1312,956),.south,0x102081113130401070f0f0f0300030a1615100100030d1716100800030c0c0907020003030303010100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a178 50 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a178 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a178 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRRLLLRLRRRLR
#print axioms TurmiteLean.Highways.Frontier.LLLLRRLLLRLRRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRLLLRLRRRLR.blank_if_entry
