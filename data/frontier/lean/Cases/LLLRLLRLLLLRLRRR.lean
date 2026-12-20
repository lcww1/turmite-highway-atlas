import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRLLLLRLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨459,296,7,8⟩,0xf9ffffffffdf9e,⟨[.left,.left,.left,.right,.left,.left,.right,.left,.left,.left,.left,.right,.left,.right,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 453801772
def period : Nat := 220

def a0 : Packed := ⟨(460,296),.north,0x303010100000003070404050000010407070800000105080a09000002090f0d0c00000207000300⟩
def a64 : Packed := ⟨(462,302),.north,0x303020200000003070603010000010407040405000104060707080001060c0b0a090001050f130d0c00000308010400⟩
def a128 : Packed := ⟨(460,296),.south,0x303030404030003070607090400010407070907000105080a0a090002090f0d0c0a00020710130e0d00000308010400⟩
def a192 : Packed := ⟨(462,300),.south,0x303010100000003070404050403010407070809040104060707090701060c0b0a0a0901050f130d0c0a00030811140e0d00000308020500⟩
def a220 : Packed := ⟨(462,298),.north,0x303010100000003070404050403010407070809040105080a09090702090f0d0c0b09020710130e0d0a00030812150e0d00000308020500⟩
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
end TurmiteLean.Highways.Frontier.LLLRLLRLLLLRLRRR
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLLLLRLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLLLLRLRRR.blank_if_entry
