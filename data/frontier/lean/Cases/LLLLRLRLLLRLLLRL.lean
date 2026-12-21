import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLRLLLRLLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨273,1311,8,6⟩,0xfffffefefef7,⟨[.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.right,.left,.left,.left,.right,.left],by decide⟩,(1,1)⟩
def clock : Nat := 8878273054
def period : Nat := 158

def a0 : Packed := ⟨(273,1311),.north,0x202020202020200020706060707000004090d0a0d000000040a0e010106000002080c0004050a⟩
def a64 : Packed := ⟨(275,1315),.north,0x2020303040402020408070a0d090002080b0d0e12010002080c0f020308000204090d0004060b⟩
def a128 : Packed := ⟨(277,1315),.north,0x202020201010000020706050606040204090d0a0c0e0900040a0e111013010002080c11040308000204090d0004060b⟩
def a158 : Packed := ⟨(274,1312),.north,0x202020202020202020706060707070404090d0a0d100a00040a0e111116030002080c1104050a000204090d0005070b⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a158 30 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a158 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a158 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLRLLLRLLLRL
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLLLRLLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLLLRLLLRL.blank_if_entry
