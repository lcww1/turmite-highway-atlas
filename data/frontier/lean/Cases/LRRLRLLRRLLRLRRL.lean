import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLLRRLLRLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-338,-454,8,9⟩,0x7e3e3f3f7f7fffffff,⟨[.left,.right,.right,.left,.right,.left,.left,.right,.right,.left,.left,.right,.left,.right,.right,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 198578572
def period : Nat := 208

def a0 : Packed := ⟨(-332,-446),.south,0xe0c060000000000000b060301000000000d080502000000000d090402000000060807050300000004050505030000020202020201000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-336,-450),.north,0xf0d060001010000000c080503010000000e0b0904000000000e0b0603000000070a0a070300000006090909050000020304040403010000000000000101000000000000000000⟩
def a128 : Packed := ⟨(-338,-452),.south,0xf0d060001010000000c080503010000000f0d0a04000000000f0f0a04010100070a0e0d0703010006090b0d080201020406060705010000010202020201000000000000000000⟩
def a192 : Packed := ⟨(-336,-448),.south,0xf0d060001010000000c080604010000000f0d0b05000000000f0f0a06030100070a0e0d0805020006090b0d090402030506060807050302040404050505030102020202020201⟩
def a208 : Packed := ⟨(-334,-448),.south,0xf0e080101010000000e0b070401000000100e0c06000000000f100b06030100070a0e0d0805020006090b0d090402030506060807050302040404050505030102020202020201⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a208 16 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a208 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a208 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRLLRRLLRLRRL
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRLLRLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRLLRLRRL.blank_if_entry
