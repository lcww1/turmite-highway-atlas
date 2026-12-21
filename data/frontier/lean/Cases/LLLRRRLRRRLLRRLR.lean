import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRRLRRRLLRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-923,-267,9,10⟩,0x7e7f7ffffffffdfefc7c0c,⟨[.left,.left,.left,.right,.right,.right,.left,.right,.right,.right,.left,.left,.right,.right,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 2746458573
def period : Nat := 280

def a0 : Packed := ⟨(-915,-264),.west,0x10101010000000002030505010000000005080a0501030300000b0c080508080300000e08000d0f08010000080700030e05010000000000040a02000000000000000001000000⟩
def a64 : Packed := ⟨(-921,-264),.east,0x10101010000000002030505010000000304070a0501010100070a0b0703050501000d0e08050909040100110a000d0f080101000a0900030e05010000000000040a02000000000000000001000000⟩
def a128 : Packed := ⟨(-919,-264),.west,0x10101010000000002030505010000000304070a0501030300070a0b0705080803000d0e08060c0f080100110a000e110d0501000a0900051309020000000000060e05010000000000000002010000⟩
def a192 : Packed := ⟨(-921,-260),.west,0x10101010000000002030505010000000304070a0500000003070a0b0703040300080d0e0805090903000f1008070d0f080100120b000e130e0501000a090005140a020000000000060e05010000000000000002010000⟩
def a256 : Packed := ⟨(-921,-262),.east,0x10101010000000002030505010000000304070a0501030303070a0b0704070803080d0e08050b0d07010f1008070d110c0401120b000e15130902000a090005160e050100000000060e05020100000000000002010000⟩
def a280 : Packed := ⟨(-917,-262),.west,0x10101010000000002030505010000000305080a0501030303080b0c0805080803080e0e08070d0f08010f1008070e130e0501120b000e15140a02000a090005160e050100000000060e05020100000000000002010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a280 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a280 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a280 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRRLRRRLLRRLR
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRRRLLRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRRRLLRRLR.blank_if_entry
