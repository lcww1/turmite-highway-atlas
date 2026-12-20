import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLRRLLLRLRRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-516,-59,9,12⟩,0x3f9ffffffffefffeff7fbff6c06,⟨[.left,.right,.left,.left,.right,.right,.left,.left,.left,.right,.left,.right,.right,.left,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 260765776
def period : Nat := 236

def a0 : Packed := ⟨(-508,-58),.north,0x10100000000010101030301000000020303050502000003050007060402000005070b0c0804020000000a0b0c0b05020000000e0a0a0903010000000d0c0907030100000d0c00060600010000000000000000000000⟩
def a64 : Packed := ⟨(-508,-52),.south,0x10100000101000000020302020303010000010404040605020000050700090905020000060a0e0e0a05020000000d0f0d0b05020000000f0d0c0903010000000e0e0c09030100000e0d00080800010000000000000000000000⟩
def a128 : Packed := ⟨(-516,-56),.south,0x10100000000010100020302020100020403050706040100020505070a080300000507000a0a06030000060a0e0e0a06030000000d0f0d0b06030101000f0d0c0903030200000e0e0c09030302000e0d00080800030200000000000000010100⟩
def a192 : Packed := ⟨(-512,-52),.north,0x10100000000010101030301010100020303050401020403050707050201020505070a0a0602010507000a0b09080401060a0e0e0a08070301000d0f0d0b07060301000f0d0c0904040301000e0e0c09030302000e0d00080800030200000000000000010100⟩
def a236 : Packed := ⟨(-510,-56),.north,0x10100000000010101030301010100020303050502020403050707060402020505070b0c0804020507000a0b0c0b0502060a0e0e0a0a090301000d0f0d0c09070301000f0d0c0a06060401000e0f0d0a040403000e0d00090900030200000000000000010100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a236 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a236 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a236 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLLRRLLLRLRRLLL
#print axioms TurmiteLean.Highways.Frontier.LRLLRRLLLRLRRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLRRLLLRLRRLLL.blank_if_entry
