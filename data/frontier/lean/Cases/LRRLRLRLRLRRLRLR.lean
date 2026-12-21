import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLRLRLRRLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1507,412,12,9⟩,0x37f3ffdfffff7ff1ff1f71ff118,⟨[.left,.right,.right,.left,.right,.left,.right,.left,.right,.left,.right,.right,.left,.right,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 6447657925
def period : Nat := 212

def a0 : Packed := ⟨(-1499,412),.west,0x1030301000000000001020204080803000000000003050508080704010100000000000b0c090606040100000000000d0e0a0606000100000000000c0b090502040300000000000d0000000305000000⟩
def a64 : Packed := ⟨(-1503,418),.east,0x10100000000000000010304020100000000010202050a09040101010000030505090b0b06020301000000000b0c0b0a08040201000000000e110d0807000201000000000e0e0b0703050400000000000e0000000406000000⟩
def a128 : Packed := ⟨(-1503,418),.west,0x1020201000000000000000002040402000000000000010305040402010100010202050a09050405040100030505090b0b06030604010000000b0c0b0a08040204030000000e110d0807000305030000000e0e0b0703050502010000000e0000000406000000⟩
def a192 : Packed := ⟨(-1499,418),.east,0x1030301000000000001020204080803000000000001040508080704010100010202060b0c090606040100030505090d0e0a060604010000000b0c0c0b09050204030000000e110d0807000305030000000e0e0b0703050502010000000e0000000406000000⟩
def a212 : Packed := ⟨(-1501,414),.west,0x1030301000000000001020204080803000001010003050508080704010101030404070b0c090606040100040706090d0e0a060604010000000c0d0c0b09050204030000000e120d0807000305030000000e0e0b0703050502010000000e0000000406000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a212 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a212 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a212 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRLRLRLRRLRLR
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRLRLRRLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRLRLRRLRLR.blank_if_entry
