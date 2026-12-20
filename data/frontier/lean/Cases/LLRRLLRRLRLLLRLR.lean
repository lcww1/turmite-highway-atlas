import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLRRLRLLLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-348,-8,7,10⟩,0x1fffffffffffffff7c,⟨[.left,.left,.right,.right,.left,.left,.right,.right,.left,.right,.left,.left,.left,.right,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 124354404
def period : Nat := 224

def a0 : Packed := ⟨(-342,-8),.north,0x10202020200000405090902000005080e090200000a0d0a06020000010c070602000001090404020000000904020000000a090501000000⟩
def a64 : Packed := ⟨(-342,-4),.north,0x10101010101000204030304010004060a0a0401000509110c0401000a100f08030100020f0a07030100020a0405040100010a04020101000b0a0501000000⟩
def a128 : Packed := ⟨(-346,-2),.north,0x10102020202000205040608020005070a0c070200060a110c0502000b12100803010004150e0703010005100806040100020b05040201000b0a0502010000⟩
def a192 : Packed := ⟨(-346,-2),.south,0x1010202020201020405090902020505080e090205070a0d090502060a110c0604010b12100803020104150e0703010005100806040100020b05040201000b0a0502010000⟩
def a224 : Packed := ⟨(-344,-6),.north,0x1010202020201020405090902020505080e090205070a0d0a0602060a110c0706020b1211090404020415100904020005100a09050100020c08060201000b0b0602010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a224 32 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a224 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a224 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLRRLRLLLRLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRRLRLLLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRRLRLLLRLR.blank_if_entry
