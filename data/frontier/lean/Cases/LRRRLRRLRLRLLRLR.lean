import Propagation

namespace TurmiteLean.Highways.Frontier.LRRRLRRLRLRLLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1124,-1205,9,10⟩,0x3fcff3fbfdbe7f7fbfdfe3f,⟨[.left,.right,.right,.right,.left,.right,.right,.left,.right,.left,.right,.left,.left,.right,.left,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 8401753524
def period : Nat := 220

def a0 : Packed := ⟨(-1116,-1196),.south,0x80c0b0b0b0904000000080d0d0a080400000000070a0806030000000403080a07030000000406000605010000000004030201000000000502020301000000000001010101000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-1118,-1202),.north,0x90d0c0c0c0a04000000090e0e0b090501010000070a0806050301000403080a07050301000406000607050301000004030203040301000502020302010101000103020203010000000101010101010000000000000000000000⟩
def a128 : Packed := ⟨(-1122,-1198),.south,0x90d0c0c0c0a04000000090e0e0b090703010000070a0806060603000403080a07060603000406000607060603000004030305060603000704030604030301000307060403010000000104040101010000000000000000000000⟩
def a192 : Packed := ⟨(-1120,-1198),.north,0x90d0c0c0c0a05010000090e0f0c090905010000080b0909090703000504080c0a0706030005070007090706030000050403080a0703000705040605060501000308070403020100000104050202030100000000000101010100⟩
def a220 : Packed := ⟨(-1118,-1198),.south,0x90d0d0d0c0a050100000910110c090905010000080c0b0b0b0904000504080d0d0a080400050700070a0806030000050403080a0703000705040605060501000308070403020100000104050202030100000000000101010100⟩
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
end TurmiteLean.Highways.Frontier.LRRRLRRLRLRLLRLR
#print axioms TurmiteLean.Highways.Frontier.LRRRLRRLRLRLLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRRLRRLRLRLLRLR.blank_if_entry
