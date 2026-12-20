import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRRRRRLRRLLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨270,200,10,11⟩,0x3f8ff3fcff3fcff3feffffb7e018,⟨[.left,.right,.left,.right,.right,.right,.right,.right,.left,.right,.right,.left,.left,.left,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 181738728
def period : Nat := 284

def a0 : Packed := ⟨(274,200),.north,0x10000000000000101010300000000000108080807000000000103070e010a000000000102010a06020e0000000000020b0207080c00000001040a09000c080000010303020400000000000000000206000000⟩
def a64 : Packed := ⟨(278,206),.south,0x1010000000000000001040401000001000001030304040101030000010100020a0a09070000000001030710030a000000000102010a09060f0000000000020b050b090c00000001050c0a000c080000010304040500000000000000000307000000⟩
def a128 : Packed := ⟨(276,206),.south,0x1010000000000000001040401000001000001030307070202030000010201050f0d0a070000000002070c14050a000000000106060d0b060f0000000001040d060b090c00000001060e0b000c080000010305050500000000000000000307000000⟩
def a192 : Packed := ⟨(276,208),.north,0x10100000000000101010303010000000105050706030400000103040a0e070405000001020107120f0b070000000002080e15050a000000000107070d0b060f0000000001040d060b090c00000001060e0b000c080000010305050500000000000000000307000000⟩
def a256 : Packed := ⟨(276,204),.south,0x10100000000000101010303010000000108080807030400000103070e110a050500000102010a16120e0800000000020b1217080c000000000108090e0c08100000000001040d060c0b0d00000001060e0b000d090000010305050500000000000000000307000000⟩
def a284 : Packed := ⟨(276,202),.north,0x10100000000000101010303010000000108080807030400000103070e110a050500000102010a16120e0800000000020b1217080c00000001040a090e0c08100001030302040d060c0b0d01030302060e0b000d090001040505050500000000000000000307000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a284 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a284 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a284 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRRRRRLRRLLLLL
#print axioms TurmiteLean.Highways.Frontier.LRLRRRRRLRRLLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRRRRRLRRLLLLL.blank_if_entry
