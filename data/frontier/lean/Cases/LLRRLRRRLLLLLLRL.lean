import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRRLLLLLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1148,-1001,11,10⟩,0xc03c0fe1fc3ff7fffffffbfe7f8,⟨[.left,.left,.right,.right,.left,.right,.right,.right,.left,.left,.left,.left,.left,.left,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 10789703840
def period : Nat := 292

def a0 : Packed := ⟨(1152,-994),.south,0x1000000000000000000000204000000000000000002040407010000000000000205060d0900000000000001030700020e0c090000000103080a08070502010000010405050402010000000001010202010100000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(1150,-998),.south,0x1000000000000000000000204000000000000000002040408020000000000000205080f0900000000000001040b04030e0d0a00000001050c0f0c090704020000010508080704010101000001020404020100000000000001010101000000000000000000000000000000⟩
def a128 : Packed := ⟨(1156,-996),.north,0x100000000000000000000020400000000000000000204040802000000000000020508110b00000000000002050d0907100f0b000001030710120e0c090502000103080a080705020101000104050504020100000000010102020101000000000000000000000000000000⟩
def a192 : Packed := ⟨(1152,-998),.north,0x100000000000000000101020400000000000000010405040802000000000001030609110b00000000000103070f0907100f0b000001040b14130e0c0905020001050c0f0c0805020101000105080807040100000000010204040201000000000000010101010000000000⟩
def a256 : Packed := ⟨(1156,-1000),.south,0x100000000000000000101020400000000000000010405040802000000000001030609110b0000000000010307110b07100f0b000002050d1917100f0b050200020710120e0c090502010002080a0807050201010000020405040201000000000000020201010000000000⟩
def a292 : Packed := ⟨(1154,-996),.south,0x1020000000000000000010204050000000000000001050705080200000000000204070a110b0000000002040407110b07100f0b000205060d1917100f0b050201030710120e0c090502010103080a0807050201010001040505040201000000000101020201010000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a292 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a292 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a292 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRRRLLLLLLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLLLLLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLLLLLLRL.blank_if_entry
