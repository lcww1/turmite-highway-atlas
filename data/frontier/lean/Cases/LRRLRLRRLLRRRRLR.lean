import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLRRLLRRRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-418,405,10,9⟩,0x7f7fdff7ffff1fc1f0380e,⟨[.left,.right,.right,.left,.right,.left,.right,.right,.left,.left,.right,.right,.right,.right,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 302131598
def period : Nat := 168

def a0 : Packed := ⟨(-409,409),.north,0x103030101010000000001070703030100000506060608070301000000000006070603010000000000000003020100000000000000000201000000000000000004000000⟩
def a64 : Packed := ⟨(-413,409),.south,0x10100000101010100000103050503030301000001030a0a04040301000607070708070403010000000006070604030100000000000003020403000000000000000305030000000000000005020100⟩
def a128 : Packed := ⟨(-415,413),.north,0x1010101010100010100010403020301000104060605050402010001040c0c0606040201060707090c0a0503020100000007090805030201000000000004030504000000000000000406030000000000000005020100⟩
def a168 : Packed := ⟨(-411,411),.north,0x1030301010100010100010707030301000205060606080703010002070e0c06070603010607080b0d0b06030201000000070a0905030201000000000004030504000000000000000406030000000000000005020100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a168 40 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a168 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a168 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRLRRLLRRRRLR
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRRLLRRRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRRLLRRRRLR.blank_if_entry
