import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRRRLLLRRLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1115,-1268,11,10⟩,0x303fdfffffffffffffdffbfe7f8,⟨[.left,.right,.right,.left,.right,.right,.right,.left,.left,.left,.right,.right,.left,.right,.right,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 10248804937
def period : Nat := 216

def a0 : Packed := ⟨(1115,-1260),.east,0x907000000000000000307060607030300050000030504050403030409000001050703020202070f0000010404030201040c0f0000010101010102070b060000000000000103040300000000000000010100000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(1123,-1262),.west,0x90700000000000000030706060703030006000003050405040303050a000101050703020203080f0001020404030202060e1000010302020201040c0f0700010101010102070b0600000000000001030403010000000000000101000000000000000000000000000000⟩
def a128 : Packed := ⟨(1121,-1268),.east,0xa0800000000000000030807070803030006000004060405050403060b0001020507030203050a100001020404030203080f1000010302020202060e1007000101010101040c0f0700000000000001070b06010000000000000204030100000000000000010000000000⟩
def a192 : Packed := ⟨(1123,-1262),.west,0xa0800000000000001040807070803030006010508060405050403060b0307050607030203050a100305040504030203080f1001050703020202060e1007010404030201040c0f0700010101010102070b06010000000000010304030100000000000001010000000000⟩
def a216 : Packed := ⟨(1117,-1262),.east,0xa0800000000000001040908080904040006010509070506060604060b0307060607030304050b10030504050403030409101001050703020202070f1007010404030201040c0f0700010101010102070b06010000000000010304030100000000000001010000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a216 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a216 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a216 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRRRLLLRRLRRR
#print axioms TurmiteLean.Highways.Frontier.LRRLRRRLLLRRLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRRRLLLRRLRRR.blank_if_entry
