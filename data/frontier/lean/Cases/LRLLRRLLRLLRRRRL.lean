import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLRRLLRLLRRRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-52,19,6,11⟩,0x3ffff7df7ffffffcc,⟨[.left,.right,.left,.left,.right,.right,.left,.left,.right,.left,.left,.right,.right,.right,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 188227178
def period : Nat := 168

def a0 : Packed := ⟨(-49,19),.north,0x102020100000006040100000008030000000006030000000906030000000a0603000000090302010000090302010000000002010000⟩
def a64 : Packed := ⟨(-49,21),.south,0x102020100000006040100000009050100000009080301000a0a080301000b0a080301000a06060401000a0404030000000003020000⟩
def a128 : Packed := ⟨(-47,27),.south,0x10101010000020303030100010406050200000808050200000b09050200000a0a0502000a0b090301000b0b090301000a07070401000a0404030000000003020000⟩
def a168 : Packed := ⟨(-51,21),.north,0x10101020201020405060401020609080300000909060300000b09060300000a0a0603000a0b090302010b0b090302010a07070402010a0404030101000003020000⟩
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
end TurmiteLean.Highways.Frontier.LRLLRRLLRLLRRRRL
#print axioms TurmiteLean.Highways.Frontier.LRLLRRLLRLLRRRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLRRLLRLLRRRRL.blank_if_entry
