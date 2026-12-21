import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLRRRLLLLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨584,509,7,12⟩,0xfdffffefdffffefffdf1e,⟨[.left,.left,.left,.right,.right,.left,.right,.right,.right,.left,.left,.left,.left,.right,.right,.left],by decide⟩,(2,2)⟩
def clock : Nat := 1331005721
def period : Nat := 380

def a0 : Packed := ⟨(585,510),.east,0x202020201000002080b09000000020b040f000000020b04030f0000020800070a000002060c0400000001050b000600000103080e0300000002060b0000000001050c00⟩
def a64 : Packed := ⟨(587,516),.west,0x10101010000000106060302010001070c0b09000001040c050f000000020b06050f0000020903090a000002070e0500000002060b0107000002050a100400000003090e0000000001060d00⟩
def a128 : Packed := ⟨(589,514),.east,0x3040403000000050d0b06030100050f100c0a0000030910050f000000040d06050f0000030903090a000002070e0500000002060b0107000002050a100400000003090e0000000001060d00⟩
def a192 : Packed := ⟨(587,510),.east,0x3040403000000050d0b06030100050f100c0a0000030a110610000002060e08060f0002060b040a0a0001050a1006000001050a0d01070001050a0d1004000102060c0e0000000102060d00⟩
def a256 : Packed := ⟨(587,516),.east,0x3040403000000050d0b06030100050f110d0a0000030b13091100000309110a08100003090e050b0b0001060c1207000001050b0f03080001050c1012050001030a0f0f0000000204070d00⟩
def a320 : Packed := ⟨(589,516),.east,0x101010100000001060806030000020a110d070301020912130e0a0001050f1609110001050c130a081001050a0e050b0b0102060c1207000001050b0f03080001050c1012050001030a0f0f0000000204070d00⟩
def a380 : Packed := ⟨(587,512),.east,0x202020201010002080b09050201020b140f080502020b14130f0b00020810170a110002060c140b081001050b10060b0b0103080e1307000002060b1003080001050c1012050001030a0f0f0000000204070d00⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a380 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a380 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a380 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLRRRLLLLRRL
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRRRLLLLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRRRLLLLRRL.blank_if_entry
