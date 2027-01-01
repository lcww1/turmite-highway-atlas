import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLRRLLRLRRRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨424,1909,7,10⟩,0x3c7cf9fbffffffdf86,⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.left,.right,.right,.right,.right,.left],by decide⟩,(1,1)⟩
def clock : Nat := 59375094848
def period : Nat := 210

def a0 : Packed := ⟨(428,1910),.north,0x4040404000000040e0f0a000000040f06020c0000040d0609040d00020c050a0d07000207020a0e020000030d080d0200000006020b0f00000000080400⟩
def a64 : Packed := ⟨(428,1912),.south,0x4040404000000040e0f0a000000051006020c0000050f080b060e00030f080d120a000309040d1204000004100b0f0300000108040d1000000000090500⟩
def a128 : Packed := ⟨(430,1918),.north,0x2020101000000030b0905040000030c130f0a000003091207020c00010710090c060e01040f090e120a00030b060d1204000005110b0f0300000108040d1000000000090500⟩
def a192 : Packed := ⟨(426,1916),.north,0x4040404000000040e0e09050000040f15100b0000040d1508040d00020b140a0d070e0206110a0e120a00030c070d1204000005110b0f0300000108040d1000000000090500⟩
def a210 : Packed := ⟨(429,1911),.north,0x4040404000000040e0f0a050000040f16120c0000040d1609040d00020c150a0d070e0207120a0e120a00030d080d1204000006120b0f0300010208040d1000000000090500⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a210 18 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a210 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a210 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLRRLLRLRRRRL
#print axioms TurmiteLean.Highways.Frontier.LLLLLRRLLRLRRRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLRRLLRLRRRRL.blank_if_entry
