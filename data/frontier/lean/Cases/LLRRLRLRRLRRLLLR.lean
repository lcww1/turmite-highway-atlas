import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLRRLRRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1870,603,7,8⟩,0x3efdffffffff9f,⟨[.left,.left,.right,.right,.left,.right,.left,.right,.right,.left,.right,.right,.left,.left,.left,.right],by decide⟩,(-2,0)⟩
def clock : Nat := 20848730999
def period : Nat := 180

def a0 : Packed := ⟨(-1864,605),.west,0x4020000000000080501000000020e0802010000010f0b05010000000f0c060100000a0a070301000000000101000000⟩
def a64 : Packed := ⟨(-1868,607),.west,0x10100000000050402010000000a0a0502010002110e0804010002110e0904010002100d070201000b0b070301000000000101000000⟩
def a128 : Packed := ⟨(-1868,605),.west,0x10100000000050402010000000b0b060301000312100c0702010312100e0904010312100c0604010c0c090602010100000101000000⟩
def a180 : Packed := ⟨(-1866,605),.west,0x20200000000050504020000000c0c080501000313120e0802010313110f0b05010313100f0c06010c0c0a0a07030100000202010100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a180 52 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a180 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a180 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLRRLRRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRRLRRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRRLRRLLLR.blank_if_entry
