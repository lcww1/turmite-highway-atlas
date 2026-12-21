import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLLRRRLRLLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨383,517,6,8⟩,0xf3cfbfffe708,⟨[.left,.left,.left,.left,.left,.left,.right,.right,.right,.left,.right,.left,.left,.right,.left,.left],by decide⟩,(1,1)⟩
def clock : Nat := 1345871287
def period : Nat := 130

def a0 : Packed := ⟨(386,517),.east,0x30303000000030d0d060000040f0b040700040a0904060000050e0d00000000070000000000000000⟩
def a64 : Packed := ⟨(386,521),.east,0x10101010000010808040000020a130f07000207120f060800040c0c0607000006100e00000001080000000001000000⟩
def a128 : Packed := ⟨(386,519),.east,0x30303030000030d0d060000040f1b140700040a1914060800050e0d0607000006110e00000001080000000001000000⟩
def a130 : Packed := ⟨(387,518),.east,0x30303030000030d0d060000040f1b140700040a1914060800050e0d0607000007110e00000002080000000001000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a130 2 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a130 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a130 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLLRRRLRLLRLL
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRRRLRLLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRRRLRLLRLL.blank_if_entry
