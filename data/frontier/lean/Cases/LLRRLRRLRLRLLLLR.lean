import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRLRLRLLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1109,-593,6,11⟩,0x3ffffffffffffffff,⟨[.left,.left,.right,.right,.left,.right,.right,.left,.right,.left,.right,.left,.left,.left,.left,.right],by decide⟩,(-2,0)⟩
def clock : Nat := 6812296031
def period : Nat := 188

def a0 : Packed := ⟨(-1104,-583),.west,0x100000000000301000000000602010000000a04010000000904010000000705020100000b07040100000b0504010000070201010000040100000000010100000000⟩
def a64 : Packed := ⟨(-1104,-587),.east,0x200000000000402010100000705040100000d0b070200000c0a060300000908050300000c09060200000b0504010000070201010000040100000000010100000000⟩
def a128 : Packed := ⟨(-1108,-589),.east,0x200000000000402010100000705040201000e0c080401000d0c080401000a09060502010d0b080603010c0807040200080504020000050402000000020200000000⟩
def a188 : Packed := ⟨(-1106,-583),.west,0x202010000000505030100000808060201000e0e0a0401000d0d090401000a0a070502010d0d0b0704010c0c0b050401090907020101060604010000020201010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a188 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a188 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a188 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRRLRLRLLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLRLRLLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLRLRLLLLR.blank_if_entry
