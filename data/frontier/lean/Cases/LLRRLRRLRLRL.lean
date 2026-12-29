import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRLRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-496,94,7,9⟩,0x7ffffffff7efcf8f,⟨[.left,.left,.right,.right,.left,.right,.right,.left,.right,.left,.right,.left],by decide⟩,(-2,0)⟩
def clock : Nat := 504911427
def period : Nat := 148

def a0 : Packed := ⟨(-490,101),.west,0x20101000000000604010000000008060201010000020b060401000000020905020000000907040200000000040200000000000000000000⟩
def a64 : Packed := ⟨(-492,97),.east,0x202000000000005040200000000080704020000000a090504020000030d090704020000030b08050200000907050401000000040201010000000000000000⟩
def a128 : Packed := ⟨(-494,97),.west,0x202000000000005040201010000080705040100000a0a0705020101030f0c0805040100040e0c080502000909090704020000050504020000000002020000⟩
def a148 : Packed := ⟨(-492,101),.west,0x202000000000005050201010000080806040100000a0a0806020101030f0e0b0604010005110e090502000a0a090704020000050504020000000002020000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a148 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a148 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a148 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRRLRLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLRLRL.blank_if_entry
