import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLLRRLRLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-530,324,8,10⟩,0x3f7f7f3ffffffef8f020,⟨[.left,.left,.right,.right,.left,.right,.left,.left,.right,.right,.left,.right,.left,.right,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 684984045
def period : Nat := 180

def a0 : Packed := ⟨(-525,324),.west,0x1010101010000000004040401000004070a0904010000070c0d08040100000e0f090604010000020b0705020000000d0a0602000000000000030000000000⟩
def a64 : Packed := ⟨(-529,328),.west,0x101010101010000020404040401000000070a0904010004070c0d08040100070d0e08050300000e100a0604010000020b0806020000000d0a0703000000000000040000000000⟩
def a128 : Packed := ⟨(-529,330),.west,0x101020303020000020406090802000000070c0c07020005080d0e08050200080f110a060401000e110d0905020100030d0a07020000000e0c0803000000000000040000000000⟩
def a180 : Packed := ⟨(-527,326),.west,0x101010101010001020404040401000204070a0904010000070c0d08040105090e0f090604010910120b070502010f120d0a06020100030e0b09030000000e0c0904000000000000040000000000⟩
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
end TurmiteLean.Highways.Frontier.LLRRLRLLRRLRLRRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLRRLRLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLRRLRLRRL.blank_if_entry
