import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRRLLRLRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨49,975,9,10⟩,0x1fffffffffffffff1e1e080,⟨[.left,.left,.right,.right,.left,.right,.right,.right,.left,.left,.right,.left,.right,.left,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 3488723163
def period : Nat := 236

def a0 : Packed := ⟨(56,975),.east,0x102020101010100000405050303040100000707050607030100000a08080a07030100000b0b0f0b060401000000000f0b060200000000000e090300000000000f00000000000000⟩
def a64 : Packed := ⟨(52,981),.west,0x10102020000000000020405040201010000050707040505010000090a070709050100000c0b090c0a040100000c0c0f0d08040100000000110d06020000000001100a0300000000001000000000000000⟩
def a128 : Packed := ⟨(54,981),.east,0x10102020101010100020405050303040100050707050708040100090a07070c0a0401000c0b0a0e0d080401000c0c100f0c070201000000110d08040000000001100a0300000000001000000000000000⟩
def a192 : Packed := ⟨(52,981),.east,0x10102020000000001020405040202020002050707040507020005090a080809070200090c0b0b0e0a0502000c0c0c100e080401000c0c100f0c070201000000110d08040000000001100a0300000000001000000000000000⟩
def a236 : Packed := ⟨(54,977),.east,0x10102020101010101020405050303040102050707050607030105090a08080a070301090c0b0b0f0b0604010c0c0c100f0b0602010c0c10100e090301000000110f0b040000000001100b0400000000001000000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a236 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a236 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a236 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRRRLLRLRLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLLRLRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLLRLRLRL.blank_if_entry
