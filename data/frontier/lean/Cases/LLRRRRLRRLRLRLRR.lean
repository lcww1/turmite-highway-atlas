import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-305,-191,7,10⟩,0x60e1e3cfbffffffbf,⟨[.left,.left,.right,.right,.right,.right,.left,.right,.right,.left,.right,.left,.right,.left,.right,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 102375435
def period : Nat := 208

def a0 : Packed := ⟨(-302,-183),.west,0x100000000000002000000000000050200000000000804000000000a08040000000f0e0802000005080c09020000010204040200000000000000000000000000000000⟩
def a64 : Packed := ⟨(-304,-187),.west,0x201000000000004020100000000060401000000000906010000000b0b0701000010100b060100060b0e0b050100030506060401000101010101010000000000000000⟩
def a128 : Packed := ⟨(-302,-189),.west,0x201000000000004020100000000060401000000000906010000000b0b0702010010100b070401060b100f08030103060b0d0903010103050505040100010101010101⟩
def a192 : Packed := ⟨(-304,-187),.west,0x201000000000004020100000000060401000000000907020000000b0c0904020010100c090704060b100f0a080403060b0f0e0802010305080c090200010102040402⟩
def a208 : Packed := ⟨(-304,-185),.west,0x201000000000006040100000000090701000000000a09020000000b0c0a05020010100c090804060b100f0a080403060b0f0e0802010305080c090200010102040402⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a208 16 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a208 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a208 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR
#print axioms TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR.blank_if_entry
