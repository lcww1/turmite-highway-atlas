import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRLRLLLRLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-376,-274,8,11⟩,0x387c7e3fffffffffff7f3f,⟨[.left,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left,.right,.left,.right,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 176639857
def period : Nat := 356

def a0 : Packed := ⟨(-371,-264),.west,0xa030100000000040d07010000000007010a030000000000050b030000000406040d040000000d00030f0803000006080b0e090300000102030606010000000001010101000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-373,-268),.east,0xc05020000000005110b030100000008040f070100000000070e0703000004070610080300000d0104120b03000006080b0e090300000102030606010000000001010101000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-373,-270),.west,0xc05020000000005110c050200000008051109020000000009110803000005080812090300000f0406130b030000070d10110a0300000206080907010000010102020101000000000000000000000000000000000000⟩
def a192 : Packed := ⟨(-373,-270),.west,0xc05020000000005110c0502000000080511090200000000091108030000050808140b0401000f0407160f060100070d11140e0702000206080b0d070200010102030606010000000001010101000000000000000000⟩
def a256 : Packed := ⟨(-373,-272),.east,0xc05020000000005110c05020000000805110902000000000a1208030000050809160d0501000f05081813080100070f14161209020002070d1010090200010206080807010000010102020101000000000000000000⟩
def a320 : Packed := ⟨(-373,-270),.east,0xc05020000000005110c05020000000805110902000000000a1208030000050809160d0501000f05081814090100070f1416130d040002070d10130f0803010206080b0e090300010102030606010000000001010101⟩
def a356 : Packed := ⟨(-373,-266),.west,0xc05020000000005110c05020000000805130a03010000000a140d07010005080917110a03000f050819150b0300070f1416140d040002070d10130f0803010206080b0e090300010102030606010000000001010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a356 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a356 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a356 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRRLRLLLRLRLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRRLRLLLRLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRLRLLLRLRLL.blank_if_entry
