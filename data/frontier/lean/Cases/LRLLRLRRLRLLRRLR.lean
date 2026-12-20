import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLRLRRLRLLRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨112,-502,11,12⟩,0x380700f8ff3fe7fcff9fffffffdffbff,⟨[.left,.right,.left,.left,.right,.left,.right,.right,.left,.right,.left,.left,.right,.right,.left,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 304715291
def period : Nat := 212

def a0 : Packed := ⟨(122,-499),.west,0x100000000000000000000020000000000000000000002000000000000000d0b0502000000000000090a0b0502000000000000090909060301000000000006080606060301000000000105060606030100000202020304040201000000010101000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(114,-491),.west,0x101000000000000000000040200000000000000000004030100000000000d0c0604030100000000090a0c0906010000000000090a0b0b07010000000000060a0808080301000000000106070606030100000303030405040201000000020203020000000000000000000101000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(114,-499),.west,0x202010000000000000000050401000000000000000005040100000000000e0d06050502000000000a0c0e0a080502000000000a0c0c0d0b050200000000070c090a0b0502000000000207080707040100000303030405040202000000020203020000000000000000000101000000000000000000000000000000000000⟩
def a192 : Packed := ⟨(116,-501),.east,0x202010000000000000000050401000000000000000005040100000000000e0d06050502000000000a0c0e0a080502000000000a0c0c0d0b050200000000070c090a0b0502000000000207080809060301000303030405060506060301020203020103040606030100000101010203040201000000000000000000000000⟩
def a212 : Packed := ⟨(120,-501),.west,0x202010000000000000000050401000000000000000005040100000000000e0d06050502000000000a0c0e0a080502000000000a0c0c0d0b050200000000070c090a0b0502000000000207090909060301000303030406080606060301020203020105060606030100010202020304040201000001010101000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a212 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a212 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a212 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLLRLRRLRLLRRLR
#print axioms TurmiteLean.Highways.Frontier.LRLLRLRRLRLLRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLRLRRLRLLRRLR.blank_if_entry
