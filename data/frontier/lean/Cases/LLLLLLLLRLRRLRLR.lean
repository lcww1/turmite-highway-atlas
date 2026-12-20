import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLLLLRLRRLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨150,204,7,9⟩,0x78f9fbffffffbf3e,⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.right,.left,.right,.left,.right],by decide⟩,(2,2)⟩
def clock : Nat := 101217801
def period : Nat := 460

def a0 : Packed := ⟨(151,204),.east,0x4040404000000040f000904000006020a040b000006020a0f0a000006020a0f0000000601090f000000040e060c00⟩
def a64 : Packed := ⟨(155,208),.east,0x2020202000000020b0b06040000020c1500090400020b050b040b000008050b0f0a000006030b0f00000006010a10000000040e060d00⟩
def a128 : Packed := ⟨(155,210),.east,0x2020202000000020c0b06040000040e1500090400040e070b040b00040e070b0f0a00040e070b0f0000040e050a10000004080e060d00⟩
def a192 : Packed := ⟨(151,208),.east,0x4040404000000040f100904000005111a040b050005110a0e080e00040f080c120c00040e070c100000040e050a10000004080e060d00⟩
def a256 : Packed := ⟨(155,210),.west,0x80804040000020a14100904000207121b040b050005120b0f0a0e0005120b0f140c0005100a10120000040e060d12000004080f070d00⟩
def a320 : Packed := ⟨(155,208),.east,0x4040404000000040f0f0804000004101710090400040c151b040b050007150b0f0a0e0005120b0f140c0005100a10120000040e060d12000004080f070d00⟩
def a384 : Packed := ⟨(153,210),.west,0x4040404000000040f1009040000061219120b05000612191c070d05040f180b100b0e040b140b0f140c0007120a10120000040e060d12000004080f070d00⟩
def a448 : Packed := ⟨(153,208),.west,0x4040404000000040f100904000006121a140b050006121a1f0a0e0506121a0e140c0e0611190d10140c040e150a10120004080e060d12000004080f070d00⟩
def a460 : Packed := ⟨(153,206),.east,0x4040404000000040f100904000006121a140b050006121a1f0a0e0506121a0f140c0e0611190f12140c040e160c12120004080f070d12000004080f070d00⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a448 64 := Zone.leg (by decide +kernel)
theorem part448 : band.Leg a448 a460 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a460 period :=
  (Zone.Leg.append (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192)) (Zone.Leg.append (Zone.Leg.append part256 part320) (Zone.Leg.append part384 part448)))
theorem closes : band.checked a0 a460 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLLLLRLRRLRLR
#print axioms TurmiteLean.Highways.Frontier.LLLLLLLLRLRRLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLLLLRLRRLRLR.blank_if_entry
