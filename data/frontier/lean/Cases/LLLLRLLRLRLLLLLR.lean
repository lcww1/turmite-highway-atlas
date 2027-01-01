import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLLRLRLLLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1723,-2484,11,10⟩,0x300e0fa1fcdfbfffffffdff9ff,⟨[.left,.left,.left,.left,.right,.left,.left,.right,.left,.right,.left,.left,.left,.left,.left,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 90341965546
def period : Nat := 356

def a0 : Packed := ⟨(-1717,-2477),.south,0x504000000000000040c090b040000000000000c0200070000000000010b000c0d05000000000a080b080304040000000303050708030000000000000003030303000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-1717,-2483),.south,0x504000000000000070f090b040000000000000e0703070000000000010b000e1006000000000a080b080406080300000303050709060203030000000003040608030000000000000001010303000000000000000000000000000000⟩
def a128 : Packed := ⟨(-1715,-2479),.north,0x504000000000000070f090b040000000000000e0703070000000000030d000e1006000000000c0c0f0b05060803000004070a0b0d08020303000001050a070709030000000000030302020303000000000000000000000000000000⟩
def a192 : Packed := ⟨(-1721,-2481),.north,0x504000000000000070f090b040000000000000e0703070000000000040e000e1107030300000c0c120e05080c08030004070a0d1009060806020001050a07070b070202020000030302020404000000000000000000000000000000⟩
def a256 : Packed := ⟨(-1719,-2477),.north,0x50400000000000007100a0b040000000000000e0805080000000000040e000e1208030300000c0c120e070a0d09030004070c0f110b070a09030001050c0a080b080303030000030303050708030000000000000003030303000000⟩
def a320 : Packed := ⟨(-1721,-2479),.north,0x50400000000000007100c0d040000000000000e08060b0203030000040e000e140c080903000c0c120e070c1210070004070c0f110b070c0d050001050c0a080b080304040000030303050708030000000000000003030303000000⟩
def a356 : Packed := ⟨(-1719,-2479),.south,0x3030000000000000000070903000000000007100d11070000000000000e08080d0305040000040e000e140c090b04000c0c120e070c1210070004070c0f110b070c0d050001050c0a080b080304040000030303050708030000000000000003030303000000⟩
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
end TurmiteLean.Highways.Frontier.LLLLRLLRLRLLLLLR
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLRLRLLLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLRLRLLLLLR.blank_if_entry
