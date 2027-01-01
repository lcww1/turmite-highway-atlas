import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLRRLLLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-3117,-606,10,9⟩,0xff7fdff7ffff7fdff37806,⟨[.left,.left,.right,.left,.right,.right,.left,.right,.right,.left,.left,.left,.left,.right,.right,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 61574108016
def period : Nat := 272

def a0 : Packed := ⟨(-3108,-602),.north,0x30302000000000000000907020000000000000c0f0902020202020000000e08060606050200000009070a0b080402000000000a0b00050302000000000000000000000000⟩
def a64 : Packed := ⟨(-3114,-602),.north,0x202000000000000030405020001010000000a08030101030402000d100902030305070200000e08060607070401000009070a0b0a0603010000000a0b00060505020000000000000000020200⟩
def a128 : Packed := ⟨(-3112,-600),.north,0x101000000000000000103040200000000000004080a050101010000000c0d080504040402000d130d03030709070200000f09060609090401000009070a0b0a0603010000000a0b00060505020000000000000000020200⟩
def a192 : Packed := ⟨(-3112,-602),.south,0x203030200000000000104080702000000000004080c080202020202000c0d080606060605020d130d0304090b080402000f0906070a0a0503020009070a0b0a0604020000000a0b00060505020000000000000000020200⟩
def a256 : Packed := ⟨(-3110,-604),.north,0x2030302000000000001050907020000000000060c0f090202020202000f130d0806060605020d151208070a0b08040200100c0a0a0b0a0503020009080d0d0a0604020000000b0c00060505020000000000000000020200⟩
def a272 : Packed := ⟨(-3110,-600),.north,0x2030302000000000001050907020000000000060c0f090202020202000f140e0806060605020d161409070a0b08040200130f0a0a0b0a050302000b0a0d0d0a0604020000000b0c00060505020000000000000000020200⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a272 16 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a272 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a272 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRRLRRLLLLRRR
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRRLLLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRRLLLLRRR.blank_if_entry
