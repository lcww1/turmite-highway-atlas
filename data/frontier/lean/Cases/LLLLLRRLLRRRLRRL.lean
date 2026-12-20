import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLRRLLRRRLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨129,-453,8,10⟩,0x40787cfeff7fffff7f3f,⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.right,.left,.right,.right,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 715636413
def period : Nat := 344

def a0 : Packed := ⟨(135,-444),.west,0x8000000000000000b040b040000000009070106010000050909050a0100000e0307050d040000000c00050f0400000105090e0e040000000004040404000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(131,-450),.west,0x9000000000000000c060c04000000000a0a0409030000050a0a070e0401000e03070610070100000c0006120701000105090e11070100000004050707010000000001010101000000000000000000⟩
def a128 : Packed := ⟨(131,-450),.west,0x9000000000000000c060d05000000000a0a060c040000060b0b09100501000f05090710070100000e03071208020002070c10140b0200010105070b0b020000000002020202000000000000000000⟩
def a192 : Packed := ⟨(131,-450),.east,0x9000000000000000c060d05000000000a0a060d050000060b0b09110702000f050907130b0200000e0307160f050002070c1016110600010105090e10060000000004040505000000000000000000⟩
def a256 : Packed := ⟨(131,-448),.east,0x9000000000000000c060d05000000000a0a060d050000060b0b09110803000f050907140c0401000e03081710070102070d12171208020102070b0f130b0200010105060a0b020000000002020202⟩
def a320 : Packed := ⟨(131,-452),.west,0x9000000000000000c060d05000000000a0a070e050000060b0c0b130a04000f060b0917100501000f05091913080102070e1317130b040102070c10140e0400010105080c0e040000000003030404⟩
def a344 : Packed := ⟨(133,-446),.west,0x9000000000000000c070e05000000000a0b080f050000060b0c0b140b04000f060b0917110601000f050919150a0102070e1317150d040102070c10150f0400010105090e0e040000000004040404⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a344 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a344 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a344 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLRRLLRRRLRRL
#print axioms TurmiteLean.Highways.Frontier.LLLLLRRLLRRRLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLRRLLRRRLRRL.blank_if_entry
