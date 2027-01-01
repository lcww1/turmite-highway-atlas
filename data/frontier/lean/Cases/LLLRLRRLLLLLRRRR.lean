import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLRRLLLLLRRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1626,2714,9,11⟩,0x7e3f1feff7f3ffffffdf1f8c0,⟨[.left,.left,.left,.right,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 77426908171
def period : Nat := 332

def a0 : Packed := ⟨(1628,2715),.east,0x2020202000000000002060602000000000003080905040000000003080b0a090a08000002070b0c0b0c0a000002070b0e01020f000003080b0f05000000000304060e020000000000000000000000⟩
def a64 : Packed := ⟨(1630,2719),.east,0x2020202000000000002060602000000000003080905040000000003090e0f0b0b09000002081014100e0b000002080e1406030f000003090c1309000000000304060f040000000000000000000000⟩
def a128 : Packed := ⟨(1630,2717),.west,0x30302020000000000040807040100000000040a0b080600000001050b10110d0b090001050b1115110e0b0000040b0e1406030f0000050c0d1309000000020606070f040000000202000000000000⟩
def a192 : Packed := ⟨(1632,2723),.west,0x3020000000000000003070504040403000001070a090a0803000001050a0b0c0a00000001050b10120e0b090001050b1216110e0b0000040b0f1406030f0000050c0d1309000000020606070f040000000202000000000000⟩
def a256 : Packed := ⟨(1632,2719),.west,0x2020202000000000002060602000000000003080905040404030003070a0a090a0803000105090b0b0c0a00000104070c10120e0b090002070c1216110e0b0000050c0f1406030f0000050c0d1309000000020606070f040000000202000000000000⟩
def a320 : Packed := ⟨(1628,2719),.east,0x2020202000000000002060602000000000003080905040404030003080b0a090a08030002070b0c0b0c0a000002070b0e11120e0d0a03080b0f141612110d0304060e11150704100000050c0e1409000000020606070f040000000202000000000000⟩
def a332 : Packed := ⟨(1630,2717),.east,0x2020202000000000002060602000000000003080905040404030003080b0a090a08030002070b0c0b0c0a000002070b0e11120f0d0a03080b0f151813110d0304060e12180804100000050c0e150a000000020606070f040000000202000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a332 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a332 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a332 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLRRLLLLLRRRR
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRLLLLLRRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRLLLLLRRRR.blank_if_entry
