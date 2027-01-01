import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLRRLRRRLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1400,1249,10,10⟩,0x7ffffffdff7fdff3fc7f03c06,⟨[.left,.left,.left,.left,.right,.left,.right,.right,.left,.right,.right,.right,.left,.left,.left,.left],by decide⟩,(-1,1)⟩
def clock : Nat := 33832244551
def period : Nat := 162

def a0 : Packed := ⟨(-1392,1255),.west,0x202040400000000020306090a040000000000070b0d080303030000000c0d09050708050300000f0a06080a090803000000080a0c0b0b0803000000000f0d0d0a0603000000000000000804000000000000000000020000⟩
def a64 : Packed := ⟨(-1400,1255),.west,0x2020202000000000003060807020000000204070b0c060202020000080b0d080406070401000c0d0905070a090601000f0a06080a0a0a04000000080a0c0b0b0803000000000f0d0d0a0603000000000000000804000000000000000000020000⟩
def a128 : Packed := ⟨(-1398,1251),.west,0x202040400000000000306090a040000000204070b0d080303030000080b0d090507080503000c0d0906080a090803000f0a06090b0a0b08030000080a0d0c0c0906030000000f0d0e0c0704000000000000000907020000000000000000040200⟩
def a162 : Packed := ⟨(-1393,1256),.west,0x202040400000002020306090a040000000407070b0d080303030000090c0d090507080503000d0f0a06080a09080300100c080a0c0b0b08030000090c0f0d0d0a0603000000100e0e0c0804000000000000000907020000000000000000040200⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a162 34 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a162 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a162 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLRRLRRRLLLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRRLRRRLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRRLRRRLLLL.blank_if_entry
