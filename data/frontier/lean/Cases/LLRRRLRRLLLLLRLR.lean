import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLRRLLLLLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨216,1126,11,11⟩,0x1f83f07f8ff1ffbff7fffffff3fc3c0,⟨[.left,.left,.right,.right,.right,.left,.right,.right,.left,.left,.left,.left,.left,.right,.left,.right],by decide⟩,(2,2)⟩
def clock : Nat := 5685256723
def period : Nat := 320

def a0 : Packed := ⟨(216,1129),.east,0x202010100000000000000030604020100000000000003060706030100000000000306070908040100000000030607090c0b0602020000030607090c000e0905000003070a0b0c0f010000000002060c010f0b000000000001050a000000000000⟩
def a64 : Packed := ⟨(222,1131),.west,0x101010100000000000000010405030100000000000001040807030100000000000104070908040100000000010407080a090501000000010406080a0c0c07030300010406080a0c000f0a06000104080b0b0c0f010000000104080d010f0b000000000102060b000000000000⟩
def a128 : Packed := ⟨(220,1131),.west,0x101010100000000000000010405030100000000000001040807030100000000000104070908040100000000010407090b090602000000010407090b0e0f0903030001050a0b0a0f05110a060001050c100d0f130200000001050a0f03110c000000000103070b000000000000⟩
def a192 : Packed := ⟨(224,1135),.east,0x101010100000000000000010403020100000000000001040605030100000000000104060808040100000000010406080a090501000000010406080a0c0c07020000010406080a0c10100903030102060b0b0a0f05110a060001050c100d0f130200000001050a0f03110c000000000103070b000000000000⟩
def a256 : Packed := ⟨(224,1127),.west,0x202010100000000000000030604020100000000000003060706030100000000000306070908040100000000030607090a090501000000030607090a0c0c07020000030708090a0c101009030302060a0c0b0a0f05110a060105090d100d0f130200000103060b0f03110c000000000103070b000000000000⟩
def a320 : Packed := ⟨(218,1131),.east,0x202010100000000000000030604020100000000000003060706030100000000000306070908040100000000030607090c0b0602020200030607090c100e0905020003070a0b0c0f11110a030302060c110f0b0f05110a0601050a11130d0f130200000103080d1003110c000000000104080b000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a320 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a320 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLRRLLLLLRLR
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLLLLLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLLLLLRLR.blank_if_entry
