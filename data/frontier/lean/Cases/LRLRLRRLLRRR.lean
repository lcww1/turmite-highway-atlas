import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRLRRLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨770,2281,11,10⟩,0x3fc7fcffdffbffffffffffcfe004,⟨[.left,.right,.left,.right,.left,.right,.right,.left,.left,.right,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 6454685427
def period : Nat := 188

def a0 : Packed := ⟨(772,2281),.west,0x10100000000000000000104040100000100000001030304040100020300000102010206060304050000000002060607070705000000010405060709090500000103030208020b000000000000000000000b0000⟩
def a64 : Packed := ⟨(772,2285),.east,0x10100000101000000000104040101030300000001030304040403030400000102020408080406060000000004090909090a06000000010507090b0b0a060000010303030a040c000000000000000000000c0000⟩
def a128 : Packed := ⟨(778,2289),.east,0x201000001010000000000030401000203010000000002060603040503000000010405070707050304000103030507090905060600010201060b0909090a06000000020607090b0b0a060000010303030a040c000000000000000000000c0000⟩
def a188 : Packed := ⟨(774,2283),.west,0x101000000000000000001040401000001010000010303040401000203010001020102060603040503000000020606070707050304000104050607090905060601030302080e0b09090a0601020104090b0b0b0b0a060000020404040a040c000000000000000000000c0000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a188 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a188 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a188 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRLRRLLRRR
#print axioms TurmiteLean.Highways.Frontier.LRLRLRRLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRLRRLLRRR.blank_if_entry
