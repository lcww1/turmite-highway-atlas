import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRLRRLLRRRRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨840,195,11,10⟩,0x3fc7fcffdffbffffffffffcfe01c,⟨[.left,.right,.left,.right,.left,.right,.right,.left,.left,.right,.right,.right,.right,.left,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 507690594
def period : Nat := 184

def a0 : Packed := ⟨(843,195),.north,0x101000000000000000001040401000001000000010303040401000203000001020102060603040500000000020606070707050000000104050607090905000001030302070b0900000000000000000807090000⟩
def a64 : Packed := ⟨(843,197),.north,0x1010000010100000000010404010103030000000103030404040303040000010202040808040506000000000409080808090600000001050708090a0a060000010303030a0f0b0000000000000000090a0b0000⟩
def a128 : Packed := ⟨(847,203),.north,0x1010000000000010201000203010000000001050603040503000000010405070707050304000103030507090905060600010201060b0909090a06000000020607090b0b0a060000010303030a0f0b0000000000000000090a0b0000⟩
def a184 : Packed := ⟨(845,197),.north,0x101000000000000000001040401000001010000010303040401000203010001020102060603040503000000020606070707050304000104050607090905060601030302070b0909090a06010201040807090b0b0a060000020404040a0f0b0000000000000000090a0b0000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a184 56 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a184 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a184 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRLRRLLRRRRLLL
#print axioms TurmiteLean.Highways.Frontier.LRLRLRRLLRRRRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRLRRLLRRRRLLL.blank_if_entry
