import Propagation

namespace TurmiteLean.Highways.Frontier.LRRRLRLRLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-74,364,10,8⟩,0x3fcff1fc7f3f1f8f80c0,⟨[.left,.right,.right,.right,.left,.right,.left,.right,.left,.left,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 109658514
def period : Nat := 176

def a0 : Packed := ⟨(-65,365),.north,0x10101010100000000000204040301000000000808090604010000000903010006020000000a03060009000000000000000609000000000000⟩
def a64 : Packed := ⟨(-69,369),.north,0x202040401000000000003060a0a03000000000a0a0b0a08030000000a05050407020000000b0407030b00000000000000070a000000000000⟩
def a128 : Packed := ⟨(-67,371),.north,0x10201010101010000000007080707030100000000090e0c0c05000000000a0d100c09040000000a05050509030000000b0407030b00000000000000070a000000000000⟩
def a176 : Packed := ⟨(-67,367),.north,0x1010101010101010000010302020404030100000007080809060401000000090f0d0c06020100000a0f120c09040000000a07080609030000000b0408040b00000000000000070a000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a176 48 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a176 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a176 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRRLRLRLLLL
#print axioms TurmiteLean.Highways.Frontier.LRRRLRLRLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRRLRLRLLLL.blank_if_entry
