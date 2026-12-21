import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRRRLRLRLRRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-857,-131,8,8⟩,0x3f3f3f7fffffff3f,⟨[.left,.left,.left,.right,.right,.right,.right,.left,.right,.left,.right,.left,.right,.right,.right,.right],by decide⟩,(-2,0)⟩
def clock : Nat := 2832528620
def period : Nat := 156

def a0 : Packed := ⟨(-850,-130),.north,0x1010000000000000705020000000000000c050100000001000c070100000b0a090805010000090806050201000007060301010000000000000000000000⟩
def a64 : Packed := ⟨(-856,-128),.south,0x202000000000000080703020200000001100c070200000303100d0602000c0c0b09050201000a0906050201000008070301010000000000000000000000⟩
def a128 : Packed := ⟨(-856,-126),.north,0x202010100000000080805030200000001110e080301000303110f0a06010c0c0b0a080705010a0a09080503010108080705020000000000010100000000⟩
def a156 : Packed := ⟨(-852,-130),.north,0x20201010000000008080705020000000111100c050100030311100c07010c0c0b0a090805010a0a09080605020108080706030101000000020200000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a156 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a156 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a156 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRRRLRLRLRRRR
#print axioms TurmiteLean.Highways.Frontier.LLLRRRRLRLRLRRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRRRLRLRLRRRR.blank_if_entry
