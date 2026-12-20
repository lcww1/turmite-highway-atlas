import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLLRLRRLLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨731,-216,11,7⟩,0xe01ce7fefffffbff7fe,⟨[.left,.left,.right,.left,.right,.left,.left,.right,.left,.right,.right,.left,.left,.right,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 766032142
def period : Nat := 188

def a0 : Packed := ⟨(731,-213),.south,0x40000000000000000000103000006070900000000010305050505090d000000020503030404050505000002020101020200000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(739,-211),.south,0x2030500000000000000000205050000060709000000020404050505050a0e000002040504040405060606000205030304040502000000020201010202020200000000000000000000000000⟩
def a128 : Packed := ⟨(733,-215),.south,0x203050000000000000000030706000007090a0000000305050607090a0e0f00000204050506080c0c0806000205030304060a06010000020201010203030200000000000000000000000000⟩
def a188 : Packed := ⟨(733,-215),.south,0x203050000000000000000030706000007090a0000000406050607090a0e0f00010305060607090d0c0806010305050505090d07010002050303040405050502000202010102020000020200⟩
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
end TurmiteLean.Highways.Frontier.LLRLRLLRLRRLLRRL
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLRRLLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLRRLLRRL.blank_if_entry
