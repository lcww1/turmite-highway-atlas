import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLRLRRRLLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨74,-262,8,9⟩,0x383c7e7fffff7f7f3f,⟨[.left,.left,.left,.left,.right,.left,.right,.left,.right,.right,.right,.left,.left,.left,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 108613197
def period : Nat := 356

def a0 : Packed := ⟨(79,-254),.west,0x307020000000000090d05020000000d090109020000000407020b040000090d000e0904000004080a0804000000000204040000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(79,-260),.west,0x4070200000000000a0e05020000000d0a0209040200000508020c0702000a0f010f0b07020005090b0a07040200000406070402000000020202020000000000000000000000⟩
def a128 : Packed := ⟨(77,-254),.west,0x4080200000000000a0f07030000000d0a030c060200000508030f0902000a0f0112100b040005090d0e0c0904000004080a0804000000020204040000000000000000000000⟩
def a192 : Packed := ⟨(79,-260),.west,0x5090300000000000e1408030000000e0f0a0f06020000060d0a120902000a0f0518120b0400050a0e100e0904000005080a0804000000020204040000000000000000000000⟩
def a256 : Packed := ⟨(75,-260),.west,0x5090300000000000e1408030000000e0f0a0f06020000060d0a120904020a0f0518120c0702050a0f11110d07020005090c0c09040200020407070402000000020202020000⟩
def a320 : Packed := ⟨(77,-258),.west,0x5090300000000000e1509030000000e0f0b1107020000060e0c140b05020a0f061b140f0902050a0f1213100b040005090d0e0c0904000204080a0804000000020204040000⟩
def a356 : Packed := ⟨(77,-256),.west,0x5090300000000000e1509030000000e0f0e1307020000060e0f190d05020a0f061d19110902050a0f1417120b040005090d100e0904000204080a0804000000020204040000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a356 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a356 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a356 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLRLRRRLLLLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLRRRLLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLRRRLLLLL.blank_if_entry
