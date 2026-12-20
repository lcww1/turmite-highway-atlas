import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLLLRRRLRLRRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨630,-71,14,9⟩,0x3ffcfff3ffffffffc6fe03f00f001c00,⟨[.left,.left,.right,.left,.left,.left,.right,.right,.right,.left,.right,.left,.right,.right,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 628650307
def period : Nat := 212

def a0 : Packed := ⟨(640,-71),.east,0x2020000000000000000000000000305030302020201010000000203010408070000000404000000030705010600000000000000000003080a06000000000000000000000207000000000000000000000000010500000000000000000000⟩
def a64 : Packed := ⟨(640,-65),.east,0x101000000000000000000000000010402000000000000000000020200040704030202020101000205060401060a070000000404000205070906020700000000000000000206090b07000000000000000000010509000000000000000000000001030700000000000000000000⟩
def a128 : Packed := ⟨(638,-65),.west,0x203030200000000000000020200030705020000000000000003060401050804030202020101000307090602070a070000000404000206090b070207000000000000000105090a0b0700000000000000000103070a000000000000000000000001030700000000000000000000⟩
def a192 : Packed := ⟨(640,-65),.east,0x203030202020101000000020200030807030305040403030203060401060a06050505050505020307090602070b080000000505000206090b070207000000000000000105090a0b0700000000000000000103070a000000000000000000000001030700000000000000000000⟩
def a212 : Packed := ⟨(642,-69),.east,0x202000000000000000000000000030503030202020101000000020301040807030305040403030203070501060a060505050505050203080a0602070b0800000005050002070a0b0702070000000000000001050a0a0b0700000000000000000103070a000000000000000000000001030700000000000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a212 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a212 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a212 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLLLRRRLRLRRRR
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRLRRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRLRRRR.blank_if_entry
