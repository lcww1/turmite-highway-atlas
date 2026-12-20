import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLLLRRRLRLLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨768,-35,14,8⟩,0xfff3fffffffffefffbf00f801e00,⟨[.left,.left,.right,.left,.left,.left,.right,.right,.right,.left,.right,.left,.left,.left,.right,.left],by decide⟩,(2,2)⟩
def clock : Nat := 701522805
def period : Nat := 212

def a0 : Packed := ⟨(769,-32),.east,0x2030302000000000000000202000307060200010102000000030604010509050403030400000003070906000000000000000000000206090000000000000000000000010509000000000000000000⟩
def a64 : Packed := ⟨(779,-32),.east,0x202000000000000000000000000030503030202020101000000020301040807030305040400000003080501060a060505050500000004090a060000000000000000000105090a000000000000000000000103070a000000000000000000⟩
def a128 : Packed := ⟨(779,-34),.east,0x202000000000000000000000000030502000000000000000000020301040704030202020101000205070501060a070303050404000205080a0602070a0605050505000002070a0b0700000000000000000001050a0a000000000000000000000103070a000000000000000000⟩
def a192 : Packed := ⟨(771,-30),.east,0x203030200000000000000020200030706020001010101000003060401050905040303030201000307090602070b080303050404000206090b0702070a0605050505000105090a0b0700000000000000000103070a0a000000000000000000000103070a000000000000000000⟩
def a212 : Packed := ⟨(771,-30),.east,0x203030200000000000000020200030706020001010203030203060401050905040303040505020307090602070b080303050505000206090b0702070a0605050505000105090a0b0700000000000000000103070a0a000000000000000000000103070a000000000000000000⟩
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
end TurmiteLean.Highways.Frontier.LLRLLLRRRLRLLLRL
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRLLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRLLLRL.blank_if_entry
