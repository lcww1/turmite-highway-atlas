import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRRRLRRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨407,102,10,7⟩,0x3fcff3fefffff7e1e0,⟨[.left,.left,.left,.right,.left,.left,.right,.right,.right,.left,.right,.right,.left,.left,.left,.right],by decide⟩,(2,2)⟩
def clock : Nat := 161100094
def period : Nat := 196

def a0 : Packed := ⟨(407,105),.south,0x30301010303030000000307040409090602000003080906090d0b060000030607080700000000000002050000000000⟩
def a64 : Packed := ⟨(415,103),.north,0x202000000000003030308080404000000030706090d0c0a040000030809080b0f0e0700010507080a0800000000020203060000000000⟩
def a128 : Packed := ⟨(411,107),.north,0x202000000000003030307070300000000030706080c0b0604000001040706090f0e0a040001040809080b0f0e0700030707080a0800000000030303060000000000⟩
def a192 : Packed := ⟨(409,107),.south,0x30301010303020200000307040409090501000003080906090d0b06040003060708070a0f0e0a040002050a0b080b0f0e0700030708090a0800000000030303060000000000⟩
def a196 : Packed := ⟨(409,107),.south,0x30301010303030300000307040409090602000003080906090d0b06040003060708070a0f0e0a040002050a0b080b0f0e0700030708090a0800000000030303060000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a196 4 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a196 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a196 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLRRRLRRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRRRLRRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRRRLRRLLLR.blank_if_entry
