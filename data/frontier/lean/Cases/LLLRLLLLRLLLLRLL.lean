import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLLLRLLLLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨151,-3169,10,8⟩,0x3f1fe7fdfffffff7fcff,⟨[.left,.left,.left,.right,.left,.left,.left,.left,.right,.left,.left,.left,.left,.right,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 47162693108
def period : Nat := 348

def a0 : Packed := ⟨(158,-3162),.south,0x8000b09060200000000030d060806020000000c0c090403030000000009060804000000000006060303030000000000020200000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(156,-3166),.south,0x9010c0a07030000000003120b0909050100000c0c0e0b06080501000009060908030303000006060303030000000000020200000000000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(158,-3162),.north,0x9010c0a07030000000104120b0909050100000d0e0f0b0608050100000c0a0a090403030000070b0906080400000000030606030303000000000002020000000000000000000000000000000000⟩
def a192 : Packed := ⟨(152,-3164),.north,0xd060e0b0703000000010719100b0a050100000d0e11100909060201000c0a0a0b0603070501070b0906080400030300030606030303000000000002020000000000000000000000000000000000⟩
def a256 : Packed := ⟨(158,-3166),.north,0xd060e0b0703000000010719100b0a070300000d0e11120b09090602000c0a0a0e0b06080602070b0a07090904030300030608050408040000000002020101030300000000000000000000000000⟩
def a320 : Packed := ⟨(156,-3164),.north,0xd060e0b070300000001071b120b0a070300000d1115140c09090602000c0d10120c06080602070b0c0c0c090403030003070b090608040000000003060603030300000000000202000000000000⟩
def a348 : Packed := ⟨(156,-3164),.south,0xd060f0c070300000001071d160f0c070300000d111718100b090602000c0d10130d06080602070b0c0c0c090403030003070b090608040000000003060603030300000000000202000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a348 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a348 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a348 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLLLRLLLLRLL
#print axioms TurmiteLean.Highways.Frontier.LLLRLLLLRLLLLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLLLRLLLLRLL.blank_if_entry
