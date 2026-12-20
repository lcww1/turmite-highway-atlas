import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLLRLLRRLLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-199,187,11,8⟩,0x1fe7fcff9ff7fdff07c0f0,⟨[.left,.left,.left,.left,.left,.left,.right,.left,.left,.right,.right,.left,.left,.left,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 112318886
def period : Nat := 424

def a0 : Packed := ⟨(-189,189),.north,0x204040303030300000000090b0c0b0b0a0300000002020203010f0a0300000d060a0a04000b060300000000000b040c07030000000000000b030a0300000000⟩
def a64 : Packed := ⟨(-195,187),.south,0x204040303030300000000090b0f0e0b0a030000000303060a040f0a0300000e070b0e0b040b060300000000000e0b1108030000000000000e070b0300000000⟩
def a128 : Packed := ⟨(-197,191),.north,0x303030300000002040403060a0a03000000090b0f0e0c0e090300000303060a04100b0603000e070b0e0b040c070300000000000e0b130a030000000000000e070d0500000000⟩
def a192 : Packed := ⟨(-193,191),.south,0x303030304040303000000050a0b0b0c0c0a03000000090e1213110f0a0300000303060a04100b0603000e070b0e0b040c070300000000000e0b130a030000000000000e070d0500000000⟩
def a256 : Packed := ⟨(-195,191),.south,0x404030304040303000000070f0e0c0d0c0a030000000a131a17110f0a0300000303070e0a130b0603000e070b0e0e0a0f070300000000000e0e160a030000000000000e070d0500000000⟩
def a320 : Packed := ⟨(-195,193),.north,0x202000000000404030306090906000000070f0e0e12100e060000000a131a1a14100b0300000303070e0b140c0703000e070b0e0e0b130a0300000000000e0e170d050000000000000e070d0500000000⟩
def a384 : Packed := ⟨(-195,193),.south,0x4040303030300000404060a0b0b0b0a030000070f111113110f0a0300000a131a1a14100b0603000303070e0b140c0703000e070b0e0e0b130a0300000000000e0e170d050000000000000e070d0500000000⟩
def a424 : Packed := ⟨(-191,191),.north,0x20204040303030300000609090b0c0b0b0a0300000a12121213110f0a0300000d161a1a14100b06030003060b0f0b140c0703000e070b0f0f0b130a0300000000000e0e170d050000000000000e070d0500000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a424 40 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a424 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append (Zone.Leg.append part192 part256) (Zone.Leg.append part320 part384)))
theorem closes : band.checked a0 a424 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLLRLLRRLLLLL
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRLLRRLLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRLLRRLLLLL.blank_if_entry
