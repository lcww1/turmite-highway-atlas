import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLLRRRLLLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨645,-1121,10,7⟩,0x180f7bffffbfeffbfc,⟨[.left,.left,.right,.right,.left,.left,.left,.right,.right,.right,.left,.left,.left,.left,.left,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 7899123138
def period : Nat := 228

def a0 : Packed := ⟨(645,-1117),.south,0x10000000000000000000204000f0f0f0f0000000204090a0a0c0a0600000105040406060500000001010202020201000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(649,-1119),.south,0x1020000000000000000010405001010101000000103080e0b0b0d0b0700010309090607070500000104030304040402000001010101010101010000000000000000000000⟩
def a128 : Packed := ⟨(649,-1117),.north,0x1020000000000000000010506001012121000000204090f0f12120d07000204090c0d0d0b0700000105040607050502000001010202010101010000000000000000000000⟩
def a192 : Packed := ⟨(651,-1121),.south,0x102000000000000000102050600101212100001040509101012120d070103080e0e0e0d0b0700010309090909060502000104030406040201010001010101020200000000⟩
def a228 : Packed := ⟨(647,-1119),.south,0x102000000000000000102050600101212100001050609101012120d070204090f0f0f0f0d07000204090a0a0c0a0602000105040406060502010001010202020201010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a228 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a228 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a228 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLLRRRLLLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLRRRLLLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLRRRLLLLLR.blank_if_entry
