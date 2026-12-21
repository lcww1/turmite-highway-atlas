import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLRLLLRRLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-243,620,7,8⟩,0x3e7ffbf7efdf3e,⟨[.left,.left,.left,.right,.left,.right,.left,.left,.left,.right,.right,.left,.left,.right,.right,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 1258313714
def period : Nat := 216

def a0 : Packed := ⟨(-237,625),.north,0x10100000000000005040403000000090f0d0400000003070e040000000a0f0603000000030701000000⟩
def a64 : Packed := ⟨(-241,623),.south,0x202000002020000060609090200000a121308000000040911060000000a120a06020000030903020200⟩
def a128 : Packed := ⟨(-241,625),.north,0x101000002020204050300000608100f0300000b15190d010000070e13070100000d150a06020000040a03020200⟩
def a192 : Packed := ⟨(-243,623),.south,0x3030303020203080d0b0300060a13150b03000b161a0e040200070e13070100000d150a06020000040a03020200⟩
def a216 : Packed := ⟨(-239,627),.north,0x10100000000000205040403020203090f0d0400060a13170e04000b161a0f060300070e13070100000d150a06020000040a03020200⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a216 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a216 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a216 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLRLLLRRLLRRR
#print axioms TurmiteLean.Highways.Frontier.LLLRLRLLLRRLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLRLLLRRLLRRR.blank_if_entry
