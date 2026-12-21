import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRLLRRRLRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨593,433,9,10⟩,0x3e1f8fc7fbfdfffe3f0f830,⟨[.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.right,.left,.right,.right,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 2652423270
def period : Nat := 336

def a0 : Packed := ⟨(593,437),.north,0x40402000000000002060d0d060200000002070f07000500000002070f070a030a000002060c0309000000000004090009000000000001070d040000000000010200000000⟩
def a64 : Packed := ⟨(599,437),.north,0x10101010000000000010808030000000000040c110e0904000000040c13080308000000030b12070a040b000004080c0309000000000004090009000000000001070d040000000000010200000000⟩
def a128 : Packed := ⟨(599,437),.north,0x10101010000000000010808030000000000040c120f0904000000040c140a0509000000040d150b0d050b0001060b11070a0000000102060d040a0000000001030a10050000000000020300000000⟩
def a192 : Packed := ⟨(599,441),.north,0x40402020000000002070e0c050000000002071017120a04000001050d170d0609000001050d170d0d050b0001060b12080a0000000102060d040a0000000001030a10050000000000020300000000⟩
def a256 : Packed := ⟨(599,441),.south,0x20201010000000001030908030200000001060d110c0500000001060d1317120a040001030810180d0609000002060e180d0d050b0001070c12080a0000000102060d040a0000000001030a10050000000000020300000000⟩
def a320 : Packed := ⟨(597,437),.north,0x40402020000000002060d0d060200000002070f160f0500000002070f1618120a040002060c12180d0609000004090f180d0d050b0001070d14090a0000000102060e050a0000000001030a10050000000000020300000000⟩
def a336 : Packed := ⟨(595,439),.north,0x40402020000000002060d0d060200000002070f17100500000002070f171a130a040002060c13190e080a0000040910190d0e060b0001070d14090a0000000102060e050a0000000001030a10050000000000020300000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a336 16 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a336 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a336 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRRLLRRRLRRLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRRLLRRRLRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRLLRRRLRRLL.blank_if_entry
