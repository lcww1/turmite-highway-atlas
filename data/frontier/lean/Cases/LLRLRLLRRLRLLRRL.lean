import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLLRRLRLLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-3004,2733,12,10⟩,0x6ff7ff3ff7ff7ff7ff7fffff1ee0ee,⟨[.left,.left,.right,.left,.right,.left,.left,.right,.right,.left,.right,.left,.left,.right,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 98104508178
def period : Nat := 292

def a0 : Packed := ⟨(-2993,2735),.north,0x4040403020101020200000009080806040303050200000009080807060505040200000009080809070605040200000b0a0b0a08070605030100000000000a0807060003010000000000000a06050004000000⟩
def a64 : Packed := ⟨(-3003,2735),.south,0x20202020101020200000506060504040303050200000c0b080604040405030100000c0b080706050504030100000c0b0809070605040301000c0c0c0a08070605030100000000000a0807060003010000000000000a06050004000000⟩
def a128 : Packed := ⟨(-2999,2737),.south,0x2020000000000000000000002050403020101020200000506070806040303050200000c0b080807060505030100000c0b080808060605030100000c0b0809070606050402000c0c0c0a08070606050503000000000a0807060006070300000000000a06050005030200⟩
def a192 : Packed := ⟨(-3003,2741),.north,0x2020202020201010000000002060605040403030300000507080806040404050200000c0c090807060505030100000c0b0a0b0a070605030100000c0b090c0a0706050402000c0c0c0a080a0906050503000000000a090b090006070300000000000b08060005030200⟩
def a256 : Packed := ⟨(-2997,2741),.north,0x202000000000000000000000205040303030201010202000004090807050403030502000508090807050505050402000c0c090807070606050402000c0b0a0b0a070606050301000c0b090c0a0706060503010c0c0c0a080a0906050604000000000a090b090006070300000000000b08060005030200⟩
def a292 : Packed := ⟨(-2995,2737),.north,0x202000000000000000000000205040404030201010202000004090808060403030502000508090808070605050402000c0c090808090706050402000c0b0a0b0a080706050301000c0c0b0d0a0807060503010c0c0c0d0c0c0a06050604000000000b0c0d090006070300000000000b08060005030200⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a292 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a292 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a292 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLLRRLRLLRRL
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRRLRLLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRRLRLLRRL.blank_if_entry
