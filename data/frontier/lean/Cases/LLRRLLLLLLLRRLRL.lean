import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLLLLLLRRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-480,1005,7,7⟩,0xfffbf7efc786,⟨[.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 9876189716
def period : Nat := 232

def a0 : Packed := ⟨(-474,1010),.north,0x3020202000000060c0d0200000002070b0200000000000402000000000000010000⟩
def a64 : Packed := ⟨(-478,1008),.south,0x101020201010000090805060100000b130f04020000020a0e0402000000000605010000000000020100⟩
def a128 : Packed := ⟨(-478,1010),.south,0x10101010000010204030202000009090c0d0200000c15170b020000030c130802000000000a09010000000000020100⟩
def a192 : Packed := ⟨(-478,1010),.north,0x101020201010102060504050100090c110f0402000d181d0f040200040e160c05010000000b0a020100000000020100⟩
def a232 : Packed := ⟨(-476,1012),.north,0x10203020202010206060c0d0200090c12170b02000d181e10040200040e160c05010000000b0a020100000000020100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a232 40 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a232 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a232 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLLLLLLRRLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLLLLLRRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLLLLLRRLRL.blank_if_entry
