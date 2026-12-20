import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLRLLRRLLLLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-378,-373,12,10⟩,0x2003c07e0ff0ffffffffffffff3ff,⟨[.left,.right,.left,.left,.right,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 658409365
def period : Nat := 236

def a0 : Packed := ⟨(-373,-364),.west,0x5000000000000000000000004030100000000000000000b050100000000000000000f0f07010000000000000000060b080301000000060909050203060503010000030407050202020403010000000102020101010101000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-367,-370),.east,0x6000000000000000000000005040100000000000000000b050201000000000000000f0f07020100000000000000060c0a0401000000060909050204080603010000030508080402020505020000010405070502020204020000010202020201010101010000000000000000000000000000⟩
def a128 : Packed := ⟨(-373,-370),.east,0x6000000000000000000000006060200000000000000000c0705030000000000000010110b050201000000000000070f0f0702010000070a0a0603060b0904010000050709090502030705020000020505070502020204020000010202020201010101010000000000000000000000000000⟩
def a192 : Packed := ⟨(-375,-370),.west,0x6000000000000000000000006060200000000000000000c0705030000000000000010110b050201000000000000070f0f0702010000070a0a0603060d0b040100000507090a0603050906030100020506090905020205050301010203040705020202040301000000010202010101010100⟩
def a236 : Packed := ⟨(-375,-366),.west,0x6000000000000000000000006060301000000000000000c0706050301000000000010110c0704030100000000000710110b05010000070a0a0603070f0f070100000507090a0603060b08030100020506090905020306050301010203040705020202040301000000010202010101010100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a236 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a236 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a236 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLLRLLRRLLLLRRL
#print axioms TurmiteLean.Highways.Frontier.LRLLRLLRRLLLLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLRLLRRLLLLRRL.blank_if_entry
