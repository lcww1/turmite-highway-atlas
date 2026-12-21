import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLRLLRRLLLLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-623,-902,12,10⟩,0x7803c07e07f07fffffffffffff3ff,⟨[.left,.right,.left,.left,.right,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 4597043902
def period : Nat := 220

def a0 : Packed := ⟨(-617,-893),.north,0x505020000000000000000000004020000000000000000000b05010000000000000000000e07010000000000000000000a080301000000060909050203060503010000030407050202020403010000000102020101010101000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-613,-899),.north,0x606020000000000000000000005030000000000000000000b05020100000000000000000e07020100000000000000000b0a0401000000060909050204080603010000030408080402020505020000010405070502020204020000010202020201010101010000000000000000000000000000⟩
def a128 : Packed := ⟨(-619,-899),.south,0x606030100000000000000000006060301000000000000000c07050401000000000000000f0b050201000000000000000c0e0702010000070a0a0603050a0904010000050709090502030605020000020505070502020204020000010202020201010101010000000000000000000000000000⟩
def a192 : Packed := ⟨(-619,-899),.south,0x606030100000000000000000006060301000000000000000c07050401000000000000000f0b050201000000000000000c0e0702010000070a0a0603050c0b040100000507090a0603050806030100020506090905020205050301010203040705020202040301000000010202010101010100⟩
def a220 : Packed := ⟨(-619,-895),.north,0x606030100000000000000000006060301000000000000000c07050502000000000000000f0c070402000000000000000c0f0b05010000070a0a0603050c0e070100000507090a0603050a08030100020506090905020306050301010203040705020202040301000000010202010101010100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a220 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a220 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a220 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLLRLLRRLLLLLLR
#print axioms TurmiteLean.Highways.Frontier.LRLLRLLRRLLLLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLRLLRRLLLLLLR.blank_if_entry
