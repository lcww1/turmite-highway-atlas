import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLRLLRRRLRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨844,393,11,10⟩,0x3fe7ffffffffffffe7e07c078060,⟨[.left,.left,.left,.right,.left,.right,.left,.left,.right,.right,.right,.left,.right,.left,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 1595412100
def period : Nat := 392

def a0 : Packed := ⟨(848,394),.north,0x2020202020202020000000206060605050504040000020608090a08070a0f00000202050d0d0d0e010000000000040a0f000000000000000003050d000000000000000002070c000000000000000002070000000000⟩
def a64 : Packed := ⟨(846,400),.north,0x202020203030202000000020707070606060404000002070a0a0a08070a0f00000203060f0f0d0e010000000001060d110000000000000001080d110000000000000001060f11000000000000000003080000000000⟩
def a128 : Packed := ⟨(850,400),.north,0x20201010000000000000206070505040403000000020a0b090a0a080504000002080b0b0f0d080a0f000002030710110f0e010000000001060d110000000000000001080d110000000000000001060f11000000000000000003080000000000⟩
def a192 : Packed := ⟨(844,400),.south,0x20202020101030300000206080606070a09020000020a0b090a0f100905000002080b0b0f100d0d10000002030710110f10030000000001060d110000000000000001080d110000000000000001060f11000000000000000003080000000000⟩
def a256 : Packed := ⟨(852,400),.south,0x1010303020202020303000104080a0706090c0b040000050d0c0b0c10110d080000040a0c0e11100d0f12000003040912110f10030000000002070d110000000000000001080d110000000000000001060f11000000000000000003080000000000⟩
def a320 : Packed := ⟨(846,400),.north,0x2020202020202020000000206060605050504030303020608090a0807090d0c040202050d0c0b0c10120e080000040a0c0e11100d0f12000003040912110f10030000000002070d110000000000000001080d110000000000000001060f11000000000000000003080000000000⟩
def a384 : Packed := ⟨(850,394),.south,0x2020202020202020000000206060605050504040403020608090a08070a0f0d040202050d0d0d0e11120e080000040a0f1313100d0f12000003050d17130f100300000002070b101300000000000002060c0e110000000000000002070f11000000000000000003080000000000⟩
def a392 : Packed := ⟨(850,396),.north,0x2020202020202020000000206060605050504040403020608090a08070a0f0d040202050d0d0d0e11120e080000040a0f1313100d0f12000003050d17130f100300000002070c111300000000000002070e0f110000000000000003080f11000000000000000003080000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a392 8 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a392 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append (Zone.Leg.append part192 part256) (Zone.Leg.append part320 part384)))
theorem closes : band.checked a0 a392 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLRLLRRRLRLLL
#print axioms TurmiteLean.Highways.Frontier.LLLRLRLLRRRLRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLRLLRRRLRLLL.blank_if_entry
