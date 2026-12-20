import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRRLLRLRRLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨6,317,12,11⟩,0xffcffeffffffffeffcffcffc7803c01e0,⟨[.left,.left,.left,.right,.right,.right,.left,.left,.right,.left,.right,.right,.left,.left,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 278285198
def period : Nat := 312

def a0 : Packed := ⟨(11,317),.north,0x1010202000000000000000001050706030100000101010101050b0906000000010506040404070c0000000001060a070608060900000000010407090a0a0b09000000000002050000000000000000000000030a0000000000000000000002090a0000000000⟩
def a64 : Packed := ⟨(11,323),.north,0x1010202000000010101010001050706030100010505030201050b0906000001050908060504070c0000000103080d09060806090000000002070a0a0a0a0b09000000000105070000000000000000000102050b00000000000000000001030a0b0000000000⟩
def a128 : Packed := ⟨(11,321),.north,0x101010100000000000000000105050302010100010101010105090807050200010505030303060d0c07000001050908070705090e0000000103080d0b080a090a0000000002070a0b0b0b0d0a000000000105070000000000000000000102050b00000000000000000001030a0b0000000000⟩
def a192 : Packed := ⟨(13,325),.north,0x303010100000001010101000408050302010101050503030306090807050201050906040504060d0c07000103060909080806090e0000000204090e0c0a0b090a0000000003080a0c0c0b0d0a000000000105070000000000000000000102050b00000000000000000001030a0b0000000000⟩
def a256 : Packed := ⟨(11,321),.south,0x1010202000000000000000001050706030101000101010101050b0906060402010505030303070c0c0a07030105090604050409100c07000103060909080907090e0000000204090e0c0a0b090a0000000003080a0c0c0b0d0a000000000105070000000000000000000102050b00000000000000000001030a0b0000000000⟩
def a312 : Packed := ⟨(13,319),.north,0x1010202000000000000000001050706030101000101010101050b0906060402010506040404070c0c0a070301060a0706080609100c0700010407090a0a0b090a0e00000002050a0f0d0b0d0a0a00000000030a0d0d0c0b0d0a0000000002090a0000000000000000000205080c00000000000000000001040b0b0000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a312 56 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a312 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a312 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRRLLRLRRLLLL
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLLRLRRLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLLRLRRLLLL.blank_if_entry
