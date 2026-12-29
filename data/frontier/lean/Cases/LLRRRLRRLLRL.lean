import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLRRLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨694,-933,11,10⟩,0xe03f8ff1fe3fffffffdff3fe7f8,⟨[.left,.left,.right,.right,.right,.left,.right,.right,.left,.left,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 4631180674
def period : Nat := 284

def a0 : Packed := ⟨(697,-925),.south,0x10700000000000000000001070a0a0b00000000000102070808010000000000010407060709000000000001030608070902020a000001030606070a0a08040000020606060706050300000002030303030201000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(703,-929),.north,0x10700000000000000000001080b0b0c00000000000102080b0b020000000000010407080a0a000000000001030608080b03020a000104050606080d0c08040002060806060808060300000104040404040402000000010101010101010100000000000000000000000000⟩
def a128 : Packed := ⟨(697,-931),.south,0x10308000000000000000103070c0b0b0c000000000105070b0c0b020000000001050708090a0a000000000105060709080b03020a000206060607090d0c08040002060806070a09060300000104040405050402000000010101010101010100000000000000000000000000⟩
def a192 : Packed := ⟨(703,-929),.north,0x10308000000000000000103070c0b0b0c000000000105070b0c0b0200000000010507080a0c0b00000000010506070b0a0c04030b0002060606080b0f0e0a050103060806080c0b080400010306060606050503000001040404040201010100000101010101010000000000⟩
def a256 : Packed := ⟨(697,-933),.south,0x10308000000000000000104080c0b0b0c000000000107090b0c0b020000000001070a090a0c0b00000001020708080c0a0c04030b0104070607090b0f0e0a050103060807090d0c080400010306060709080603000002060606070503020100000203030303020000000000⟩
def a284 : Packed := ⟨(699,-927),.south,0x10308000000000000000104080c0b0b0c000000000107090c0d0b020000000001070a0a0b0c0b00000001020708080d0b0c04030b0104070607090c100f0b050103060807090e0e0a050001030606070a0a0804000002060606070605030100000203030303020101000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a284 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a284 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a284 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLRRLLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLLRL.blank_if_entry
