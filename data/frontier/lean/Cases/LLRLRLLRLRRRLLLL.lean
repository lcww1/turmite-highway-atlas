import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLLRLRRRLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-393,-419,12,10⟩,0x3c07e3ff3ff3ff7ffffffffffffff,⟨[.left,.left,.right,.left,.right,.left,.left,.right,.left,.right,.right,.right,.left,.left,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 449776583
def period : Nat := 244

def a0 : Packed := ⟨(-384,-413),.west,0xf0d05010000000000000005090b06010000000005050504050504020000000004040405040404020000000005040404050403010000000505040404040503010000050404040303040405020000030202020101020202020000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-392,-417),.west,0x100e060200000000000000060a0f0d05010000000606060505090b060100000005050505040505040200000005040404050404040200000505040404040504030100050404040303040405030100030202020101020202030000000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-390,-413),.east,0x100e060200000000000000060a100e050100000006060605060a0c080301000005060606050505060401000006050505050404040200000607050404040504030100060505050404040405030100040303030304040303050200000101010102020101020200000000000000000000000000⟩
def a192 : Packed := ⟨(-388,-419),.east,0x100e060200000000000000060a100e060200000006060605060a0f0d05010000050606060505090b0601000006050505050405050402000607050404040504040402060505050404040405040301040303030304040404050301000101010102020304040502000000000000000102020202⟩
def a244 : Packed := ⟨(-386,-415),.west,0x100e060200000000000000060a100e060200000006060605060a0f0d05010000050606060505090b0601000006050505050405050402000607060404040504040402060506070504040405040301050605050504040404050301030705040404030304040502020303020202010102020202⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a244 52 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a244 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a244 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLLRLRRRLLLL
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLRRRLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLRRRLLLL.blank_if_entry
