import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLRLLRLLLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨264,-54,10,9⟩,0x603f1fcffbfefffffffbfc,⟨[.left,.left,.left,.left,.right,.left,.right,.left,.left,.right,.left,.left,.left,.left,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 108498946
def period : Nat := 380

def a0 : Packed := ⟨(267,-47),.south,0x200000000000000000002090601000000000002050f0b0b0000000002040a0406060400000002090f01020d0900000002090b0b0a050202000002020303020200000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(271,-53),.south,0x2000000000000000000030b0a0400000000000207110e0e0000000002050b04060604000000020a1001020d09000000040c0e0d0a050202000106070707040200000001010202020200000000000000000000000000⟩
def a128 : Packed := ⟨(269,-49),.north,0x2000000000000000000030b0a0400000000000207110e0e0000000002050c06070705000002040a1203030f0a000002090f11100c0702020002090c0c0a060300000002020404020200000000000000000000000000⟩
def a192 : Packed := ⟨(269,-49),.south,0x204000000000000000002070d0a040000000000030b1a140e0000000002060f0d0e0905000002040a130506110a000002090f11120e0702020002090c0c0a060300000002020404020200000000000000000000000000⟩
def a256 : Packed := ⟨(271,-53),.south,0x204000000000000000002070d0a040000000000030b1a140e000000000207100d0e0905000002050b130506110a0002040a1011120e07020202080e0f0e0a060300000208080808040200000002020202020200000000⟩
def a320 : Packed := ⟨(267,-51),.south,0x204000000000000000002070d0a040000000000030b1a140e000000000207100d0e0905000002050b130608150d0002040a101113120d070402090f11100b0907040202090b0b0a050202020002020303020200000000⟩
def a380 : Packed := ⟨(269,-49),.south,0x204000000000000000204070d0a040000000002070d1a140e00000000020916110e0905000002050f1b0b09150d0002040a141616140d070402090f11120d0907040202090b0b0a050202020002020303020200000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a380 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a380 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a380 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLRLLRLLLLLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLLRLLLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLLRLLLLLL.blank_if_entry
