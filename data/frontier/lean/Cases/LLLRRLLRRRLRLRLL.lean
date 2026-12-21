import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLLRRRLRLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨630,-248,8,9⟩,0x1f1e7cf8fefefefefc,⟨[.left,.left,.left,.right,.right,.left,.left,.right,.right,.right,.left,.right,.left,.right,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 2098481624
def period : Nat := 244

def a0 : Packed := ⟨(630,-240),.south,0x102060b0200000002060c0e000000010508000000000003080c0000000000030b02010f00000002090c090500000002020303010000000000000000000000000000000000⟩
def a64 : Packed := ⟨(636,-246),.north,0x102070d0300000002060e100000000105090100000000030a0e0000000000030e060411000000030e130e0700000004060706020000010100000101000000000000000000⟩
def a128 : Packed := ⟨(634,-246),.north,0x102070d0300000002060e100000010205090100000001050b0e000000000105100805110000010712181308000001070b0d0b040000010103030202000000000000000000⟩
def a192 : Packed := ⟨(636,-246),.south,0x102070d0300000002060e100000010205090100000001050b0e000000000307100805110001060c1419130800010811100e0b040001070906030202000101010100000000⟩
def a244 : Packed := ⟨(632,-242),.south,0x203070d030000000309101000000102060b0200000102060c0e000000010508100805110003080c1419130800030b12110f0b040002090c09050302000202030301010000⟩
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
end TurmiteLean.Highways.Frontier.LLLRRLLRRRLRLRLL
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLRRRLRLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLRRRLRLRLL.blank_if_entry
