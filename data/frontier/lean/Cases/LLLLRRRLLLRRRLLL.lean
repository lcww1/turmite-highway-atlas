import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRRLLLRRRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-416,-277,11,7⟩,0xffffffffffeff87e078,⟨[.left,.left,.left,.left,.right,.right,.right,.left,.left,.left,.right,.right,.right,.left,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 612759719
def period : Nat := 260

def a0 : Packed := ⟨(-406,-273),.west,0x20204040101010100000505070905030606010000000c0c0704070b06010000000000070b0f090301000000000000030f0702000000⟩
def a64 : Packed := ⟨(-414,-273),.west,0x20204040000000000010405070905020201000006080b0c07040707010000000d0f0a06080b06010000000000080d1009030100000000000004100702000000⟩
def a128 : Packed := ⟨(-410,-275),.east,0x20204040101010100010405070905030606010006080b0c0704070c070100000d0f0a060b0f0b050100000000080d130f080300000000000004100904000000⟩
def a192 : Packed := ⟨(-412,-271),.west,0x20203020000000001010405070803010101000206080b0c07040606010006090d0f0a06080c070100000d100b080d100b050100000000090e1410080300000000000004100904000000⟩
def a256 : Packed := ⟨(-408,-273),.east,0x20204040101010101010405070905030606010206080c0c0704070b060106090d100b070b0f090301000d100b090e130f070200000000090e1410090400000000000004100904000000⟩
def a260 : Packed := ⟨(-408,-271),.west,0x100020204040101010101020505070905030606010206090c0c0704070b060106090d100b070b0f090301000d100b090e130f070200000000090e1410090400000000000004100904000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a260 4 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a260 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a260 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRRRLLLRRRLLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRLLLRRRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRLLLRRRLLL.blank_if_entry
