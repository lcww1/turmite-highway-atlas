import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLLRLLLLLRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-995,70,9,9⟩,0xfc7f3fdfefffffffffff,⟨[.left,.left,.left,.left,.left,.left,.right,.left,.left,.left,.left,.left,.right,.left,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 5782360780
def period : Nat := 588

def a0 : Packed := ⟨(-990,78),.south,0xb06060f07000000000f080f010700000000080c000609020000000303020209020000000d0d0d0c060000000d0c07070d06000000070601010606000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-992,72),.north,0xb060c1507000000000f0814070800000000080c040b0a02000000030306070a020000000d0d0d0c070100000d0c07070d0701000007060101060a040000000000000004040000000000000000000000⟩
def a128 : Packed := ⟨(-990,74),.north,0xb060c1507000000000f0814070800000000080c040b0a02000000030306070a020000000e0e0d0c070100000e0d0d0d0d070100000807070c0c0d060000000101060606060000000000000000000000⟩
def a192 : Packed := ⟨(-990,76),.south,0xc080d150700000000100d18080900000000090f060d0e0400000004070a0b0f040000000e12120f090100000e0d0d0d0d070100000807070c0c0d060000000101060606060000000000000000000000⟩
def a256 : Packed := ⟨(-994,76),.south,0xc080d150700000000100d18080901010000090f080f110700000004070b1016090200000e121212120902000e0d0d0d0d0c0600000807070c0c0d060000000101060606060000000000000000000000⟩
def a320 : Packed := ⟨(-994,70),.south,0xc080d150700000000100d18080906060000090f080f110d06000004070b141b0a0200000e121216170a02000e0d0d0d0d0c0701000807070c0c0d0701000001010606060b0500000000000000040400⟩
def a384 : Packed := ⟨(-988,70),.south,0xc080d150700000000100d18080906060000090f080f110d06000004070b141b0a0200000e121216170a02000e0d0d0d0d0c070100080c0c0c0c0d07010002090c0c07070d0600020206060101060600⟩
def a448 : Packed := ⟨(-994,74),.south,0xc080d150700000000100d18080906060000090f080f110d06000004070b141b0c0400000e1212161a0e030012110e0e0e0f0901000d120d0d0d0d070100070f0d0c07070d0600060707060101060600⟩
def a512 : Packed := ⟨(-992,74),.north,0xc080d150700000000100d18080906060000090f0b12120e06000004090f181f0e0400000e14181c1f12040012110e1313120c01000d120d0d0d0d070100070f0d0c07070d0600060707060101060600⟩
def a576 : Packed := ⟨(-992,76),.south,0xc080d150a03000000100d18090e0a060000090f0b13130f07000004090f181f110700000e14181c2016090212110e1313121209020d120d0d0d0d0c0600070f0d0c07070d0600060707060101060600⟩
def a588 : Packed := ⟨(-992,76),.south,0xc080d150a03000000100d180c110a060000090f0b16160f07000004090f181f110700000e14181c2016090212110e1313121209020d120d0d0d0d0c0600070f0d0c07070d0600060707060101060600⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a448 64 := Zone.leg (by decide +kernel)
theorem part448 : band.Leg a448 a512 64 := Zone.leg (by decide +kernel)
theorem part512 : band.Leg a512 a576 64 := Zone.leg (by decide +kernel)
theorem part576 : band.Leg a576 a588 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a588 period :=
  (Zone.Leg.append (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256))) (Zone.Leg.append (Zone.Leg.append part320 part384) (Zone.Leg.append part448 (Zone.Leg.append part512 part576))))
theorem closes : band.checked a0 a588 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLLRLLLLLRLLL
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRLLLLLRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRLLLLLRLLL.blank_if_entry
