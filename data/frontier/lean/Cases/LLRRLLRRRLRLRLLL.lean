import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLRRRLRLRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-86,452,9,11⟩,0x1fdfeff3fffffdf8f83818080,⟨[.left,.left,.right,.right,.left,.left,.right,.right,.right,.left,.right,.left,.right,.left,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 567016029
def period : Nat := 224

def a0 : Packed := ⟨(-79,452),.west,0x10202020200000000000406080402000005070a0e0a05020000080d040f0704010000010a030804020000000b070c040200000000000b06020000000000000502000000000000000200000000000000⟩
def a64 : Packed := ⟨(-83,458),.west,0x101020201010000000205040506020100000006080b0804010005070a100d06040100080e05100804020100020b040904020000000c080c040200000000000c07020000000000000603000000000000000300000000000000⟩
def a128 : Packed := ⟨(-85,462),.west,0x10101010100000001020403030300000002050507080402000000070a0f0b05020005080e151008040100091109130904020100030d050904020000000c080c040200000000000c07020000000000000603000000000000000300000000000000⟩
def a192 : Packed := ⟨(-81,458),.east,0x1010202020200000102050406080402000205070a0e0a05020000070c140f07040105080e161208040201091109130904020100030d050904020000000c080c040200000000000c07020000000000000603000000000000000300000000000000⟩
def a224 : Packed := ⟨(-81,454),.west,0x1010202020200000102050406080402000205070a0e0a05020000080d140f070401060a111a13080402010a130b170c04020100030d050b06020000000c080d050200000000000c08020000000000000603000000000000000300000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a224 32 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a224 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a224 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLRRRLRLRLLL
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRRRLRLRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRRRLRLRLLL.blank_if_entry
