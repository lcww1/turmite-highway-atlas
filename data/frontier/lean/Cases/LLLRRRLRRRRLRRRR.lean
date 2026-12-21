import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRRLRRRRLRRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-631,864,9,9⟩,0x3f3f9fdffffff9fc7e06,⟨[.left,.left,.left,.right,.right,.right,.left,.right,.right,.right,.right,.left,.right,.right,.right,.right],by decide⟩,(-1,1)⟩
def clock : Nat := 3016741609
def period : Nat := 138

def a0 : Packed := ⟨(-625,866),.west,0x202030300000000000406080300000000070a0a0602030300090f0e07030608030004020803070a0602000000070b0c08040200000000020b06030000000000000000010000⟩
def a64 : Packed := ⟨(-625,870),.east,0x10101010000000002030505010000000005090a0501010100080d0d07030505010b13100703070a050106050903070c0803010000080b0c09050200000000020b06030000000000000000010000⟩
def a128 : Packed := ⟨(-627,866),.east,0x202030300000000030406080300000000070a0a0602030300080e0e07030608030b13100703070a0602060509060a0c0804020000080f110b060300000000030d08050100000000000000020100⟩
def a138 : Packed := ⟨(-626,867),.west,0x202030300000000030406080300000000070a0a0602030300090f0e07030608030b14120803070a060206050a070b0c0804020000080f120b060300000000030d08050100000000000000020100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a138 10 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a138 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a138 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRRLRRRRLRRRR
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRRRRLRRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRRRRLRRRR.blank_if_entry
