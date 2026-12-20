import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRRLRLLLLLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨294,150,9,8⟩,0xfffffffffffbfc0c02,⟨[.left,.left,.right,.right,.right,.right,.left,.right,.left,.left,.left,.left,.left,.right,.left,.left],by decide⟩,(0,2)⟩
def clock : Nat := 165567245
def period : Nat := 188

def a0 : Packed := ⟨(295,150),.east,0x10102020000000001040706040200000001060a0a080502000000080e0e0e0a040200000000000000080500000000000000000600⟩
def a64 : Packed := ⟨(301,156),.east,0x10103020101000000010405060704010000020709090a0601000002070b0b0a0702000000080e0e0e0b050200000000000000090600000000000000000700⟩
def a128 : Packed := ⟨(295,152),.west,0x10101010000000001020404020100000001040607070401000002080d0c0b07020100020a10110e08040201000a1011110b0704010000000000000a0700000000000000000700⟩
def a188 : Packed := ⟨(295,152),.east,0x10102020000000001040706040200000001060a0a080502000002080e0e0e0a040200020a1011110d080502000a1011110d0a06020000000000000a0700000000000000000700⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a188 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a188 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a188 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRRLRLLLLLRLL
#print axioms TurmiteLean.Highways.Frontier.LLRRRRLRLLLLLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRRLRLLLLLRLL.blank_if_entry
