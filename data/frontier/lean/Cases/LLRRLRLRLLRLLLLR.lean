import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLRLLRLLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨315,192,14,11⟩,0x3ffcfff3ffefffffffffe81f803e007800e0018,⟨[.left,.left,.right,.right,.left,.right,.left,.right,.left,.left,.right,.left,.left,.left,.left,.right],by decide⟩,(1,1)⟩
def clock : Nat := 139750935
def period : Nat := 178

def a0 : Packed := ⟨(316,197),.east,0x10101010101020201000000000102040404040507070502000001020506070706080b0d0a05020001040608090908070b0e0e0c0700010406080a0a0a08090d0000000000000000080a0a0a090d000000000000000000080a0a0a0c00000000000000000000080a0a0e0000000000000000000000080a0e000000000000000000000000080c000000⟩
def a64 : Packed := ⟨(326,197),.east,0x101020303020202020201000000010405070705060708080502000002050809090807090c0e0b0603000205080a0a0a08070b0e0f0e0800010407080a0a0a08090d0001000000000000080a0a0a090d000000000000000000080a0a0a0c00000000000000000000080a0a0e0000000000000000000000080a0e000000000000000000000000080c000000⟩
def a128 : Packed := ⟨(320,201),.west,0x10101010101020201010000000102040404040506070502000001020506070706080a0c0a05020001040608090908070a0d0e0b0603010406080a0a0a08070b0e0f0e0801020507080a0a0a08090d0001000000000000080a0a0a090d000000000000000000080a0a0a0c00000000000000000000080a0a0e0000000000000000000000080a0e000000000000000000000000080c000000⟩
def a178 : Packed := ⟨(317,198),.east,0x10101010101020201010000000102040404040507070502000001020506070706080b0d0a05020001040608090908070b0e0e0c0703010406080a0a0a08090d0f100f0801020507080a0a0a090d100001000000000000080a0a0a0c10000000000000000000080a0a0e1000000000000000000000080a0e120000000000000000000000080c10000000000000000000000000090d000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a178 50 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a178 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a178 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLRLLRLLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLLRLLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLLRLLLLR.blank_if_entry
