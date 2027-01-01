import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLLRLLLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨2528,1413,9,12⟩,0xff7fffffeff7ffffff7f8781c06,⟨[.left,.left,.right,.right,.left,.right,.left,.left,.right,.left,.left,.left,.left,.right,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 93018512045
def period : Nat := 304

def a0 : Packed := ⟨(2529,1414),.east,0x1010100000000000001040000000000010102060000000001020405070900000103060808070a000001070d0d0b0909000001070f04020d0b00000000090506000000000000000b0205000000000000000a0600⟩
def a64 : Packed := ⟨(2529,1422),.west,0x1010000000000000001040201000000000002050600000000000203060900000000020406070a0b00000105090a09090c000001090f0d0c0a09000001081004020d0b000000000a0606000000000000000c0306000000000000000b0700⟩
def a128 : Packed := ⟨(2533,1418),.west,0x1010101000000000001040402000000010102060700000001020405070900000103060808070a0b0001070c0c0a09090c0001070e0f0d0c0a09000103091004020d0b000000000a0606000000000000000c0306000000000000000b0700⟩
def a192 : Packed := ⟨(2533,1418),.west,0x10101010000000001020404020000000102050807000000010306070a0b00000104080a09090c0b000109100f0c0a090c00010812130f0d0b0a0001030a1105040f0c000000000a0607010000000000000c0306000000000000000b0700⟩
def a256 : Packed := ⟨(2535,1418),.east,0x1010101000000000001040402010000010102060704020000010405070907000101020608070a0b000104080a0a09090c0b01040c12100c0a090c01020813140f0d0b0a0001030a1105040f0c000000000a0607010000000000000c0306000000000000000b0700⟩
def a304 : Packed := ⟨(2531,1416),.east,0x1010101000000000001040402010000010102060704020001020405070907000103060808070a0b0001070d0d0b09090c0b01070f14120d0b0a0c0103091516100f0c0a0001030b1205050f0c000000000a0607010000000000000c0306000000000000000b0700⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a304 48 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a304 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a304 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLLRLLLLRRR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLRLLLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLRLLLLRRR.blank_if_entry
