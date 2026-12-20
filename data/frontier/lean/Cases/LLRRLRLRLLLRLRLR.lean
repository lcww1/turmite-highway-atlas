import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLRLLLRLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨251,302,11,12⟩,0xff1ff3ff7feffdff9ff9ff03e01c01803,⟨[.left,.left,.right,.right,.left,.right,.left,.right,.left,.left,.left,.right,.left,.right,.left,.right],by decide⟩,(3,3)⟩
def clock : Nat := 206382373
def period : Nat := 314

def a0 : Packed := ⟨(251,302),.east,0x101010101000000000001020404040400000000010205060707060000000001040608090a0907000000010406080a0b0e0b00000000000007080b0d000000000000000000090c0e0000000000000000000a0d000000000000000000070a⟩
def a64 : Packed := ⟨(257,306),.east,0x101020303020100000000010405070705040000000002050809090706000000000205080a0a0c0a07000000010407080b0d0f0b00000000000007090c0d0000000000000000000a0e0f0000000000000000000d10000000000000000000080c⟩
def a128 : Packed := ⟨(257,308),.east,0x1010101010100000000010205050404020000000102050809070605000000010406090a0c0a07000000010406080b0d0f0c08000001020507090c0e110c000000000000070a0d0d0000000000000000000a0e0f0000000000000000000d10000000000000000000080c⟩
def a192 : Packed := ⟨(253,310),.west,0x10101010101000000000102040404040201000001020506070706040200000104060809090706050000010406080a0a0c0a07000001020507080b0d0f0c08000001020507090c0e110c000000000000070a0d0d0000000000000000000a0e0f0000000000000000000d10000000000000000000080c⟩
def a256 : Packed := ⟨(259,312),.west,0x10002030302010100000001030407070504020100000205070809070605020000020507090a0c0a07050000010406080b0d0f0c08000001020507090c0e120e080000010205070a0d0f120c000000000000070a0d0d0000000000000000000a0e0f0000000000000000000d10000000000000000000080c⟩
def a314 : Packed := ⟨(254,305),.east,0x101010101010000000001020404040402010000010205060707060502010001040608090a0907050200010406080a0b0e0b07050001020507080b0d100d08000001020507090c0e130f080000010205070a0d0f130d000000000000070a0e0e0100000000000000000b0f0f0000000000000000000d10000000000000000000080c⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a314 58 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a314 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a314 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLRLLLRLRLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLLLRLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLLLRLRLR.blank_if_entry
