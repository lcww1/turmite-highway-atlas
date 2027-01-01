import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLLLRLLRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1373,2435,12,10⟩,0xff1ff3ff7fffff7ff1ff1ff1fe0c0,⟨[.left,.left,.left,.right,.right,.left,.left,.left,.right,.left,.left,.right,.left,.left,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 89230042560
def period : Nat := 372

def a0 : Packed := ⟨(-1362,2440),.north,0x10101010000000000000001020606020100000000000203080b0b0802010000000404090d00020c060100000000000f0107020c07020000000000070b040d0b0702000000000000070f0c0a0601000000000000010d000000000000⟩
def a64 : Packed := ⟨(-1370,2440),.north,0x10102020101000000000002030708060501000001010304090c0f0f07030000000505090d0106110a0300000000000f0108030d08020000000000070b040d0b0702000000000000070f0c0a0601000000000000010d000000000000⟩
def a128 : Packed := ⟨(-1372,2436),.south,0x10101010000000000000001020606020100000000000203080b0b0802010001010304090d10120c060100000505090d0107120c0702000000000f0108030d0a060200000000070b040d0b0804010000000000070f0c0a0601000000000000010d000000000000⟩
def a192 : Packed := ⟨(-1368,2442),.north,0x10101010000000000000002030606020100000001010304090c0b0802010001020505090d10120c0601000005060c0f0107120c07020000000013070b040d0a0602000000000a10070f0c09050100000000020a110d0b0702010000000000030f000000000000⟩
def a256 : Packed := ⟨(-1372,2440),.north,0x10102020101000000000002030708060502010001010304090c0f0f08050101020505090d1116110a04010005060c0f0108130d08030100000013070b040d0a0602000000000a10070f0c09050100000000020a110d0b0702010000000000030f000000000000⟩
def a320 : Packed := ⟨(-1370,2438),.north,0x10101010000000000000001020606020100000000000203080b0b0802010001010304090d10120c060101020505090d1117120c07020005060c0f0108130d0b070200000013070b040d0a0906010000000a10070f0c0a060201000000020a110d0b0702010000000000030f000000000000⟩
def a372 : Packed := ⟨(-1364,2442),.north,0x10101010000000000000001020606020100000000000203080b0b0802010001020404090d10120c0601010205060c0f1117120c07020005060c13070b140d0b0702000000130a10070f0c0a06010000000a120a110d0b070201000000020a130f0b0702010000000000030f000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a372 52 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a372 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a372 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLLLRLLRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLLRLLRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLLRLLRLLLR.blank_if_entry
