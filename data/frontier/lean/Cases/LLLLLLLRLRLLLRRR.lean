import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLLLRLRLLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨708,461,11,9⟩,0xfc3fefffffffeff9fe3f87e0,⟨[.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.right,.right,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 3305615208
def period : Nat := 372

def a0 : Packed := ⟨(708,468),.south,0x20a0f0f02000000000000060c090a0e0f0a00000004090604080c070200000206000e060b0700000000020d080009060000000000020d0d060400000000000002020202000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(716,464),.north,0x20a101103000000000000060c0d1111100b000000040907090d0e0a04000002060110080c0702020000020d09020b070000000000020e0e080600000000000003030303000000000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(716,464),.north,0x20a101103000000000000060c0d1111100b000000040907090d0e0a04000003070514080c0702020000030f0e060b07000000000007141009060000000000020a0a0604000000000000020202020000000000000000000000000000000000⟩
def a192 : Packed := ⟨(710,466),.north,0x2040b1111030000000000020a0f0f1212110b000000050b090a0e100b04000004080514080c090402000206100e060b0702020000020d181009060000000000020d0d0604000000000000020202020000000000000000000000000000000000⟩
def a256 : Packed := ⟨(714,464),.south,0x2040b1111030000000000020a10111312110b000000050b0d1111100b040000040806190d0e0a04020003071211080c0702020000030f1a120b070000000000030f0e0806000000000000030303030000000000000000000000000000000000⟩
def a320 : Packed := ⟨(716,462),.south,0x2040b1111030000000000020a10111312110b000000050b0d1111100b040000040806190d0e0a04020003071514080c0702020002050f1e160b0700000000020a151009060000000000020a0a06040000000000000202020200000000000000⟩
def a372 : Packed := ⟨(710,466),.south,0x2040b1111030000000002040b11111312110b0000020a0f0f1212110b040000060c091a0e0f0a04020004091614080c070202000206101e160b0700000000020d181009060000000000020d0d06040000000000000202020200000000000000⟩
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
end TurmiteLean.Highways.Frontier.LLLLLLLRLRLLLRRR
#print axioms TurmiteLean.Highways.Frontier.LLLLLLLRLRLLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLLLRLRLLLRRR.blank_if_entry
