import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLLLRLRLRLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨621,-244,9,8⟩,0x3f3fbfdffffffbf9f8,⟨[.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.right,.left,.left,.right,.right],by decide⟩,(1,-1)⟩
def clock : Nat := 1640375291
def period : Nat := 198

def a0 : Packed := ⟨(622,-237),.east,0x20a04020f0000000007020c0701000000050d0902090000000207000b070c050200020b04010a04000000020b0d0804000000000202030300000000000000000000000000⟩
def a64 : Packed := ⟨(626,-239),.east,0x20b050412000000000703100d04000000050d0a050f0300000207030f080f0a0400020b07040b05020200020b0d0804000000000202030300000000000000000000000000⟩
def a128 : Packed := ⟨(626,-241),.west,0x2040b050412000000020a04100d0400000007120c050f030000050d0912080f0a040005100a060b05020200050f0e0804000000000505030300000000000000000000000000⟩
def a192 : Packed := ⟨(624,-239),.east,0x2040b050412000000020a04110e0400000007120c0611030000050d091209100a040207100b070c050202020b14110a04000000020b0d080400000000020203030000000000⟩
def a198 : Packed := ⟨(623,-238),.east,0x2040b050513000000020a04120f0500000007120c0711030000050d091209100a040207100b070c050202020b14110a04000000020b0d080400000000020203030000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a198 6 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a198 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a198 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLLLRLRLRLLRR
#print axioms TurmiteLean.Highways.Frontier.LLLLLLLRLRLRLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLLLRLRLRLLRR.blank_if_entry
