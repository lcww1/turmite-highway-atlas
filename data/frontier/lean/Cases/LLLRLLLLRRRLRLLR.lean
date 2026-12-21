import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLLLRRRLRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-953,561,9,9⟩,0x183e1f8ffff7fbfdfeff,⟨[.left,.left,.left,.right,.left,.left,.left,.left,.right,.right,.right,.left,.right,.left,.left,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 1555516818
def period : Nat := 256

def a0 : Packed := ⟨(-945,565),.south,0x40100000000000f0b06010000000000000b08030000000000090b09070300000c0702050807030000000904000303000000000403000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-951,565),.north,0x50200000000000f0c09050200000000000c0b070200000000090c0b080300000d0802060a08030000000a05010407040000000407040003030000000003030000000000000000000000000000⟩
def a128 : Packed := ⟨(-951,563),.north,0x50200000000000f0c09050200000000000c0c0904010000000a0d0c0b0601000d0903070c0b050000000c0701060a050000000509050104050200000003070400020200000000030300000000⟩
def a192 : Packed := ⟨(-947,561),.south,0x50200000000000f0c09050200000000010e0d0904010000000d110d0b0601000d0a05090d0b080300000d0801070b09070300050a060105080703000105080400030300000101030300000000⟩
def a256 : Packed := ⟨(-947,563),.south,0x5020000000000100d0905020000000004110d09040100000010160f0b0601000d0a0910100b080300000f0d06090b09070300070c070205080703000308090400030300000304040300000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a256 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a256 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLLLRRRLRLLR
#print axioms TurmiteLean.Highways.Frontier.LLLRLLLLRRRLRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLLLRRRLRLLR.blank_if_entry
