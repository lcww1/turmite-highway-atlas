import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLRLLLRRRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-926,1147,9,11⟩,0x3fdfeff7fffffe7f3f9f8e040,⟨[.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.right,.right,.right,.left,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 16094381463
def period : Nat := 380

def a0 : Packed := ⟨(-920,1147),.east,0x20202020000000000090a0804020000000a000e0d0a040200000f0f00010d08020000000008030f08020000000008030f080200000000050e0b080200000000010c080000000000000d000000000000⟩
def a64 : Packed := ⟨(-922,1153),.east,0x20204040000000000090a0a08040000000a000e0f0d080400000f0f0003120e05000000000804130e05000000000804100a0400000000050f0c080200000000020d080000000000000e000000000000⟩
def a128 : Packed := ⟨(-924,1153),.west,0x2020202000000000307090704020000000b0f0d0b090200000b021010100b04000010100004130e05000000000804130e05000000000804100a0400000000050f0c080200000000020d080000000000000e000000000000⟩
def a192 : Packed := ⟨(-924,1153),.west,0x20202020000000003070a0804020000000b0f0e0d0a0402000b021012130f09020010100106151109020000000905130e07020000000905100b070200000006100d090402000000020e090000000000000e000000000000⟩
def a256 : Packed := ⟨(-922,1153),.west,0x20204040000000003070a0a07030000000b0f0e0e0c0704000b02101416120e05001010020a18130e050000000a08150e09040000000906110b070200000006100d090402000000020e090000000000000e000000000000⟩
def a320 : Packed := ⟨(-922,1155),.west,0x20202020000000000020709080402020000030a100c0a080200000b0f0f10100a04000b02101418130e05001010020a18130e050000000a08150e09040000000906110b070200000006100d090402000000020e090000000000000e000000000000⟩
def a380 : Packed := ⟨(-922,1149),.east,0x202020202020000000207090a0804020000030a100e0d0a0402000b0f0f10110d08020b02101418130f08021010020a18130f080200000a08150e0b080200000906110c080402000006100d0a0402000000020e090000000000000e000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a380 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a380 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a380 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLRLLLRRRLLR
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLLLRRRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLLLRRRLLR.blank_if_entry
