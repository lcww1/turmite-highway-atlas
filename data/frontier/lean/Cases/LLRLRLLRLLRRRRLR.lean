import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLLRLLRRRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨335,-1207,9,12⟩,0xc07e1ffffffbfcfe3f3f9fcfe1f,⟨[.left,.left,.right,.left,.right,.left,.left,.right,.left,.left,.right,.right,.right,.right,.left,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 4144916825
def period : Nat := 232

def a0 : Packed := ⟨(343,-1196),.west,0xe0d000000000000000b0d0e080505000000000d0b0b0b0500000009090a0a0a05000000050607070504020000000506060504020000000005060503010000000000050503010000000004030305020000000000010102020000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(339,-1204),.west,0x100e000000000000000d0f0f090606000000000e0c0c0d0600000009090a0a0b06020200050607070505050200000506060504040200000005060504040200000000050504030100000004040305030100000000020304050200000000000202020200000000000000000000⟩
def a128 : Packed := ⟨(341,-1198),.west,0x100e000000000000000d0f0f090606000000000f0c0c0d07010000090a0b0c0d0804020005070a0b0807070300000608080705050300000005060605040200000000050605030100000005060505030100000003070504050200000002030302020200000000000000000000⟩
def a192 : Packed := ⟨(335,-1206),.west,0x100e000000000000000d10110a070700000000100e0d0e08020202090a0b0d0e0805050205070a0c0a0a0a0400000608080909080400000005060706040402000000050605040402000005060505040301000003070504050301000002030302020300000000000000000000⟩
def a232 : Packed := ⟨(341,-1198),.west,0x100e000000000000000d10110a070700000000110e0d0e080202020a0b0b0d0e0805050206080b0d0b0b0b0500000709090a0a0a0500000005060707050402000000050606050402000005060506050301000003070605050301000002030403030502000000000001010202⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a232 40 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a232 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a232 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLLRLLRRRRLR
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLLRRRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLLRRRRLR.blank_if_entry
