import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLRRLRLRLLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-69,1177,9,10⟩,0x7e7f3f9ffffff7fbfcfc3c,⟨[.left,.left,.left,.right,.left,.right,.right,.left,.right,.left,.right,.left,.left,.left,.right,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 2426570130
def period : Nat := 260

def a0 : Packed := ⟨(-65,1177),.north,0x20202000000000000070602000000000509090502000000000a0c07040200000000000a09060404030000000b0807090803000000000b0b09050200000000000c0604020000⟩
def a64 : Packed := ⟨(-63,1185),.north,0x3040300000000000008080300000000060c0b0502000000000b0f0a050200020200000a0c090405060200000b09090b0905020000000b0d0c060402000000000e0805030000⟩
def a128 : Packed := ⟨(-65,1181),.south,0x202020200000000000507060200000000000a0a0502000000060c0c0706040100000b100c070403050300000c0f0a0406080300000c0a090b0905020000000b0d0c060402000000000e0805030000⟩
def a192 : Packed := ⟨(-65,1183),.north,0x202020200000000000507060200000000000a0b0602000000060c0c0a09050202020b100e0b0805060602000d110d0808080502000d0b0b0d0a06040200000c0e0c060503000000000e0805030000⟩
def a256 : Packed := ⟨(-65,1179),.south,0x2020202000000000205070602000000000509090502000000000a0c0704020000060c0c0a09060404030b100e0b0807090803000d110e0b0b090502000d0b0c0f0b06040200000c0e0c060503000000000e0805030000⟩
def a260 : Packed := ⟨(-67,1179),.north,0x2020202000000000205070602000000000509090502000000000a0c0704020000060c0c0a09060404030b100e0b0807090803000d110e0b0b090502000d0b0c100c06040200000c0e0c070603000000000e0805030000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a260 4 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a260 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a260 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLRRLRLRLLLRR
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRLRLRLLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRLRLRLLLRR.blank_if_entry
