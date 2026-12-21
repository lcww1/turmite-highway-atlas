import Propagation

namespace TurmiteLean.Highways.Frontier.LRRRLRLRLRLLRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1143,-323,9,11⟩,0x787e7f3fbfdfeff3fffdfe3f,⟨[.left,.right,.right,.right,.left,.right,.left,.right,.left,.right,.left,.left,.right,.left,.left,.right],by decide⟩,(-3,-1)⟩
def clock : Nat := 2844962638
def period : Nat := 274

def a0 : Packed := ⟨(-1135,-321),.north,0x400000000000000080500000000000008060301000000000006050301000000000706060401000000000607060401000000000b0b06020100000000000b060201000000040605040301000000000101010101000000000000000000000000⟩
def a64 : Packed := ⟨(-1137,-315),.north,0x40000000000000008050000000000000806030100000000000706030100000000080908040100000000080a070401000000000c0d07020100000000000e0a06040000000508080a0a04000000000303040401000000000000000000000000⟩
def a128 : Packed := ⟨(-1141,-315),.north,0x40000000000000008050101000000000908050301000000000808060502000000080a09060502000000080a080705020000000c0d07050703000000000e0a07080300000508080a0a05010000000303040401000000000000000000000000⟩
def a192 : Packed := ⟨(-1139,-321),.south,0x50101010000000008070403010000000908060604010000000808060604010000080a09060503010000080a080705030100000c0d08060704010000000e0d0b0a0501000508080c0c09060100000303040403030100000000000000000000⟩
def a256 : Packed := ⟨(-1143,-321),.south,0x502020100000000090a06060400000009090a0908050000000808070806030100080a09060605030100080a080706060401000c0d08060706040100000e0d0b0b0602010508080c0d0a060100000303040403030100000000000000000000⟩
def a274 : Packed := ⟨(-1138,-322),.north,0x502020100000000090a06060400000009090a0908050000000808070806030100080a09060605030100080a080706060401000c0d08060706040100000e0d0b0b0602010508080c0e0b060201000303040605040301000000010101010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a274 18 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a274 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a274 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRRLRLRLRLLRLLR
#print axioms TurmiteLean.Highways.Frontier.LRRRLRLRLRLLRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRRLRLRLRLLRLLR.blank_if_entry
