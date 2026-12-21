import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLRLRRRLLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-708,-492,10,10⟩,0x3f1fe7ffffffdff3fcff1fc3f,⟨[.left,.left,.left,.right,.right,.left,.right,.left,.right,.right,.right,.left,.left,.right,.right,.left],by decide⟩,(-1,-1)⟩
def clock : Nat := 2204740174
def period : Nat := 142

def a0 : Packed := ⟨(-701,-483),.south,0xa0b0f0b05020000000b0b080a0e0a040100000a080a080a0e0801000e0f08080a0809090300060c0e0808080303030000060b0d080401000000000005090a0401000000000002030505010000000000000101010100000000000000000000000000⟩
def a64 : Packed := ⟨(-705,-487),.south,0xb0c100c06030000000b0b090b0f0b050200000a080a080a0e0903010e0f08080a080a0b0501060c0e08080a0605050100060b0d0807050101010000050a0d0702000000000002040809030000000000000101030300000000000000000000000000⟩
def a128 : Packed := ⟨(-699,-487),.south,0xb0c100c06030000000b0b090b0f0b050200000b090a080a0e0a04010f1109080a080a0e0801060d0f08080a0809090300060c0e0808080303030000060b0d080401000000000305090a040100000000000203050501000000000000010101010000⟩
def a142 : Packed := ⟨(-702,-484),.south,0xc0d100c06030000000c0d0a0b0f0b050200000c0b0b080a0e0a04010f120a080a080a0e0801070e0f08080a0809090300060c0e0808080303030000060b0d080401000000000305090a040100000000000203050501000000000000010101010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a142 14 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a142 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a142 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLRLRRRLLRRL
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLRRRLLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLRRRLLRRL.blank_if_entry
