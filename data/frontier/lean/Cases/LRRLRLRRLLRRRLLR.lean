import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLRRLLRRRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-923,-891,11,11⟩,0x18c1fc1fe1fc1fc1f87f3fe7fcff87f,⟨[.left,.right,.right,.left,.right,.left,.right,.right,.left,.left,.right,.right,.right,.left,.left,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 3363742354
def period : Nat := 192

def a0 : Packed := ⟨(-913,-881),.south,0xc09000000020100000000000a0e0e0905040100000000000b070a0d06000000000000000a0d0c0601010000000000000b060607030000000000000007080703000000000000030607030100000000040202030303010000000000010101010101000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-917,-889),.north,0xd0a000000030200000000000b0f0f0a07060100000000000c080b0f08010101000000000a0d0d0702030100000000000b060608040000000000000007080804000000000000030607030201000000050302030303020100000002050302020203010000000103030101010101000000000000000000000000⟩
def a128 : Packed := ⟨(-917,-889),.north,0xd0a000000030200000000000b0f0f0a07060100000000000c080b0f08010101000000000a0d0d0803030100000000000b07080a0500000000000000080b0b0501010000000003070a060403010000050302050506050201000002050403030404020100000103040202020203010000000000010101010101⟩
def a192 : Packed := ⟨(-915,-883),.south,0xd0a000000030200000000000b10100a07070200000000000c090c100a020101000000000a0e0e0905040100000000000b070a0d06000000000000000a0d0c0601010000000004090b060607030000050403050607080703000002060503030607030100000103040202030303010000000000010101010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a192 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a192 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRLRRLLRRRLLR
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRRLLRRRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRRLLRRRLLR.blank_if_entry
