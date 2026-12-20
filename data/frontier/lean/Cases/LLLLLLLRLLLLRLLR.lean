import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLLLRLLLLRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨131,-279,8,9⟩,0x183e7efefefffffcfc,⟨[.left,.left,.left,.left,.left,.left,.left,.right,.left,.left,.left,.left,.right,.left,.left,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 126028760
def period : Nat := 348

def a0 : Packed := ⟨(132,-272),.south,0x308000000000000030a0f0a00000000050d03010000000509040f09000000050c080b01000000050d0a090700000005050101000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(134,-276),.south,0x409000000000005080e140b000000050c130802000000050d08100a000000050e0b0c01000000050e0b090700000005050101000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(136,-278),.south,0x409000000000005080e140b000000050c130802000000070f08100a00000008120d0d010000000814120d07000001090c0804000000010103030000000000000000000000⟩
def a192 : Packed := ⟨(134,-276),.north,0x409000000000005080e140b000000050c130802000000070f08100a00000008120d0d010000000b17130e0700000712140e05000000070909070000000000010100000000⟩
def a256 : Packed := ⟨(136,-276),.south,0x409000000000005080e140b000000050c130802000000070f0a120a0000030b121012030000030f1916120e05000714160f06050500070909070000000000010100000000⟩
def a320 : Packed := ⟨(138,-276),.north,0x409000000000005080e140b000000050c130802000000070f0a120a0000030b13111203000306131f19130e05040b181b11070505050d0a09070000000505010100000000⟩
def a348 : Packed := ⟨(134,-274),.south,0x409000000000006090e140b000003080d1408020000030a0f0a120a0000050d13111203000509141f19130e05050c181b11070505050d0a09070000000505010100000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a348 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a348 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a348 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLLLRLLLLRLLR
#print axioms TurmiteLean.Highways.Frontier.LLLLLLLRLLLLRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLLLRLLLLRLLR.blank_if_entry
