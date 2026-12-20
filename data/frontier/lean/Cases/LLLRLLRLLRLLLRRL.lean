import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRLLRLLLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨28,547,15,7⟩,0xfffdfffbfff7ffcfffbff80180,⟨[.left,.left,.left,.right,.left,.left,.right,.left,.left,.right,.left,.left,.left,.right,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 343127492
def period : Nat := 324

def a0 : Packed := ⟨(42,548),.north,0x101030301010303010103030000000404060604040606070707030000000a070707070707070b0d050000000a0e0b0b0b0b0b0d0b0a0a000000000000000000000c0000000000000000⟩
def a64 : Packed := ⟨(38,552),.north,0x303010100000000000000000000020709050201030301010303000000050a0c0704040606070707030000000d0c0c0a070707070b0d050000000b110d0d0d0b0b0d0b0a0a000000000000000000000c0000000000000000⟩
def a128 : Packed := ⟨(30,550),.north,0x303030301010303010103030000020709060604040606040407030000050a0c0706060606090907050200000d0c0c0a070707070b0d050202000b110d0d0d0b0b0d0b0a0a000000000000000000000c0000000000000000⟩
def a192 : Packed := ⟨(32,548),.south,0x303030301010303010103030000020709060604040606040609030000050a0c09090909080b0a0a090300000d0c0c0c0b0b0b0a0e10060303000b110d0d0d0c0d0f0c0b0b000000000000000000000d0100000000000000⟩
def a256 : Packed := ⟨(32,552),.south,0x3030101030301010101000000000003070404060604040401010303000002080a060606060606040609030000050a0d0a0a0a0a0a0c0a0a090300000d0c0c0d0c0c0c0c1010060303000b110d0d0d0c0d0f0c0c0c000000000000000000000d0100000000000000⟩
def a320 : Packed := ⟨(38,550),.south,0x3030101030301010303010103030003070404060604040606070707030002080a070707070707070b0d050000050a0d0a0b0b0b0b0d0b0a0a0400000d0c0c0d0c0c0c0c1010060303000b110d0d0d0c0d0f0c0c0c000000000000000000000d0100000000000000⟩
def a324 : Packed := ⟨(40,550),.north,0x3030101030301010303010103030003070404060604040606070707030002080a070707070707070b0d050000050a0e0b0b0b0b0b0d0b0a0a0400000d0d0d0d0c0c0c0c1010060303000b110d0d0d0c0d0f0c0c0c000000000000000000000d0100000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a324 4 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a324 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a324 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLRLLRLLLRRL
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLLRLLLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLLRLLLRRL.blank_if_entry
