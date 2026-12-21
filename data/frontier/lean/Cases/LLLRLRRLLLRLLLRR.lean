import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLRRLLLRLLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨377,869,8,13⟩,0xfcfffffefefffff8f8fc7cf8d8,⟨[.left,.left,.left,.right,.left,.right,.right,.left,.left,.left,.right,.left,.left,.left,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 2645003286
def period : Nat := 300

def a0 : Packed := ⟨(381,869),.north,0x202000000000000020600000000030302060000000004080504080000000509080708000003080a000000000003080a00000000000308090c0000000003070a0c0000000000040a000000000000040a000000⟩
def a64 : Packed := ⟨(379,877),.south,0x3030000000202010508000000020604040800000002070b080508000002090d0a07080000030a0c000000000003090b000000000003090b0d0000000003080c0d0000000000050b000000000000050b000000⟩
def a128 : Packed := ⟨(383,871),.north,0x20202020000000002060602000003030207090000010508060709000001050a0c0907090000030b0e0a08090000030b0d0000000000040a0b0000000000040a0b0d0000000004090c0d0000000101050b000000000000050b000000⟩
def a192 : Packed := ⟨(381,875),.south,0x20200000000000002060504030002020206090803000206050408090000020608070809000002060b0d0907090001040b0e0a08090001040b0d0000000000050b0b0000000000050b0b0d0000000206090c0d0000000202050b000000000000050b000000⟩
def a256 : Packed := ⟨(383,875),.south,0x202000000000000020605040300030302060908030004080504080900000509080708090003080a0c0d0907090306080d0e0a08090003070c0d0000000001070c0b0000000001070c0b0d00000003090b0c0d0000000304060b000000000000050b000000⟩
def a300 : Packed := ⟨(383,871),.north,0x202000000000000020605040300030302060908030004080504080900000509080708090003080a0c0d09070903080a0d0e0a08090308090c0d00000003070a0c0b00000000040a0c0b0d000000040a0b0c0d0000020605060b000000020200050b000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a300 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a300 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a300 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLRRLLLRLLLRR
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRLLLRLLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRLLLRLLLRR.blank_if_entry
