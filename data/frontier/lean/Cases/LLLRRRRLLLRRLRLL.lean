import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRRRLLLRRLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1773,1024,9,9⟩,0x7ffffffffff3f8fc7c06,⟨[.left,.left,.left,.right,.right,.right,.right,.left,.left,.left,.right,.right,.left,.right,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 41153733193
def period : Nat := 336

def a0 : Packed := ⟨(-1765,1028),.west,0x101010100000000020507050302000000060b0f000d050100000000050b05080100000000000b0309020000000000020c07020000000000000000000000⟩
def a64 : Packed := ⟨(-1767,1030),.east,0x202040302020000030709090b09020000070c1102130c0300000000060c050a0300000000000b0309020000000000020c07020000000000000000000000⟩
def a128 : Packed := ⟨(-1769,1030),.west,0x202010100000000030507070502000003080a0a100e040100070c110318120601000000060d080d0501000000000b0309030100000000020c07020000000000000000000000⟩
def a192 : Packed := ⟨(-1771,1026),.east,0x2020303020200000305070a0c09020003080a0b11140c0300070c110419140a03000000060e0a0e0602000000000c0409030200000000020c07020000000000000000000000⟩
def a256 : Packed := ⟨(-1767,1030),.east,0x10101010000000002040605030200000305090d0f0b040103080a0d1418110601070c11051b170d05010000060e0a0f0703010000000c040a050200000000020c08030000000000000000000000⟩
def a320 : Packed := ⟨(-1769,1026),.east,0x101010100000000020507050302000003060b0f100d050103080b0e151b150801070c11051c1b1309020000060e0b120c07020000000c040c070300000000020c09050100000000000000010100⟩
def a336 : Packed := ⟨(-1767,1030),.west,0x101010100000101020507050302000105060b0f100d050103090c0e151b150801070c12061c1b1309020000060f0c120c07020000000d060c070300000000030d09050100000000000000010100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a336 16 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a336 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a336 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRRRLLLRRLRLL
#print axioms TurmiteLean.Highways.Frontier.LLLRRRRLLLRRLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRRRLLLRRLRLL.blank_if_entry
