import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLLLLLLLLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-66,-253,11,8⟩,0xfc7fffffff7feffdff8ff,⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 162391123
def period : Nat := 540

def a0 : Packed := ⟨(-58,-247),.west,0xc0b0e09010000000000070904050a0200000a040408000e030602000008090901080a00050100000002030c0d0d0c02010000000001010202010100000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-62,-251),.east,0xc0b0e09010000000001070904050a0200000a04070b000e030602000008090b04090d03060200000002030c0e10150a020000000001010203080901000000000000000101010100000000000000000000000000⟩
def a128 : Packed := ⟨(-60,-249),.east,0xc0b0e09010000000001070904050a0200000a04070b010f030603010008090b040a0f040e0a01000002030c0e111b160a01000000010102030d0d02010000000000000101010100000000000000000000000000⟩
def a192 : Packed := ⟨(-64,-251),.west,0xd0c0e090100000000010c0e05060a0200000a0409110913040703010008090d060f15070f0a01000002030d0f131e170a01000000010102030d0e02010000000000000101010100000000000000000000000000⟩
def a256 : Packed := ⟨(-62,-251),.west,0xd0c0e090100000000010c0e05060a0200000a0409110913040703010008090d060f16080f0a01000002030d10151f170b0200000001010307101409020000000000010506090801000000000001010202010100⟩
def a320 : Packed := ⟨(-64,-249),.west,0xd0c0e090100000000010c0e05060a0200000a0409110913040703010008090d060f1608130d02010002030d1015201c11050100000101030a1419100501000000000108090d0c02010000000001010202010100⟩
def a384 : Packed := ⟨(-62,-247),.west,0xd0c0e090100000000010c0e0a0a0b0301010a0409110a1909080a080108090d06101709141409020002030d1015201d12060200000101030a1419100501000000000108090d0c02010000000001010202010100⟩
def a448 : Packed := ⟨(-60,-251),.east,0xd0c110c0201000000010c0e0d10110802010a0409110a1c0c0b0e090108090d0610170914150a020002030d1015201e13060200000101030e181a10050100000000010c0d0d0c02010000000001010202010100⟩
def a512 : Packed := ⟨(-60,-251),.west,0xd0c110c0201000000010d0f0d10110802010d080e160b1c0c0b0e09010b0e130a10170914150a020003050f1418201e130602000002040811181a10050100000001020c0d0d0c02010000000001010202010100⟩
def a540 : Packed := ⟨(-60,-249),.west,0xd0c110c0201000000010d0f0d10110802010d080e160b1c0c0b0e09010b0e130b10170914150a0200030a141418201e130602000108090911181a10050100010102030c0d0d0c02010000000001010202010100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a448 64 := Zone.leg (by decide +kernel)
theorem part448 : band.Leg a448 a512 64 := Zone.leg (by decide +kernel)
theorem part512 : band.Leg a512 a540 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a540 period :=
  (Zone.Leg.append (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192)) (Zone.Leg.append (Zone.Leg.append part256 part320) (Zone.Leg.append part384 (Zone.Leg.append part448 part512))))
theorem closes : band.checked a0 a540 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLLLLLLLLRLL
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLLLLLLLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLLLLLLLRLL.blank_if_entry
