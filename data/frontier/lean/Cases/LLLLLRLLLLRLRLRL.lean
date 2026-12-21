import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLRLLLLRLRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1489,-371,7,14⟩,0x3e7efdfbffffdfbfff7efc70e,⟨[.left,.left,.left,.left,.left,.right,.left,.left,.left,.left,.right,.left,.right,.left,.right,.left],by decide⟩,(2,2)⟩
def clock : Nat := 4533076635
def period : Nat := 392

def a0 : Packed := ⟨(1490,-371),.east,0x50000000505050c000000050b0a0e01000001060c0d02000001060d00000000050a0d02000000050a0d00020000050b0c0c0f00000505070d0f00000000060e010000000005050000000000000000⟩
def a64 : Packed := ⟨(1492,-363),.west,0x50000000505050c000000050b0a0e01000002060c0d02000506060d000000050a0a0d02000000070d0e00020000060e0e0c0f00000505080f1000000000071002000000050b060000000005050100⟩
def a128 : Packed := ⟨(1492,-361),.east,0x4040000050501060a0000050b06070d000001060b0a0e010001060a0c0d0200050a0a0d000000050a0a0d02000000070d0e00020000060e0e0c0f00000505080f1000000000071002000000050b060000000005050100⟩
def a192 : Packed := ⟨(1494,-365),.east,0x40400000505050b0b0000050b0a0e11000001060c0d12030001070e10100400050d0e10020000050c0b0d02000000070d0e00020000060e0e0c0f00000505080f1000000000071002000000050b060000000005050100⟩
def a256 : Packed := ⟨(1494,-361),.west,0x40400000505050b0b0001050b0a0e110001060b0d0d1203050a0c0f101004050a0d0e100200050b0c0b0d02000505070d0e00020000060e0e0c0f00000505080f1000000000071002000000050b060000000005050100⟩
def a320 : Packed := ⟨(1492,-359),.east,0x303000005050104090500050b06070e0c0001060c0b10130001060c0f101403050a0c11121004050a0d0e100200050b0c0b0d02000505070d0e00020000060e0e0c0f00000505080f1000000000071002000000050b060000000005050100⟩
def a384 : Packed := ⟨(1490,-367),.west,0x50500000505050c0c0500050b0a0e110c0001060c0d12130001060d10101403050a0d12121004050a0d10120200050b0c0c0f03000505070d0f03040000060e100f110000050509101000000000071002000000050b060000000005050100⟩
def a392 : Packed := ⟨(1492,-369),.east,0x50500000505050c0c0500050b0a0e110c0001060c0d12130001060d10101403050a0d12121004050a0d10120200050b0c0c0f03000505070d0f03040000060e111111000005050b121000000000081002000000050b060000000005050100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a392 8 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a392 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append (Zone.Leg.append part192 part256) (Zone.Leg.append part320 part384)))
theorem closes : band.checked a0 a392 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLRLLLLRLRLRL
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLLLLRLRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLLLLRLRLRL.blank_if_entry
