import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRRLRRLRLLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1692,1588,9,7⟩,0x7fbffffffbfcfe3f,⟨[.left,.left,.left,.right,.right,.right,.left,.right,.right,.left,.right,.left,.left,.left,.right,.right],by decide⟩,(1,1)⟩
def clock : Nat := 45119115435
def period : Nat := 134

def a0 : Packed := ⟨(1692,1591),.east,0x1010101020200000001050607060403010001050a0c0c080604000102070103000a06000001040e0806020c0000000206010a0906⟩
def a64 : Packed := ⟨(1696,1589),.east,0x1010202020200000001050709080503010001060e100f0a06050001040c0505020c0700000206100a09060d0000000307020c0b07⟩
def a128 : Packed := ⟨(1694,1593),.west,0x1010101020200000001050607060402000001050a0c0c080503010102071113100a06050001040e0806020c0700000206110a09060d0000000307020c0b07⟩
def a134 : Packed := ⟨(1693,1592),.east,0x1010101020200000001050607060403010101050a0c0c080604020102071113100a06050001040e0806020c0700000206110a09060d0000000307020c0b07⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a134 6 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a134 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a134 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRRLRRLRLLLRR
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRRLRLLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRRLRLLLRR.blank_if_entry
