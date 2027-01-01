import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRRRLLLRLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1348,-1192,8,8⟩,0x60f1f7ffefcf8f0,⟨[.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.left,.right,.left,.left,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 23184724412
def period : Nat := 228

def a0 : Packed := ⟨(1348,-1186),.south,0x60500000000000502000a000000040d0a050a0000020b040f06020000020b0c050200000002020202000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(1352,-1190),.south,0x70600000000000603010b000000050f0b050a0002040c0610060200020a120d05020000020a0a0402000000020202020000000000000000000000⟩
def a128 : Packed := ⟨(1354,-1190),.north,0x80700000000000706040c0000000613110a0c0002050f0b15090300020c161006020000020c0d0502000000030302020000000000000000000000⟩
def a192 : Packed := ⟨(1352,-1188),.north,0x80700000000000706040c0000000613110a0c0002050f0c16090302040d1812070200020b140f06020000020b0c05020000000202020200000000⟩
def a228 : Packed := ⟨(1350,-1188),.south,0x80700000000000807040c0000000615140c0d00020512101a0d0402040d1a150a0400020b140f06020000020b0c05020000000202020200000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a228 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a228 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a228 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRRRRLLLRLLLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRRLLLRLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRRLLLRLLLL.blank_if_entry
