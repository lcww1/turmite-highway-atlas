import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLRRLRLRLRLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨211,-600,13,8⟩,0x3019efbffdffefff7ffbff1ff8,⟨[.left,.right,.left,.left,.right,.right,.left,.right,.left,.right,.left,.right,.left,.left,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 301367658
def period : Nat := 224

def a0 : Packed := ⟨(211,-593),.south,0x10a000000000205000f000d0b0a000000010104090a0a0a080403000000020406080805020100000000000205050303020000000000000001020201010100000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(215,-597),.south,0x20b0000000002050010010f0e0b000000010104090a0c0e0e0904000000020406080807080805020000000205050303030203040200000001020201010100000101000000000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(219,-599),.south,0x20b0000000002050010010f0e0b0000000101040a0c0d0e0e09040000000204060a0e0c090805020000000307070708070403040200000104060604020100000101000001030301000000000000000000000101000000000000000000⟩
def a192 : Packed := ⟨(219,-595),.south,0x10100000000000000020b0000020404050010010f0e0b0000000205070a0c0d0e0e09040000000205080c0f0c090805020001010409090909070403040200020406080805020100000101000205050303020000000000000001020201010100000000000000⟩
def a224 : Packed := ⟨(213,-595),.south,0x10100000000000000020b000002040506001001100f0b00000002050a0d0c0d10110a0400000002050a0f100d0b0a060200010104090a0a0a080403040200020406080805020100000101000205050303020000000000000001020201010100000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a224 32 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a224 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a224 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLLRRLRLRLRLLLL
#print axioms TurmiteLean.Highways.Frontier.LRLLRRLRLRLRLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLRRLRLRLRLLLL.blank_if_entry
