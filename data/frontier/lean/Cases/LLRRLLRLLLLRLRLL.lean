import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLRLLLLRLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-598,2359,9,9⟩,0x3f3fbfffffefc7c3c1c0,⟨[.left,.left,.right,.right,.left,.left,.right,.left,.left,.left,.left,.right,.left,.right,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 45323085407
def period : Nat := 180

def a0 : Packed := ⟨(-590,2359),.west,0x10101010000000001030706010000010104090b0601000005080b0c06020000000d010e060200000000050208020000000000060b03000000000000⟩
def a64 : Packed := ⟨(-594,2365),.east,0x10101010000000001020706010001010103080b0601000204060a0c06020100050a0f0e06020000000d021108020000000006040a030000000000070c04000000000000⟩
def a128 : Packed := ⟨(-596,2367),.west,0x1000000000000000102030200000101010308080200010204060a0c06010002050a0f0e06020100050c121108020000000e05140a030000000008070c040000000000080d04000000000000⟩
def a180 : Packed := ⟨(-592,2361),.west,0x10101010000000001030706010001010104090b0601010205080b0c06020102060d110e06020100060f151208020000000f08160b030000000008080d040000000000080d04000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a180 52 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a180 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a180 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLRLLLLRLRLL
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRLLLLRLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRLLLLRLRLL.blank_if_entry
