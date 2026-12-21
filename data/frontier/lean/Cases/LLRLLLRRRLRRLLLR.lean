import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLLLRRRLRRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-167,-1543,16,8⟩,0x3c003e007fffffffff7fff7fff1fff,⟨[.left,.left,.right,.left,.left,.left,.right,.right,.right,.left,.right,.right,.left,.left,.left,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 5794024767
def period : Nat := 212

def a0 : Packed := ⟨(-152,-1539),.west,0x9050100000000000000000000000000090602000000000000000000000000060907040100000404040303040509050104060401000002020201010002060703000202000000000000000000020303020000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-164,-1537),.west,0xa0703010000000000000000000000000a0904010000000000000000000000060a0804010000050505050505060a060105070401000003030404050303070804010302000000000001010202020303050300000000000000000000000000000202000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-166,-1537),.west,0xa0703010000000000000000000000000a0a06020000000000000000000000070b0a08030000050505050505060a0702060a0804010003030404050303070a06010507040100000001010202020304070401030200000000000000000000000205030000000000000000000000000000020200000000⟩
def a192 : Packed := ⟨(-156,-1541),.east,0xa0703010000000000000000000000000a0a07030100000000000000000000070b0a09050100050505050505060a0702070b0906020003030404050303080b07020609070401000001010203030405090501040604010000000000010100020607030002020000000000000000000203030200000000⟩
def a212 : Packed := ⟨(-154,-1541),.west,0xa0703010000000000000000000000000a0a07030100000000000000000000070b0a09050100050505050505060a0702070b0906020003030505050303080b07020609070401000204040403030405090501040604010002020202010100020607030002020000000000000000000203030200000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a212 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a212 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a212 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLLLRRRLRRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRRLLLR.blank_if_entry
