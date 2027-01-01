import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLRLLLLLLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1303,-1019,7,10⟩,0x79f7efdfbffdf3c30,⟨[.left,.left,.right,.right,.left,.left,.right,.left,.left,.left,.left,.left,.left,.right,.left,.left],by decide⟩,(-1,1)⟩
def clock : Nat := 19674686547
def period : Nat := 74

def a0 : Packed := ⟨(-1298,-1013),.west,0x101010100000103070601000004090b060100000d0e0602010000020902010000030b03010000000d0401000000000701000000000000010000000000⟩
def a64 : Packed := ⟨(-1302,-1011),.west,0x101010100000102060501000103080a050100050c0e060201000e120902010000030b03010000040d0401000000100701000000000904010000000000020100000000⟩
def a74 : Packed := ⟨(-1299,-1012),.west,0x101010100000103070601000204090b060100060d0e060201000e120902010000030b03010000040d0401000000100701000000000904010000000000020100000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a74 10 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a74 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a74 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLRLLLLLLRLL
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRLLLLLLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRLLLLLLRLL.blank_if_entry
