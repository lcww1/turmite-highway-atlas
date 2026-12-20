import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLLLRLRRRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-71,-343,9,7⟩,0x3f9fffffffffffff,⟨[.left,.left,.right,.right,.left,.left,.left,.left,.right,.left,.right,.right,.right,.left,.right,.left],by decide⟩,(0,-2)⟩
def clock : Nat := 240350055
def period : Nat := 228

def a0 : Packed := ⟨(-64,-337),.west,0x409030c080c05000003060f06030a040100020309010f070201000002040807020100000000020201010000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-70,-339),.east,0x509040d080c0500000407130a030a05020002060f0611080302000105090c09030100000102050502010000000001010101000000000000000000000000⟩
def a128 : Packed := ⟨(-64,-339),.west,0x50a050d090d0500000409150c060b0502010308110a140804020102060c100d060200000102070806050100000001010202010100000000000000000000⟩
def a192 : Packed := ⟨(-70,-341),.east,0x50a050d090e060000050a150c080e0602010409120a160b05020102060e1311090301000102080e0d070101000001020606020100000000010101010000⟩
def a228 : Packed := ⟨(-64,-339),.west,0x50a050d090e060000050a150d090e0602020409130c180c05020203060f16130a040100020309110f070201000002040807020100000000020201010000⟩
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
end TurmiteLean.Highways.Frontier.LLRRLLLLRLRRRLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLLRLRRRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLLRLRRRLRL.blank_if_entry
