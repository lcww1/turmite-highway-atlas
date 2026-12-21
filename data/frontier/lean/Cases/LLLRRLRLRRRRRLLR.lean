import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLRLRRRRRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1098,393,8,9⟩,0xfcfefefefcfc7e3f1e,⟨[.left,.left,.left,.right,.right,.left,.right,.left,.right,.right,.right,.right,.right,.left,.left,.right],by decide⟩,(1,1)⟩
def clock : Nat := 7461689892
def period : Nat := 158

def a0 : Packed := ⟨(1098,394),.north,0x101030301010000010508080503000001040b0f0c09000001040a01040000000105090e060000000102060d040900000001020904080900000001050e0700⟩
def a64 : Packed := ⟨(1100,398),.north,0x1010101000000010205050201000001060a0a0603000002050c120e09000002050c060700000001060c120800000001020810050900000001040c05090a00000002060f0800⟩
def a128 : Packed := ⟨(1104,400),.north,0x30301010000000307080503020001040a0e0c0906000104091014110b000105080d060700000102060c120800000001020810050900000001040c05090a00000002060f0800⟩
def a158 : Packed := ⟨(1099,395),.north,0x101030301010000010508080503020001040b0f0c09060001040a1114110b000105090e060700000102060d140900000001020914080900000001050e070a0a00000002060f0800⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a158 30 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a158 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a158 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLRLRRRRRLLR
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLRRRRRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLRRRRRLLR.blank_if_entry
